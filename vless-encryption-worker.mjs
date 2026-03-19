import { DurableObject } from 'cloudflare:workers';
import { connect } from 'cloudflare:sockets';
import { ctr as aesCtr } from '@noble/ciphers/aes.js';
import { chacha20poly1305 } from '@noble/ciphers/chacha.js';
import { x25519 } from '@noble/curves/ed25519.js';
import { blake3 } from '@noble/hashes/blake3.js';
import { ml_kem768 } from '@noble/post-quantum/ml-kem.js';

const DEFAULT_PATH = '/ve';
const DOH_ENDPOINT = 'https://cloudflare-dns.com/dns-query';
const EMPTY_BYTES = new Uint8Array(0);
const MAX_NONCE = new Uint8Array(12).fill(0xff);
const DEFAULT_PADDING_STRING = '100-111-1111.75-0-111.50-0-3333';
const MAX_INITIAL_REQUEST_BYTES = 4096;
const GRPC_CONTENT_TYPE = 'application/grpc';
const SUPPORTED_GRPC_ENCODING = 'identity';

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();

const createNotFoundResponse = () => new Response('Not found', { status: 404 });

const createJsonResponse = (body, status = 200) =>
  new Response(JSON.stringify(body, null, 2), {
    status,
    headers: { 'content-type': 'application/json; charset=UTF-8' },
  });

const isWebSocketRequest = (request) =>
  request.method === 'GET' &&
  (request.headers.get('upgrade') || '').toLowerCase() === 'websocket' &&
  (request.headers.get('connection') || '').toLowerCase().includes('upgrade');

const isGrpcRequest = (request) =>
  request.method === 'POST' &&
  (request.headers.get('content-type') || '').toLowerCase().startsWith(GRPC_CONTENT_TYPE);

const concatUint8Arrays = (...arrays) => {
  let total = 0;
  for (const array of arrays) total += array?.byteLength ?? 0;
  const out = new Uint8Array(total);
  let offset = 0;
  for (const array of arrays) {
    if (!array?.byteLength) continue;
    out.set(array, offset);
    offset += array.byteLength;
  }
  return out;
};

const randomBytes = (length) => {
  const out = new Uint8Array(length);
  crypto.getRandomValues(out);
  return out;
};

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, Math.max(0, ms)));

const encodeLength = (length) => Uint8Array.of((length >>> 8) & 0xff, length & 0xff);
const decodeLength = (bytes) => (bytes[0] << 8) | bytes[1];
const encodeHeader = (length) => Uint8Array.of(23, 3, 3, (length >>> 8) & 0xff, length & 0xff);

const decodeHeader = (header) => {
  const length = (header[3] << 8) | header[4];
  if (header[0] !== 23 || header[1] !== 3 || header[2] !== 3) throw new Error(`Invalid record header: ${Array.from(header).join(',')}`);
  if (length < 17 || length > 16640) throw new Error(`Invalid record length: ${length}`);
  return length;
};

const incrementNonce = (nonce) => {
  for (let i = nonce.length - 1; i >= 0; i--) {
    nonce[i] = (nonce[i] + 1) & 0xff;
    if (nonce[i] !== 0) break;
  }
  return nonce;
};

const encodeBase64Url = (bytes) => {
  let binary = '';
  for (let i = 0; i < bytes.byteLength; i++) binary += String.fromCharCode(bytes[i]);
  return btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
};

const decodeBase64Url = (value) => {
  const normalized = value.replace(/-/g, '+').replace(/_/g, '/');
  const padded = normalized + '='.repeat((4 - normalized.length % 4) % 4);
  const binary = atob(padded);
  const out = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) out[i] = binary.charCodeAt(i);
  return out;
};

const decodeKeyMaterial = (value) => {
  const trimmed = `${value || ''}`.trim();
  if (!trimmed) throw new Error('Missing key material');
  if (/^[0-9a-fA-F]+$/.test(trimmed) && trimmed.length % 2 === 0) {
    const out = new Uint8Array(trimmed.length / 2);
    for (let i = 0; i < out.byteLength; i++) out[i] = Number.parseInt(trimmed.slice(i * 2, i * 2 + 2), 16);
    return out;
  }
  return decodeBase64Url(trimmed);
};

const normalizeBinary = (value) => {
  if (value instanceof Uint8Array) return value;
  if (value instanceof ArrayBuffer) return new Uint8Array(value);
  if (ArrayBuffer.isView(value)) return new Uint8Array(value.buffer, value.byteOffset, value.byteLength);
  if (typeof value === 'string') return textEncoder.encode(value);
  throw new Error('Unsupported binary payload');
};

const parseUuidBytes = (uuid) => {
  const clean = uuid.replace(/-/g, '').toLowerCase();
  if (!/^[0-9a-f]{32}$/.test(clean)) throw new Error('UUID must be canonical');
  const out = new Uint8Array(16);
  for (let i = 0; i < 16; i++) out[i] = Number.parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  return out;
};

const equalBytes = (left, right) => {
  if (left.byteLength !== right.byteLength) return false;
  let diff = 0;
  for (let i = 0; i < left.byteLength; i++) diff |= left[i] ^ right[i];
  return diff === 0;
};

const randomIntInclusive = (from, to) => {
  if (to <= from) return from;
  const span = to - from + 1;
  const max = 0xffffffff - (0xffffffff % span);
  let value;
  do {
    value = crypto.getRandomValues(new Uint32Array(1))[0];
  } while (value > max);
  return from + (value % span);
};

const parsePaddingConfig = (padding) => {
  const paddingLens = [];
  const paddingGaps = [];
  if (!padding) return { paddingLens, paddingGaps };
  let maxLen = 0;
  const parts = padding.split('.');
  for (let i = 0; i < parts.length; i++) {
    const entry = parts[i];
    const triplet = entry.split('-').map((part) => Number.parseInt(part, 10));
    if (triplet.length !== 3 || triplet.some((item) => !Number.isFinite(item))) {
      throw new Error(`Invalid padding length/gap parameter: ${entry}`);
    }
    if (i === 0 && (triplet[0] < 100 || triplet[1] < 35 || triplet[2] < 35)) {
      throw new Error('First padding length must not be smaller than 35');
    }
    if (i % 2 === 0) {
      paddingLens.push(triplet);
      maxLen += Math.max(triplet[1], triplet[2]);
    } else {
      paddingGaps.push(triplet);
    }
  }
  if (maxLen > 65553) throw new Error('Total padding length must not be larger than 65553');
  return { paddingLens, paddingGaps };
};

const createPaddingSchedule = (paddingLens, paddingGaps) => {
  const effectiveLens = paddingLens.length ? paddingLens : [[100, 111, 1111], [50, 0, 3333]];
  const effectiveGaps = paddingGaps.length ? paddingGaps : [[75, 0, 111]];
  const lens = [];
  const gaps = [];
  let total = 0;
  for (const [chance, from, to] of effectiveLens) {
    let length = 0;
    if (chance >= randomIntInclusive(0, 100)) length = randomIntInclusive(from, to);
    lens.push(length);
    total += length;
  }
  for (const [chance, from, to] of effectiveGaps) {
    let gap = 0;
    if (chance >= randomIntInclusive(0, 100)) gap = randomIntInclusive(from, to);
    gaps.push(gap);
  }
  return { total, lens, gaps };
};

const parseTicketConfig = (value) => {
  const trimmed = `${value || '0s'}`.trim().toLowerCase();
  if (!trimmed || trimmed === '0' || trimmed === '0s') return { from: 0, to: 0 };
  if (!trimmed.endsWith('s')) throw new Error('Ticket block must end with s');
  const body = trimmed.slice(0, -1);
  if (body.includes('-')) {
    const [fromRaw, toRaw] = body.split('-');
    const from = Number.parseInt(fromRaw, 10);
    const to = Number.parseInt(toRaw, 10);
    if (!Number.isFinite(from) || !Number.isFinite(to) || from < 0 || to < from) throw new Error('Invalid ticket range');
    return { from, to };
  }
  const seconds = Number.parseInt(body, 10);
  if (!Number.isFinite(seconds) || seconds < 0) throw new Error('Invalid ticket seconds');
  return { from: seconds, to: seconds };
};

const parseAuthConfig = (value) => {
  const trimmed = `${value || ''}`.trim();
  if (!trimmed) throw new Error('Missing auth block');
  const colonIndex = trimmed.indexOf(':');
  const kind = colonIndex === -1 ? 'x25519' : trimmed.slice(0, colonIndex).toLowerCase();
  const material = decodeKeyMaterial(colonIndex === -1 ? trimmed : trimmed.slice(colonIndex + 1));
  if (kind === 'x25519') {
    if (material.byteLength !== 32) throw new Error('x25519 auth expects 32-byte private key');
    return { kind, privateKey: material, publicKey: x25519.getPublicKey(material), relayLength: 32 };
  }
  if (kind === 'mlkem768' || kind === 'ml-kem-768') {
    if (material.byteLength === 64) {
      const pair = ml_kem768.keygen(material);
      return { kind: 'mlkem768', seed: material, privateKey: pair.secretKey, publicKey: pair.publicKey, relayLength: 1088 };
    }
    if (material.byteLength === 2400) {
      const pair = ml_kem768.keygen(material.subarray(2336, 2400));
      return { kind: 'mlkem768', privateKey: material, publicKey: pair.publicKey, relayLength: 1088 };
    }
    throw new Error('mlkem768 auth expects 64-byte seed or 2400-byte secret key');
  }
  throw new Error(`Unsupported auth kind: ${kind}`);
};

const parseDecryptionConfig = (value, fallbackAuthValue) => {
  const raw = `${value || ''}`.trim();
  if (!raw) {
    if (!fallbackAuthValue) throw new Error('Missing VLESS_ENCRYPTION_DECRYPTION');
    return {
      scheme: 'mlkem768x25519plus',
      mode: 'native',
      ticket: { from: 0, to: 0 },
      padding: parsePaddingConfig(DEFAULT_PADDING_STRING),
      auth: parseAuthConfig(fallbackAuthValue),
      raw: `mlkem768x25519plus.native.0s.${DEFAULT_PADDING_STRING}.${fallbackAuthValue}`,
    };
  }
  const parts = raw.split('.');
  if (parts.length < 5) throw new Error('Decryption string must contain at least 5 dot-separated blocks');
  const scheme = parts[0].toLowerCase();
  const mode = parts[1].toLowerCase();
  const ticket = parseTicketConfig(parts[2]);
  const auth = parseAuthConfig(parts[parts.length - 1]);
  const padding = parsePaddingConfig(parts.slice(3, -1).join('.'));
  if (scheme !== 'mlkem768x25519plus') throw new Error(`Unsupported scheme: ${scheme}`);
  if (mode !== 'native' && mode !== 'xorpub') throw new Error(`Unsupported mode: ${mode}`);
  return { scheme, mode, ticket, padding, auth, raw };
};

const parseAddress = (buffer, offset, rawType) => {
  if (rawType === 1) {
    if (offset + 4 > buffer.length) return { status: 'incomplete' };
    return {
      status: 'ok',
      host: `${buffer[offset]}.${buffer[offset + 1]}.${buffer[offset + 2]}.${buffer[offset + 3]}`,
      dataOffset: offset + 4,
    };
  }
  if (rawType === 2) {
    if (offset >= buffer.length) return { status: 'incomplete' };
    const length = buffer[offset];
    if (offset + 1 + length > buffer.length) return { status: 'incomplete' };
    return {
      status: 'ok',
      host: textDecoder.decode(buffer.subarray(offset + 1, offset + 1 + length)),
      dataOffset: offset + 1 + length,
    };
  }
  if (rawType === 3) {
    if (offset + 16 > buffer.length) return { status: 'incomplete' };
    const parts = [];
    for (let i = 0; i < 8; i++) {
      const word = (buffer[offset + i * 2] << 8) | buffer[offset + i * 2 + 1];
      parts.push(word.toString(16));
    }
    return {
      status: 'ok',
      host: parts.join(':'),
      dataOffset: offset + 16,
    };
  }
  return { status: 'invalid' };
};

const parseVlessRequest = (buffer, uuidBytes) => {
  if (buffer.length < 24) return { status: 'incomplete' };
  if (!equalBytes(buffer.subarray(1, 17), uuidBytes)) return { status: 'invalid' };
  const commandOffset = 18 + buffer[17];
  if (commandOffset + 4 > buffer.length) return { status: 'incomplete' };
  const command = buffer[commandOffset];
  const port = (buffer[commandOffset + 1] << 8) | buffer[commandOffset + 2];
  const isDns = command === 2 && port === 53;
  if (command !== 1 && !isDns) return { status: 'invalid' };
  const address = parseAddress(buffer, commandOffset + 4, buffer[commandOffset + 3]);
  if (address.status !== 'ok') return address;
  return {
    status: 'ok',
    parsedRequest: {
      version: buffer[0],
      host: address.host,
      port,
      isDns,
      dataOffset: address.dataOffset,
    },
  };
};

const makeVlessResponseHeader = (version) => Uint8Array.of(version & 0xff, 0);

const deriveVlessCtrKey = (key) => blake3(key, { context: textEncoder.encode('VLESS'), dkLen: 32 });

const applyXorPub = (relay, publicKey, iv) => {
  const key = deriveVlessCtrKey(publicKey);
  return aesCtr(key, iv.slice()).encrypt(relay);
};

const makeGrpcPayloadPrefix = (payloadLength) => {
  let varintLength = 1;
  for (let value = payloadLength; value > 127; value >>>= 7) varintLength++;
  const messageLength = 1 + varintLength + payloadLength;
  const prefix = new Uint8Array(6 + varintLength);
  prefix[0] = 0;
  prefix[1] = (messageLength >>> 24) & 0xff;
  prefix[2] = (messageLength >>> 16) & 0xff;
  prefix[3] = (messageLength >>> 8) & 0xff;
  prefix[4] = messageLength & 0xff;
  prefix[5] = 0x0a;
  let offset = 6;
  let value = payloadLength;
  while (value > 127) {
    prefix[offset++] = (value & 0x7f) | 0x80;
    value >>>= 7;
  }
  prefix[offset] = value;
  return prefix;
};

const decodeGrpcPayload = (frame) => {
  if (!frame.byteLength) return EMPTY_BYTES;
  if (frame[0] !== 0x0a) throw new Error('Unsupported gRPC protobuf wrapper');
  let offset = 1;
  let shift = 0;
  let payloadLength = 0;
  while (true) {
    if (offset >= frame.byteLength) throw new Error('Invalid gRPC protobuf varint');
    const value = frame[offset++];
    payloadLength |= (value & 0x7f) << shift;
    if ((value & 0x80) === 0) break;
    shift += 7;
    if (shift > 28) throw new Error('Invalid gRPC protobuf varint length');
  }
  if (offset + payloadLength > frame.byteLength) throw new Error('Truncated gRPC protobuf payload');
  return frame.subarray(offset, offset + payloadLength);
};

const dohDnsHandler = async (payload) => {
  if (payload.byteLength < 2) throw new Error('Invalid DNS payload');
  const response = await fetch(DOH_ENDPOINT, {
    method: 'POST',
    headers: { 'content-type': 'application/dns-message' },
    body: payload.subarray(2),
  });
  if (!response.ok) throw new Error(`DNS upstream failed with ${response.status}`);
  const packet = new Uint8Array(await response.arrayBuffer());
  const out = new Uint8Array(packet.byteLength + 2);
  out[0] = (packet.byteLength >>> 8) & 0xff;
  out[1] = packet.byteLength & 0xff;
  out.set(packet, 2);
  return out;
};

const closeQuietly = (value) => {
  try {
    const pending = value?.close?.();
    if (pending?.catch) pending.catch(() => {});
  } catch {}
};

const cancelQuietly = (value) => {
  try {
    const pending = value?.cancel?.();
    if (pending?.catch) pending.catch(() => {});
  } catch {}
};

class ByteQueue {
  constructor() {
    this.chunks = [];
    this.length = 0;
    this.closed = false;
    this.error = null;
    this.waiters = [];
  }

  push(chunk) {
    if (this.closed || !chunk?.byteLength) return;
    this.chunks.push(chunk);
    this.length += chunk.byteLength;
    this.flush();
  }

  close(error = null) {
    if (this.closed) return;
    this.closed = true;
    this.error = error;
    this.flush();
  }

  async readExact(length) {
    while (this.length < length) {
      if (this.error) throw this.error;
      if (this.closed) throw new Error('Unexpected EOF');
      await new Promise((resolve) => this.waiters.push(resolve));
    }
    const out = new Uint8Array(length);
    let offset = 0;
    while (offset < length) {
      const chunk = this.chunks[0];
      const take = Math.min(chunk.byteLength, length - offset);
      out.set(take === chunk.byteLength ? chunk : chunk.subarray(0, take), offset);
      offset += take;
      this.length -= take;
      if (take === chunk.byteLength) this.chunks.shift();
      else this.chunks[0] = chunk.subarray(take);
    }
    return out;
  }

  flush() {
    const waiters = this.waiters.splice(0);
    for (const waiter of waiters) waiter();
  }
}

class WebSocketByteStream {
  constructor(webSocket) {
    this.webSocket = webSocket;
    this.queue = new ByteQueue();
    this.closed = false;

    webSocket.addEventListener('message', (event) => {
      try {
        this.queue.push(normalizeBinary(event.data));
      } catch (error) {
        this.queue.close(error);
      }
    });
    webSocket.addEventListener('close', () => {
      this.closed = true;
      this.queue.close();
    });
    webSocket.addEventListener('error', (event) => {
      this.closed = true;
      this.queue.close(event?.error || new Error('WebSocket error'));
    });
  }

  async readExact(length) {
    return this.queue.readExact(length);
  }

  async write(bytes) {
    if (this.closed) throw new Error('WebSocket closed');
    this.webSocket.send(bytes);
  }

  close(code = 1000, reason = 'done') {
    if (this.closed) return;
    this.closed = true;
    this.queue.close();
    try {
      this.webSocket.close(code, reason);
    } catch {}
  }
}

class GrpcByteStream {
  constructor(body) {
    this.queue = new ByteQueue();
    this.closed = false;
    this.responseController = null;
    this.reader = body?.getReader?.() ?? null;
    this.response = new Response(
      new ReadableStream({
        start: (controller) => {
          this.responseController = controller;
        },
        cancel: () => {
          this.close();
        },
      }),
      {
        status: 200,
        headers: {
          'content-type': GRPC_CONTENT_TYPE,
          'grpc-status': '0',
          'grpc-accept-encoding': SUPPORTED_GRPC_ENCODING,
        },
      },
    );
    this.requestPump = this.startPump();
  }

  async startPump() {
    if (!this.reader) {
      this.queue.close(new Error('Missing gRPC request body'));
      return;
    }
    let pending = EMPTY_BYTES;
    try {
      while (true) {
        const { done, value } = await this.reader.read();
        if (done) break;
        if (!value?.byteLength) continue;
        pending = concatUint8Arrays(pending, normalizeBinary(value));
        while (pending.byteLength >= 5) {
          const compressed = pending[0];
          if (compressed !== 0) throw new Error('Compressed gRPC frames are not supported');
          const frameLength = ((pending[1] << 24) | (pending[2] << 16) | (pending[3] << 8) | pending[4]) >>> 0;
          if (pending.byteLength < frameLength + 5) break;
          const frame = pending.subarray(5, 5 + frameLength);
          this.queue.push(decodeGrpcPayload(frame));
          pending = pending.subarray(5 + frameLength);
        }
      }
      if (pending.byteLength) throw new Error('Incomplete gRPC frame');
      this.queue.close();
    } catch (error) {
      this.queue.close(error);
      this.close();
    } finally {
      cancelQuietly(this.reader);
    }
  }

  async readExact(length) {
    return this.queue.readExact(length);
  }

  async write(bytes) {
    if (this.closed) throw new Error('gRPC response closed');
    this.responseController.enqueue(concatUint8Arrays(makeGrpcPayloadPrefix(bytes.byteLength), bytes));
  }

  close() {
    if (this.closed) return;
    this.closed = true;
    this.queue.close();
    cancelQuietly(this.reader);
    try {
      this.responseController?.close();
    } catch {}
  }
}

class SequentialAead {
  constructor(keyBytes, useAes) {
    this.keyBytes = keyBytes;
    this.useAes = useAes;
    this.nonce = new Uint8Array(12);
    this.cryptoKeyPromise = useAes
      ? crypto.subtle.importKey('raw', keyBytes, { name: 'AES-GCM' }, false, ['encrypt', 'decrypt'])
      : null;
  }

  static async create(contextBytes, unitedKey, useAes) {
    const key = blake3(unitedKey, { context: contextBytes, dkLen: 32 });
    return new SequentialAead(key, useAes);
  }

  async encrypt(plaintext, additionalData = EMPTY_BYTES) {
    const nonce = this.nonce.slice();
    incrementNonce(this.nonce);
    return this.encryptWithNonce(nonce, plaintext, additionalData);
  }

  async decrypt(ciphertext, additionalData = EMPTY_BYTES) {
    const nonce = this.nonce.slice();
    incrementNonce(this.nonce);
    return this.decryptWithNonce(nonce, ciphertext, additionalData);
  }

  async encryptWithNonce(nonce, plaintext, additionalData = EMPTY_BYTES) {
    if (this.useAes) {
      const cryptoKey = await this.cryptoKeyPromise;
      const result = await crypto.subtle.encrypt(
        { name: 'AES-GCM', iv: nonce, additionalData, tagLength: 128 },
        cryptoKey,
        plaintext,
      );
      return new Uint8Array(result);
    }
    return chacha20poly1305(this.keyBytes, nonce, additionalData).encrypt(plaintext);
  }

  async decryptWithNonce(nonce, ciphertext, additionalData = EMPTY_BYTES) {
    if (this.useAes) {
      const cryptoKey = await this.cryptoKeyPromise;
      const result = await crypto.subtle.decrypt(
        { name: 'AES-GCM', iv: nonce, additionalData, tagLength: 128 },
        cryptoKey,
        ciphertext,
      );
      return new Uint8Array(result);
    }
    return chacha20poly1305(this.keyBytes, nonce, additionalData).decrypt(ciphertext);
  }
}

class EncryptedStream {
  constructor(transport, aead, peerAead, prelude = EMPTY_BYTES) {
    this.transport = transport;
    this.aead = aead;
    this.peerAead = peerAead;
    this.prelude = prelude;
  }

  async write(plaintext) {
    let wrotePrelude = false;
    for (let offset = 0; offset < plaintext.byteLength || (!plaintext.byteLength && !wrotePrelude); offset += 8192) {
      if (this.prelude.byteLength) {
        const prelude = this.prelude;
        this.prelude = EMPTY_BYTES;
        await this.transport.write(prelude);
        wrotePrelude = true;
        if (!plaintext.byteLength) break;
      }
      const chunk = plaintext.subarray(offset, Math.min(offset + 8192, plaintext.byteLength));
      if (!chunk.byteLength) break;
      const header = encodeHeader(chunk.byteLength + 16);
      const ciphertext = await this.aead.encrypt(chunk, header);
      await this.transport.write(concatUint8Arrays(header, ciphertext));
    }
  }

  async readRecord() {
    const header = await this.transport.readExact(5);
    const length = decodeHeader(header);
    const ciphertext = await this.transport.readExact(length);
    return this.peerAead.decrypt(ciphertext, header);
  }

  close() {
    this.transport.close();
  }
}

class TicketStore {
  constructor() {
    this.sessions = new Map();
  }

  reap() {
    const now = Date.now();
    for (const [key, session] of this.sessions) {
      if (session.expiresAt <= now) this.sessions.delete(key);
    }
  }

  create(ticketConfig, pfsKey) {
    if (ticketConfig.from <= 0 && ticketConfig.to <= 0) return { ticket: null, seconds: 0 };
    const seconds = ticketConfig.to > ticketConfig.from
      ? randomIntInclusive(ticketConfig.from, ticketConfig.to)
      : ticketConfig.from;
    if (seconds <= 0) return { ticket: null, seconds: 0 };
    const ticket = randomBytes(16);
    ticket.set(encodeLength(seconds), 0);
    this.sessions.set(encodeBase64Url(ticket), {
      pfsKey,
      expiresAt: Date.now() + seconds * 1000,
      usedNfsKeys: new Set(),
    });
    return { ticket, seconds };
  }

  consume(ticketBytes, nfsKey) {
    this.reap();
    const key = encodeBase64Url(ticketBytes);
    const session = this.sessions.get(key);
    if (!session) return null;
    if (session.expiresAt <= Date.now()) {
      this.sessions.delete(key);
      return null;
    }
    const nfsKeyId = encodeBase64Url(nfsKey);
    if (session.usedNfsKeys.has(nfsKeyId)) throw new Error('Replay detected');
    session.usedNfsKeys.add(nfsKeyId);
    return session;
  }
}

const loadRuntimeConfig = (env) => {
  const uuidBytes = parseUuidBytes(env.UUID);
  const decryption = parseDecryptionConfig(env.VLESS_ENCRYPTION_DECRYPTION, env.VLESS_ENCRYPTION_AUTH);
  return {
    path: env.VLESS_ENCRYPTION_PATH || DEFAULT_PATH,
    uuidBytes,
    decryption,
  };
};

const decryptStaticRelay = (auth, relay) => {
  if (auth.kind === 'x25519') {
    if (relay[31] > 127) throw new Error('Invalid X25519 relay');
    return x25519.getSharedSecret(auth.privateKey, relay);
  }
  return ml_kem768.decapsulate(relay, auth.privateKey);
};

const writeFragments = async (transport, bytes, paddingSchedule) => {
  if (!bytes.byteLength) return;
  const lens = paddingSchedule.lens.slice();
  const gaps = paddingSchedule.gaps;
  if (lens.length) lens[0] += bytes.byteLength - paddingSchedule.total;
  let offset = 0;
  for (let i = 0; i < lens.length; i++) {
    const length = Math.max(0, lens[i]);
    if (length > 0) {
      await transport.write(bytes.subarray(offset, Math.min(offset + length, bytes.byteLength)));
      offset += length;
      if (offset >= bytes.byteLength) break;
    }
    if (i < gaps.length) await sleep(gaps[i]);
  }
  if (offset < bytes.byteLength) await transport.write(bytes.subarray(offset));
};

const performHandshake = async (transport, runtimeConfig, ticketStore) => {
  const { auth, mode, ticket, padding } = runtimeConfig.decryption;
  const iv = await transport.readExact(16);
  let relay = await transport.readExact(auth.relayLength);
  if (mode === 'xorpub') relay = applyXorPub(relay, auth.publicKey, iv);
  const nfsKey = decryptStaticRelay(auth, relay);
  const encryptedLength = await transport.readExact(18);

  let useAes = true;
  let nfsAead = await SequentialAead.create(iv, nfsKey, true);
  let decryptedLength;
  try {
    decryptedLength = await nfsAead.decrypt(encryptedLength);
  } catch {
    useAes = false;
    nfsAead = await SequentialAead.create(iv, nfsKey, false);
    decryptedLength = await nfsAead.decrypt(encryptedLength);
  }

  const length = decodeLength(decryptedLength);

  if (length === 32) {
    const encryptedTicket = await transport.readExact(32);
    const ticketBytes = await nfsAead.decrypt(encryptedTicket);
    const session = ticketStore.consume(ticketBytes, nfsKey);
    if (!session) throw new Error('Expired ticket');
    const unitedKey = concatUint8Arrays(session.pfsKey, nfsKey);
    const prelude = randomBytes(16);
    const aead = await SequentialAead.create(prelude, unitedKey, useAes);
    const peerAead = await SequentialAead.create(encryptedTicket, unitedKey, useAes);
    return { encryptedStream: new EncryptedStream(transport, aead, peerAead, prelude) };
  }

  if (length < 1232) throw new Error(`Unexpected encrypted PFS length: ${length}`);

  const encryptedPfsPublicKey = await transport.readExact(length);
  const peerPfsPublicKey = await nfsAead.decrypt(encryptedPfsPublicKey);
  const peerMlKemPublicKey = peerPfsPublicKey.subarray(0, 1184);
  const peerX25519PublicKey = peerPfsPublicKey.subarray(1184, 1216);

  const { cipherText: mlKemCipherText, sharedSecret: mlKemSharedSecret } = ml_kem768.encapsulate(peerMlKemPublicKey);
  const serverX25519SecretKey = x25519.utils.randomSecretKey();
  const serverX25519PublicKey = x25519.getPublicKey(serverX25519SecretKey);
  const x25519SharedSecret = x25519.getSharedSecret(serverX25519SecretKey, peerX25519PublicKey);

  const pfsKey = concatUint8Arrays(mlKemSharedSecret, x25519SharedSecret);
  const unitedKey = concatUint8Arrays(pfsKey, nfsKey);
  const serverPfsPublicKey = concatUint8Arrays(mlKemCipherText, serverX25519PublicKey);

  const aead = await SequentialAead.create(serverPfsPublicKey, unitedKey, useAes);
  const peerAead = await SequentialAead.create(peerPfsPublicKey, unitedKey, useAes);
  const encryptedServerPfsPublicKey = await nfsAead.encryptWithNonce(MAX_NONCE, serverPfsPublicKey);

  const ticketState = ticketStore.create(ticket, pfsKey);
  const ticketBytes = ticketState.ticket ?? new Uint8Array(16);
  const encryptedTicket = await aead.encrypt(ticketBytes);

  const paddingSchedule = createPaddingSchedule(padding.paddingLens, padding.paddingGaps);
  const serverPaddingLength = paddingSchedule.total;
  const serverPadding = serverPaddingLength > 0 ? randomBytes(serverPaddingLength - 18) : EMPTY_BYTES;
  const encryptedPaddingLength = await aead.encrypt(encodeLength(serverPaddingLength));
  const encryptedPadding = serverPaddingLength > 0 ? await aead.encrypt(serverPadding) : EMPTY_BYTES;
  const serverHello = concatUint8Arrays(encryptedServerPfsPublicKey, encryptedTicket, encryptedPaddingLength, encryptedPadding);
  await writeFragments(transport, serverHello, paddingSchedule);

  const peerPaddingLength = decodeLength(await nfsAead.decrypt(await transport.readExact(18)));
  if (peerPaddingLength > 0) await nfsAead.decrypt(await transport.readExact(peerPaddingLength));

  return { encryptedStream: new EncryptedStream(transport, aead, peerAead) };
};

const readInitialRequest = async (encryptedStream, uuidBytes) => {
  let buffer = EMPTY_BYTES;
  while (buffer.byteLength < MAX_INITIAL_REQUEST_BYTES) {
    const record = await encryptedStream.readRecord();
    buffer = concatUint8Arrays(buffer, record);
    const parsed = parseVlessRequest(buffer, uuidBytes);
    if (parsed.status === 'incomplete') continue;
    if (parsed.status !== 'ok') throw new Error('Invalid VLESS request');
    return {
      parsedRequest: parsed.parsedRequest,
      initialPayload: buffer.subarray(parsed.parsedRequest.dataOffset),
    };
  }
  throw new Error('Initial request too large');
};

const handleDnsSession = async (encryptedStream, parsedRequest, initialPayload) => {
  const responsePayload = await dohDnsHandler(initialPayload);
  await encryptedStream.write(concatUint8Arrays(makeVlessResponseHeader(parsedRequest.version), responsePayload));
};

const startTcpBridge = async (encryptedStream, parsedRequest, initialPayload) => {
  const socket = connect({ hostname: parsedRequest.host, port: parsedRequest.port });
  await socket.opened;
  const upstreamReader = socket.readable.getReader();
  const upstreamWriter = socket.writable.getWriter();
  let headerSent = false;
  let uploadClosed = false;

  try {
    if (initialPayload.byteLength) await upstreamWriter.write(initialPayload);

    const uploadPump = (async () => {
      try {
        while (true) {
          const payload = await encryptedStream.readRecord();
          if (payload.byteLength) await upstreamWriter.write(payload);
        }
      } catch {
        if (!uploadClosed) {
          uploadClosed = true;
          closeQuietly(upstreamWriter);
        }
      }
    })();

    const downloadPump = (async () => {
      while (true) {
        const { done, value } = await upstreamReader.read();
        if (done) break;
        const payload = normalizeBinary(value);
        if (!payload.byteLength) continue;
        if (!headerSent) {
          headerSent = true;
          await encryptedStream.write(concatUint8Arrays(makeVlessResponseHeader(parsedRequest.version), payload));
        } else {
          await encryptedStream.write(payload);
        }
      }
    })();

    await Promise.race([uploadPump, downloadPump]);
    if (!headerSent) await encryptedStream.write(makeVlessResponseHeader(parsedRequest.version));
  } finally {
    uploadClosed = true;
    encryptedStream.close();
    closeQuietly(upstreamWriter);
    cancelQuietly(upstreamReader);
    closeQuietly(socket);
  }
};

const runTransportSession = async (transport, runtimeConfig, ticketStore) => {
  const { encryptedStream } = await performHandshake(transport, runtimeConfig, ticketStore);
  try {
    const { parsedRequest, initialPayload } = await readInitialRequest(encryptedStream, runtimeConfig.uuidBytes);
    if (parsedRequest.isDns) await handleDnsSession(encryptedStream, parsedRequest, initialPayload);
    else await startTcpBridge(encryptedStream, parsedRequest, initialPayload);
  } finally {
    encryptedStream.close();
  }
};

export class VlessEncryptionDo extends DurableObject {
  constructor(state, env) {
    super(state, env);
    this.env = env;
    this.runtimeConfig = loadRuntimeConfig(env);
    this.ticketStore = new TicketStore();
  }

  async fetch(request) {
    const url = new URL(request.url);
    if (url.pathname !== this.runtimeConfig.path) return createNotFoundResponse();

    if (isWebSocketRequest(request)) {
      const pair = new WebSocketPair();
      const client = pair[0];
      const server = pair[1];
      server.accept();
      void runTransportSession(new WebSocketByteStream(server), this.runtimeConfig, this.ticketStore).catch((error) => {
        console.error('[vless-encryption-do/ws] session failed:', error?.stack || error?.message || String(error));
        try {
          server.close(1011, 'session-failed');
        } catch {}
      });
      return new Response(null, { status: 101, webSocket: client });
    }

    if (isGrpcRequest(request)) {
      const encoding = (request.headers.get('grpc-encoding') || '').trim().toLowerCase();
      if (encoding && encoding !== SUPPORTED_GRPC_ENCODING) {
        return new Response(null, {
          status: 200,
          headers: {
            'content-type': GRPC_CONTENT_TYPE,
            'grpc-status': '12',
            'grpc-message': encodeURIComponent(`Unsupported grpc-encoding: ${encoding}`),
          },
        });
      }
      const transport = new GrpcByteStream(request.body);
      void runTransportSession(transport, this.runtimeConfig, this.ticketStore).catch((error) => {
        console.error('[vless-encryption-do/grpc] session failed:', error?.stack || error?.message || String(error));
        transport.close();
      });
      return transport.response;
    }

    return new Response('Expected WebSocket or gRPC', { status: 426 });
  }
}

export default {
  fetch(request, env) {
    const runtimeConfig = loadRuntimeConfig(env);
    const url = new URL(request.url);
    if (request.method === 'GET' && url.pathname === `${runtimeConfig.path}/info`) {
      return createJsonResponse({
        path: runtimeConfig.path,
        transport: ['websocket', 'grpc'],
        decryption: runtimeConfig.decryption.raw,
        uuid_required: true,
        auth_kind: runtimeConfig.decryption.auth.kind,
        auth_public_key_base64url: encodeBase64Url(runtimeConfig.decryption.auth.publicKey),
        auth_public_key_hex: Array.from(runtimeConfig.decryption.auth.publicKey, (byte) => byte.toString(16).padStart(2, '0')).join(''),
        supported: {
          scheme: ['mlkem768x25519plus'],
          mode: ['native', 'xorpub'],
          ticket: runtimeConfig.decryption.ticket,
          padding: true,
          transport: ['websocket', 'grpc'],
        },
      });
    }

    if (url.pathname !== runtimeConfig.path) return createNotFoundResponse();
    const id = env.VLESS_ENCRYPTION_DO.idFromName('singleton');
    return env.VLESS_ENCRYPTION_DO.get(id).fetch(request);
  },
};
