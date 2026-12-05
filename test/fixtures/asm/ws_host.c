/* A WebSocket server host for the Cortex-M image of ws_server.muro.
 *
 * The host owns the octets and the transport. It frames the HTTP
 * request, computes Sec-WebSocket-Accept (SHA-1 and base64), unmasks
 * payloads, and writes replies. The generated code decides the
 * handshake (upgradeCheck), each frame header (parseHead, frameEvent),
 * and what the server owes next (the ws-server session stepper). Every
 * call is a plain AAPCS call into the generated labels. Output goes
 * through semihosting, which only the test harness provides.
 */
#include <stddef.h>
#include <stdint.h>

void sh_puts(const char *s);

/* The compiler may call these for struct copies. */
void *memcpy(void *d, const void *s, size_t n) {
  volatile uint8_t *o = d;
  const volatile uint8_t *i = s;
  while (n--) *o++ = *i++;
  return d;
}
void *memset(void *d, int c, size_t n) {
  volatile uint8_t *o = d;
  while (n--) *o++ = (uint8_t)c;
  return d;
}
void __aeabi_memcpy(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memcpy4(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memcpy8(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memset(void *d, size_t n, int c) { memset(d, c, n); }
void __aeabi_memset4(void *d, size_t n, int c) { memset(d, c, n); }
void __aeabi_memset8(void *d, size_t n, int c) { memset(d, c, n); }
void __aeabi_memclr(void *d, size_t n) { memset(d, 0, n); }
void __aeabi_memclr4(void *d, size_t n) { memset(d, 0, n); }
void __aeabi_memclr8(void *d, size_t n) { memset(d, 0, n); }

/* The image's layouts: a slice is (p, n); Head is seven U64 words. */
typedef struct { const uint8_t *p; uint32_t n; } muro_slice;
typedef struct { uint64_t kind, code, fin, op, len, hlen, masked; } Head;

uint32_t upgradeCheck(muro_slice method, muro_slice version, muro_slice upgrade,
                      muro_slice connection, muro_slice host, muro_slice ws_version,
                      uint64_t n_version, muro_slice key, uint64_t n_key);
uint64_t upgradeStatus(uint32_t u);
Head parseHead(muro_slice s, uint32_t role, uint64_t max_len);
uint32_t frameEvent(Head h);

uint32_t muro_sess_ws_server_init(uint32_t *st);
uint32_t muro_sess_ws_server_step(uint32_t *st, uint32_t dir, uint32_t kind, uint32_t word);
uint32_t muro_sess_ws_server_expect(const uint32_t *st);

enum { SEND = 1, RECV = 2, DATA = 8 };
enum { ROLE_SERVER = 0 };
enum { EV_DATA = 0, EV_PING = 1, EV_PONG = 2, EV_CLOSE = 3, EV_FAIL = 4 };

/* -- output ------------------------------------------------------------- */

static char line[2048];
static char *o;

static void put_s(const char *s) { while (*s) *o++ = *s++; }
static void put_hex(uint32_t v) {
  for (int s = 28; s >= 0; s -= 4) {
    uint32_t d = (v >> s) & 15u;
    *o++ = (char)(d < 10 ? '0' + d : 'a' + d - 10);
  }
}
static void put_byte(uint8_t b) {
  static const char hx[] = "0123456789abcdef";
  *o++ = hx[b >> 4];
  *o++ = hx[b & 15];
}
static void begin(void) { o = line; }
static void end_line(void) {
  *o++ = '\n';
  *o = 0;
  sh_puts(line);
}

/* -- SHA-1 and base64 (the host's part of the handshake) ----------------- */

static uint32_t rol(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }

static void sha1(const uint8_t *msg, uint32_t len, uint8_t out[20]) {
  uint32_t h[5] = {0x67452301u, 0xEFCDAB89u, 0x98BADCFEu, 0x10325476u, 0xC3D2E1F0u};
  uint8_t block[64];
  uint32_t total = len + 9;
  uint32_t blocks = (total + 63) >> 6;
  for (uint32_t b = 0; b < blocks; b++) {
    for (uint32_t i = 0; i < 64; i++) {
      uint32_t at = b * 64 + i;
      uint8_t v = 0;
      if (at < len) v = msg[at];
      else if (at == len) v = 0x80;
      else if (b == blocks - 1 && i >= 60) v = (uint8_t)((len * 8u) >> (8 * (63 - i)));
      block[i] = v;
    }
    uint32_t w[80];
    for (int i = 0; i < 16; i++)
      w[i] = (uint32_t)block[4 * i] << 24 | (uint32_t)block[4 * i + 1] << 16 |
             (uint32_t)block[4 * i + 2] << 8 | block[4 * i + 3];
    for (int i = 16; i < 80; i++) w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);
    uint32_t a = h[0], bb = h[1], c = h[2], d = h[3], e = h[4];
    for (int i = 0; i < 80; i++) {
      uint32_t f, k;
      if (i < 20) { f = (bb & c) | (~bb & d); k = 0x5A827999u; }
      else if (i < 40) { f = bb ^ c ^ d; k = 0x6ED9EBA1u; }
      else if (i < 60) { f = (bb & c) | (bb & d) | (c & d); k = 0x8F1BBCDCu; }
      else { f = bb ^ c ^ d; k = 0xCA62C1D6u; }
      uint32_t t = rol(a, 5) + f + e + k + w[i];
      e = d; d = c; c = rol(bb, 30); bb = a; a = t;
    }
    h[0] += a; h[1] += bb; h[2] += c; h[3] += d; h[4] += e;
  }
  for (int i = 0; i < 5; i++) {
    out[4 * i] = (uint8_t)(h[i] >> 24);
    out[4 * i + 1] = (uint8_t)(h[i] >> 16);
    out[4 * i + 2] = (uint8_t)(h[i] >> 8);
    out[4 * i + 3] = (uint8_t)h[i];
  }
}

static uint32_t base64(const uint8_t *in, uint32_t n, char *out) {
  static const char al[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  uint32_t k = 0;
  for (uint32_t i = 0; i < n; i += 3) {
    uint32_t v = (uint32_t)in[i] << 16;
    if (i + 1 < n) v |= (uint32_t)in[i + 1] << 8;
    if (i + 2 < n) v |= in[i + 2];
    out[k++] = al[(v >> 18) & 63];
    out[k++] = al[(v >> 12) & 63];
    out[k++] = i + 1 < n ? al[(v >> 6) & 63] : '=';
    out[k++] = i + 2 < n ? al[v & 63] : '=';
  }
  return k;
}

/* -- HTTP framing (the host's part) -------------------------------------- */

static muro_slice sl(const uint8_t *p, uint32_t n) {
  muro_slice s = {p, n};
  return s;
}

static uint8_t lower(uint8_t c) { return (c >= 'A' && c <= 'Z') ? (uint8_t)(c + 32) : c; }

static int name_is(const uint8_t *p, uint32_t n, const char *want) {
  uint32_t i = 0;
  for (; i < n && want[i]; i++)
    if (lower(p[i]) != (uint8_t)want[i]) return 0;
  return i == n && want[i] == 0;
}

typedef struct {
  muro_slice method, version, upgrade, connection, host, ws_version, key;
  uint32_t n_version, n_key;
} Fields;

static const uint8_t empty[1] = {0};

static void frame_request(const uint8_t *r, uint32_t n, Fields *f) {
  f->upgrade = f->connection = f->host = f->ws_version = f->key = sl(empty, 0);
  f->n_version = f->n_key = 0;
  uint32_t i = 0, start = 0;
  while (r[i] != ' ') i++;
  f->method = sl(r, i);
  i++;
  while (r[i] != ' ') i++;
  start = ++i;
  while (r[i] != '\r') i++;
  f->version = sl(r + start, i - start);
  i += 2;
  while (i + 1 < n && !(r[i] == '\r' && r[i + 1] == '\n')) {
    uint32_t ns = i;
    while (r[i] != ':') i++;
    uint32_t nn = i - ns;
    uint32_t vs = ++i;
    while (r[i] != '\r') i++;
    muro_slice v = sl(r + vs, i - vs);
    const uint8_t *np = r + ns;
    if (name_is(np, nn, "upgrade") && f->upgrade.n == 0) f->upgrade = v;
    else if (name_is(np, nn, "connection") && f->connection.n == 0) f->connection = v;
    else if (name_is(np, nn, "host") && f->host.n == 0) f->host = v;
    else if (name_is(np, nn, "sec-websocket-version")) {
      if (f->n_version++ == 0) f->ws_version = v;
    } else if (name_is(np, nn, "sec-websocket-key")) {
      if (f->n_key++ == 0) f->key = v;
    }
    i += 2;
  }
}

/* -- the connection ------------------------------------------------------ */

static uint8_t outbuf[512];

static void emit_out(uint32_t n) {
  begin();
  put_s("out ");
  for (uint32_t i = 0; i < n; i++) put_byte(outbuf[i]);
  end_line();
}

static void step_line(uint32_t *st, uint32_t r) {
  begin();
  put_s("step ");
  *o++ = (char)('0' + r);
  put_s(" expect ");
  put_hex(muro_sess_ws_server_expect(st));
  end_line();
}

static uint32_t copy_s(uint32_t at, const char *s) {
  while (*s) outbuf[at++] = (uint8_t)*s++;
  return at;
}

/* Three decimal digits, without a divide (Cortex-M0 has none). */
static uint32_t udec3(uint32_t at, uint32_t v) {
  volatile uint32_t d[3] = {0, 0, 0};
  while (v >= 100) { v -= 100; d[0]++; }
  while (v >= 10) { v -= 10; d[1]++; }
  d[2] = v;
  for (int i = 0; i < 3; i++) outbuf[at++] = (uint8_t)('0' + d[i]);
  return at;
}

static void connection(const uint8_t *req, uint32_t req_n, const uint8_t *fr, uint32_t fr_n) {
  uint32_t st[1];
  Fields f;
  frame_request(req, req_n, &f);
  uint32_t u = upgradeCheck(f.method, f.version, f.upgrade, f.connection, f.host,
                            f.ws_version, f.n_version, f.key, f.n_key);
  uint32_t status = (uint32_t)upgradeStatus(u);
  begin();
  put_s("upgrade ");
  put_hex(u);
  put_s(" status ");
  put_hex(status);
  end_line();

  muro_sess_ws_server_init(st);
  /* Refused events leave the state as it was. */
  uint32_t before = st[0];
  uint32_t r1 = muro_sess_ws_server_step(st, SEND, DATA, 0);
  uint32_t r2 = muro_sess_ws_server_step(st, RECV, DATA, 99);
  begin();
  put_s("probe ");
  *o++ = (char)('0' + r1);
  *o++ = ' ';
  *o++ = (char)('0' + r2);
  if (st[0] != before) *o++ = 'X';
  end_line();

  step_line(st, muro_sess_ws_server_step(st, RECV, DATA, u));

  uint32_t n;
  if (status == 101) {
    uint8_t buf[96], digest[20];
    char acc[28];
    /* The key without the surrounding whitespace upgradeCheck allowed. */
    const uint8_t *k = f.key.p;
    uint32_t kn = f.key.n;
    while (kn && (*k == ' ' || *k == '\t')) { k++; kn--; }
    while (kn && (k[kn - 1] == ' ' || k[kn - 1] == '\t')) kn--;
    const char *guid = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
    uint32_t m = 0;
    for (uint32_t i = 0; i < kn; i++) buf[m++] = k[i];
    for (uint32_t i = 0; guid[i]; i++) buf[m++] = (uint8_t)guid[i];
    sha1(buf, m, digest);
    uint32_t an = base64(digest, 20, acc);
    n = copy_s(0, "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"
                  "Connection: Upgrade\r\nSec-WebSocket-Accept: ");
    for (uint32_t i = 0; i < an; i++) outbuf[n++] = (uint8_t)acc[i];
    n = copy_s(n, "\r\n\r\n");
  } else {
    n = copy_s(0, "HTTP/1.1 ");
    n = udec3(n, status);
    n = copy_s(n, " Refused\r\nSec-WebSocket-Version: 13\r\n\r\n");
  }
  emit_out(n);
  step_line(st, muro_sess_ws_server_step(st, SEND, DATA, 0));

  uint32_t off = 0;
  while (off < fr_n) {
    Head h = parseHead(sl(fr + off, fr_n - off), ROLE_SERVER, 1u << 20);
    uint32_t ev = frameEvent(h);
    begin();
    put_s("head ");
    put_hex((uint32_t)h.kind);
    *o++ = ' ';
    put_hex((uint32_t)h.op);
    *o++ = ' ';
    put_hex((uint32_t)h.len);
    *o++ = ' ';
    put_hex((uint32_t)h.hlen);
    end_line();

    uint32_t r = muro_sess_ws_server_step(st, RECV, DATA, ev);
    begin();
    put_s("event ");
    put_hex(ev);
    put_s(" step ");
    *o++ = (char)('0' + r);
    if (r != 0) {
      put_s(" unexpected");
      end_line();
      break;
    }
    put_s(" expect ");
    put_hex(muro_sess_ws_server_expect(st));
    end_line();

    uint32_t hl = (uint32_t)h.hlen, pl = (uint32_t)h.len;
    const uint8_t *p = fr + off + hl;
    const uint8_t *mk = fr + off + hl - 4;
    n = 0;
    if (ev == EV_DATA || ev == EV_PING || ev == EV_CLOSE) {
      outbuf[n++] = (uint8_t)(ev == EV_DATA ? 0x80u | (uint32_t)h.op : ev == EV_PING ? 0x8Au : 0x88u);
      outbuf[n++] = (uint8_t)pl;
      for (uint32_t i = 0; i < pl; i++) outbuf[n++] = h.masked ? (uint8_t)(p[i] ^ mk[i & 3]) : p[i];
    } else if (ev == EV_FAIL) {
      outbuf[n++] = 0x88;
      outbuf[n++] = 2;
      outbuf[n++] = (uint8_t)((uint32_t)h.code >> 8);
      outbuf[n++] = (uint8_t)h.code;
    }
    if (n) {
      emit_out(n);
      step_line(st, muro_sess_ws_server_step(st, SEND, DATA, 0));
    }
    if (h.kind != 0) break;
    off += hl + pl;
  }
  begin();
  put_s("end");
  end_line();
}
