/* Minimal C boundary glue for examples/cross_backend_sort.muro.
 *
 * Tested, not certified at backend crossings (tracked in issue #679 after #673).
 * Contains no sorting, comparison, swap, pass-counter, or checksum logic:
 * decodes the variable-length MCS1 v1 wire state frame, invokes Muro-emitted
 * passVec once along with bannerWord, phaseName, and phaseOfPass, prints the
 * hop line, and encodes the resulting state back to wire bytes.
 *
 * Wire frame format (little-endian, 20 + 4 * len bytes):
 *   bytes 0..3             : ASCII magic "MCS1"
 *   bytes 4..7             : version = 1 (u32)
 *   bytes 8..11            : len (u32, 0 <= len <= 1024)
 *   bytes 12..15           : pass (u32, 0 <= pass <= 1000000)
 *   bytes 16..19           : checksum (u32)
 *   bytes 20..20+4*len-1   : len elements (u32 each)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "cross_backend_sort.h"

#define HEADER_LEN 20u
#define WIRE_VERSION 1u
#define MAX_ARRAY_LEN 1024u
#define MAX_PASS 1000000u
#define MAX_WIRE_LEN (HEADER_LEN + 4u * MAX_ARRAY_LEN)
#define MAX_HEX_LEN (2u * MAX_WIRE_LEN)

typedef struct {
  uint32_t len;
  uint32_t pass;
  uint32_t checksum;
  uint32_t elems[MAX_ARRAY_LEN];
} WireState;

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int decode_hex(const char *hex, uint8_t *out, size_t *out_len) {
  size_t hlen = strlen(hex);
  if ((hlen % 2u) != 0u || hlen < 2u * HEADER_LEN || hlen > MAX_HEX_LEN) {
    return 0;
  }
  size_t blen = hlen / 2u;
  for (size_t i = 0; i < blen; i++) {
    int hi = hex_nibble(hex[2u * i]);
    int lo = hex_nibble(hex[2u * i + 1u]);
    if (hi < 0 || lo < 0) return 0;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  *out_len = blen;
  return 1;
}

static void encode_hex(const uint8_t *in, size_t blen, char *out) {
  static const char digits[] = "0123456789abcdef";
  for (size_t i = 0; i < blen; i++) {
    out[2u * i] = digits[(in[i] >> 4) & 0x0Fu];
    out[2u * i + 1u] = digits[in[i] & 0x0Fu];
  }
  out[2u * blen] = '\0';
}

static uint32_t read_u32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void write_u32_le(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);
  p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu);
  p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static int decode_wire(const uint8_t *raw, size_t raw_len, WireState *st) {
  if (raw_len < HEADER_LEN) {
    fprintf(stderr, "c_hop: truncated wire header\n");
    return 0;
  }
  if (raw[0] != 'M' || raw[1] != 'C' || raw[2] != 'S' || raw[3] != '1') {
    fprintf(stderr, "c_hop: bad wire magic\n");
    return 0;
  }
  uint32_t version = read_u32_le(raw + 4);
  if (version != WIRE_VERSION) {
    fprintf(stderr, "c_hop: unsupported wire version %u\n", (unsigned)version);
    return 0;
  }
  uint32_t len = read_u32_le(raw + 8);
  uint32_t pass = read_u32_le(raw + 12);
  uint32_t checksum = read_u32_le(raw + 16);
  if (len > MAX_ARRAY_LEN) {
    fprintf(stderr, "c_hop: array length out of range %u\n", (unsigned)len);
    return 0;
  }
  if (pass > MAX_PASS) {
    fprintf(stderr, "c_hop: pass counter out of range %u\n", (unsigned)pass);
    return 0;
  }
  size_t expected_len = (size_t)HEADER_LEN + 4u * (size_t)len;
  if (raw_len != expected_len) {
    fprintf(stderr, "c_hop: wire byte length %zu does not match len=%u\n", raw_len, (unsigned)len);
    return 0;
  }
  st->len = len;
  st->pass = pass;
  st->checksum = checksum;
  for (uint32_t i = 0; i < len; i++) {
    st->elems[i] = read_u32_le(raw + HEADER_LEN + 4u * (size_t)i);
  }
  return 1;
}

static int encode_wire(const WireState *st, uint8_t *raw, size_t *raw_len) {
  if (st->len > MAX_ARRAY_LEN || st->pass > MAX_PASS) {
    fprintf(stderr, "c_hop: state field out of range\n");
    return 0;
  }
  raw[0] = 'M';
  raw[1] = 'C';
  raw[2] = 'S';
  raw[3] = '1';
  write_u32_le(raw + 4, WIRE_VERSION);
  write_u32_le(raw + 8, st->len);
  write_u32_le(raw + 12, st->pass);
  write_u32_le(raw + 16, st->checksum);
  for (uint32_t i = 0; i < st->len; i++) {
    write_u32_le(raw + HEADER_LEN + 4u * (size_t)i, st->elems[i]);
  }
  *raw_len = (size_t)HEADER_LEN + 4u * (size_t)st->len;
  return 1;
}

static Vec g_vnil_sentinel = { muro__tag_Vec_vnil, { 0 } };

static Vec *mk_vec(const uint32_t *words, size_t n) {
  Vec *res = &g_vnil_sentinel;
  for (size_t k = 0; k < n; k++) {
    Vec *node = (Vec *)malloc(sizeof(Vec));
    if (!node) abort();
    node->muro__field_tag = muro__tag_Vec_vcons;
    node->muro__as.vcons.muro__f_0 = (muro__nat)k;
    node->muro__as.vcons.muro__f_1 = (muro__slot)words[n - 1u - k];
    node->muro__as.vcons.muro__f_2 = res;
    res = node;
  }
  return res;
}

static void free_vec_cons(Vec *v) {
  while (v != NULL && v->muro__field_tag == muro__tag_Vec_vcons) {
    Vec *next = v->muro__as.vcons.muro__f_2;
    free(v);
    v = next;
  }
}

static int read_state_vec(Vec *v, uint32_t expected_len, WireState *st) {
  size_t expected_lanes = (size_t)expected_len + 3u;
  uint32_t lanes[MAX_ARRAY_LEN + 3u];
  size_t count = 0;
  for (Vec *cur = v; cur->muro__field_tag == muro__tag_Vec_vcons; cur = cur->muro__as.vcons.muro__f_2) {
    if (count >= expected_lanes) return 0;
    lanes[count] = (uint32_t)cur->muro__as.vcons.muro__f_1;
    count++;
  }
  if (count != expected_lanes) return 0;
  if (lanes[0] != expected_len || lanes[1] > MAX_PASS) return 0;
  st->len = lanes[0];
  st->pass = lanes[1];
  st->checksum = lanes[2];
  for (uint32_t i = 0; i < expected_len; i++) {
    st->elems[i] = lanes[3u + i];
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: c_hop <wire_hex>\n");
    return 1;
  }
  uint8_t raw_in[MAX_WIRE_LEN];
  size_t raw_in_len = 0;
  if (!decode_hex(argv[1], raw_in, &raw_in_len)) {
    fprintf(stderr, "c_hop: invalid hex wire frame\n");
    return 1;
  }
  WireState in_st;
  if (!decode_wire(raw_in, raw_in_len, &in_st)) {
    return 1;
  }

  uint8_t raw_echo[MAX_WIRE_LEN];
  size_t raw_echo_len = 0;
  char hex_buf[MAX_HEX_LEN + 1u];
  if (!encode_wire(&in_st, raw_echo, &raw_echo_len)) return 1;
  encode_hex(raw_echo, raw_echo_len, hex_buf);
  printf("DECODED_IN %s\n", hex_buf);

  size_t m = (size_t)in_st.len + 3u;
  uint32_t xs_words[MAX_ARRAY_LEN + 3u];
  uint32_t ys_words[MAX_ARRAY_LEN + 3u];
  xs_words[0] = in_st.len;
  xs_words[1] = in_st.pass;
  xs_words[2] = in_st.checksum;
  for (uint32_t i = 0; i < in_st.len; i++) {
    xs_words[3u + i] = in_st.elems[i];
  }
  for (size_t j = 0; j < m; j++) {
    ys_words[j] = (uint32_t)j;
  }

  Vec *xs = mk_vec(xs_words, m);
  Vec *ys = mk_vec(ys_words, m);
  Vec *out = passVec(in_st.len, in_st.pass, xs, ys);
  WireState out_st;
  int ok = read_state_vec(out, in_st.len, &out_st);
  free_vec_cons(xs);
  free_vec_cons(ys);
  free_vec_cons(out);
  if (!ok) {
    fprintf(stderr, "c_hop: invalid emitted passVec output\n");
    return 1;
  }

  uint8_t raw_out[MAX_WIRE_LEN];
  size_t raw_out_len = 0;
  if (!encode_wire(&out_st, raw_out, &raw_out_len)) return 1;
  encode_hex(raw_out, raw_out_len, hex_buf);

  muro__str banner = bannerWord();
  muro__str pname = phaseName(phaseOfPass(in_st.pass));
  printf("PASS %s %.*s pass %u on C (phase=%.*s, len=%u, checksum=%u): [",
         hex_buf,
         (int)banner.n, banner.p,
         (unsigned)out_st.pass,
         (int)pname.n, pname.p,
         (unsigned)out_st.len,
         (unsigned)out_st.checksum);
  for (uint32_t i = 0; i < out_st.len; i++) {
    if (i > 0u) printf(", ");
    printf("%u", (unsigned)out_st.elems[i]);
  }
  printf("]\n");

  printf("ENCODED_OUT %s\n", hex_buf);
  return 0;
}
