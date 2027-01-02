/* Minimal C boundary glue for examples/cross_backend_hello.muro.
 *
 * Tested, not certified (tracked in issue #679 after #673).
 * Contains no step logic: decodes the 20-byte first-order wire state,
 * invokes Muro-emitted stepVec, helloWord, phaseName, and phaseOfCode,
 * prints each hop line, and encodes the resulting state back to wire bytes.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "cross_backend_hello.h"

#define WIRE_LEN 20u
#define HEX_LEN 40u
#define WIRE_VERSION 1u
#define MAX_EXACT_F32_INT 16777215u
#define MAX_PHASE 3u

typedef struct {
  uint32_t step;
  uint32_t phase;
  uint32_t checksum;
} WireState;

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int decode_hex(const char *hex, uint8_t out[WIRE_LEN]) {
  if (strlen(hex) != HEX_LEN) return 0;
  for (size_t i = 0; i < WIRE_LEN; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return 0;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  return 1;
}

static void encode_hex(const uint8_t in[WIRE_LEN], char out[HEX_LEN + 1]) {
  static const char digits[] = "0123456789abcdef";
  for (size_t i = 0; i < WIRE_LEN; i++) {
    out[2 * i] = digits[(in[i] >> 4) & 0x0Fu];
    out[2 * i + 1] = digits[in[i] & 0x0Fu];
  }
  out[HEX_LEN] = '\0';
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

static int decode_wire(const uint8_t raw[WIRE_LEN], WireState *st) {
  if (raw[0] != 'M' || raw[1] != 'C' || raw[2] != 'H' || raw[3] != '1') {
    fprintf(stderr, "c_hop: bad wire magic\n");
    return 0;
  }
  uint32_t version = read_u32_le(raw + 4);
  if (version != WIRE_VERSION) {
    fprintf(stderr, "c_hop: unsupported wire version %u\n", (unsigned)version);
    return 0;
  }
  uint32_t step = read_u32_le(raw + 8);
  uint32_t phase = read_u32_le(raw + 12);
  uint32_t checksum = read_u32_le(raw + 16);
  if (step > MAX_EXACT_F32_INT || phase > MAX_PHASE || checksum > MAX_EXACT_F32_INT) {
    fprintf(stderr, "c_hop: wire field out of range\n");
    return 0;
  }
  st->step = step;
  st->phase = phase;
  st->checksum = checksum;
  return 1;
}

static int encode_wire(WireState st, uint8_t raw[WIRE_LEN]) {
  if (st.step > MAX_EXACT_F32_INT || st.phase > MAX_PHASE || st.checksum > MAX_EXACT_F32_INT) {
    fprintf(stderr, "c_hop: state field out of range\n");
    return 0;
  }
  raw[0] = 'M';
  raw[1] = 'C';
  raw[2] = 'H';
  raw[3] = '1';
  write_u32_le(raw + 4, WIRE_VERSION);
  write_u32_le(raw + 8, st.step);
  write_u32_le(raw + 12, st.phase);
  write_u32_le(raw + 16, st.checksum);
  return 1;
}

static uint32_t f2u(float f) {
  uint32_t b;
  memcpy(&b, &f, 4);
  return b;
}

static float u2f(uint32_t b) {
  float f;
  memcpy(&f, &b, 4);
  return f;
}

static int f32_bits_to_exact_u32(uint32_t bits, uint32_t *out) {
  if (bits == 0u) {
    *out = 0u;
    return 1;
  }
  if ((bits >> 31) != 0u) return 0;
  if (((bits >> 23) & 0xFFu) == 0xFFu) return 0;
  float f = u2f(bits);
  if (!(f >= 0.0f && f <= (float)MAX_EXACT_F32_INT)) return 0;
  uint32_t iv = (uint32_t)f;
  if (f2u((float)iv) != bits) return 0;
  *out = iv;
  return 1;
}

static Vec g_vnil_sentinel = { muro__tag_Vec_vnil, { 0 } };

static Vec *mk_vec(const uint32_t *bits, size_t n) {
  Vec *res = &g_vnil_sentinel;
  for (size_t k = 0; k < n; k++) {
    Vec *node = (Vec *)malloc(sizeof(Vec));
    if (!node) abort();
    node->muro__field_tag = muro__tag_Vec_vcons;
    node->muro__as.vcons.muro__f_0 = (muro__nat)k;
    node->muro__as.vcons.muro__f_1 = (muro__slot)bits[n - 1 - k];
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

static int read_state_vec(Vec *v, WireState *st) {
  uint32_t lanes[3];
  size_t count = 0;
  for (Vec *cur = v; cur->muro__field_tag == muro__tag_Vec_vcons; cur = cur->muro__as.vcons.muro__f_2) {
    if (count >= 3u) return 0;
    uint32_t bits = (uint32_t)cur->muro__as.vcons.muro__f_1;
    if (!f32_bits_to_exact_u32(bits, &lanes[count])) return 0;
    count++;
  }
  if (count != 3u || lanes[1] > MAX_PHASE) return 0;
  st->step = lanes[0];
  st->phase = lanes[1];
  st->checksum = lanes[2];
  return 1;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: c_hop <wire_hex> <steps>\n");
    return 1;
  }
  uint8_t raw_in[WIRE_LEN];
  if (!decode_hex(argv[1], raw_in)) {
    fprintf(stderr, "c_hop: invalid hex wire frame\n");
    return 1;
  }
  WireState st;
  if (!decode_wire(raw_in, &st)) {
    return 1;
  }
  char *endp = NULL;
  unsigned long steps = strtoul(argv[2], &endp, 10);
  if (argv[2][0] == '\0' || endp == NULL || *endp != '\0' || steps == 0ul || steps > 10000ul) {
    fprintf(stderr, "c_hop: invalid step count\n");
    return 1;
  }

  uint8_t raw_echo[WIRE_LEN];
  char hex_buf[HEX_LEN + 1];
  if (!encode_wire(st, raw_echo)) return 1;
  encode_hex(raw_echo, hex_buf);
  printf("DECODED_IN %s\n", hex_buf);

  uint32_t sel_bits[3] = {f2u(0.0f), f2u(1.0f), f2u(2.0f)};
  for (unsigned long k = 1; k <= steps; k++) {
    uint32_t state_bits[3] = {
      f2u((float)st.step),
      f2u((float)st.phase),
      f2u((float)st.checksum)
    };
    Vec *xs = mk_vec(state_bits, 3u);
    Vec *ys = mk_vec(sel_bits, 3u);
    Vec *out = stepVec(xs, ys);
    WireState next_st;
    int ok = read_state_vec(out, &next_st);
    free_vec_cons(xs);
    free_vec_cons(ys);
    free_vec_cons(out);
    if (!ok) {
      fprintf(stderr, "c_hop: invalid emitted stepVec output\n");
      return 1;
    }
    st = next_st;

    uint8_t raw_step[WIRE_LEN];
    if (!encode_wire(st, raw_step)) return 1;
    encode_hex(raw_step, hex_buf);

    muro__str greet = helloWord();
    muro__str pname = phaseName(phaseOfCode(st.phase));
    printf("STEP %lu %s %.*s from C, step %u (phase=%.*s, checksum=%u)\n",
           k,
           hex_buf,
           (int)greet.n, greet.p,
           (unsigned)st.step,
           (int)pname.n, pname.p,
           (unsigned)st.checksum);
  }

  uint8_t raw_out[WIRE_LEN];
  if (!encode_wire(st, raw_out)) return 1;
  encode_hex(raw_out, hex_buf);
  printf("ENCODED_OUT %s\n", hex_buf);
  return 0;
}
