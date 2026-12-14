/* Honest endpoints for BMM's receiver encoding with fresh ElGamal randomness
 * per ciphertext. The group is Ristretto255. The KDF binds the public batch
 * nonce, row and branch; the nonce is session context known to both endpoints.
 * Compile with: cc -O3 -march=native bench-bmm-ristretto.c -lsodium -o bench-bmm
 */
#include <sodium.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { n = 128, group_bytes = 32, tag_bytes = 32, message_bytes = 16 };
typedef unsigned char Point[group_bytes];
typedef unsigned char Scalar[crypto_core_ristretto255_SCALARBYTES];
typedef unsigned char Tag[tag_bytes];
typedef unsigned char Message[message_bytes];
typedef struct { Point r; Tag c[2]; } First;
typedef struct { Point Y; Message masked; } Cipher;
static First first[n];
static Cipher second[n][2];
static Scalar secret[n];
static Message messages[n][2], recovered[n];
static unsigned char choices[n], sid[32];

static double time_ms(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec * 1000.0 + t.tv_nsec / 1000000.0;
}

static void hash(unsigned char *out, size_t outlen, unsigned char domain, int row,
                 int branch, const unsigned char *x, size_t nx,
                 const unsigned char *y, size_t ny) {
    crypto_generichash_state h;
    const unsigned char suffix[] = {domain, (unsigned char)row, (unsigned char)branch};
    crypto_generichash_init(&h, NULL, 0, outlen);
    crypto_generichash_update(&h, sid, sizeof sid);
    crypto_generichash_update(&h, suffix, sizeof suffix);
    crypto_generichash_update(&h, x, nx);
    if (ny) crypto_generichash_update(&h, y, ny);
    crypto_generichash_final(&h, out, outlen);
}

static void hash_point(Point p, int row, int branch, const Tag chat) {
    unsigned char uniform[crypto_core_ristretto255_HASHBYTES];
    hash(uniform, sizeof uniform, 0, row, branch, chat, tag_bytes, NULL, 0);
    crypto_core_ristretto255_from_hash(p, uniform);
}

static void masked_tag(Tag out, const Tag mask, int row, int b, const First *packet) {
    Tag pad;
    hash(pad, sizeof pad, 1, row, b, packet->r, group_bytes, packet->c[b], tag_bytes);
    for (size_t j = 0; j < tag_bytes; ++j) out[j] = pad[j] ^ mask[j];
}

static void mask_message(Message out, const Message in, int row, int b, const Point shared) {
    Message pad;
    hash(pad, sizeof pad, 2, row, b, shared, group_bytes, NULL, 0);
    for (size_t j = 0; j < message_bytes; ++j) out[j] = pad[j] ^ in[j];
}

static void make_first(int i) {
    int b = choices[i];
    Point pk, offset;
    Tag chat;
    randombytes_buf(chat, sizeof chat);
    randombytes_buf(first[i].c[b], tag_bytes);
    crypto_core_ristretto255_scalar_random(secret[i]);
    if (crypto_scalarmult_ristretto255_base(pk, secret[i])) abort();
    hash_point(offset, i, b, chat);
    if (crypto_core_ristretto255_sub(first[i].r, pk, offset)) abort();
    masked_tag(first[i].c[1-b], chat, i, b, &first[i]);
}

static void encrypt_pair(int i) {
    for (int b = 0; b < 2; ++b) {
        Tag chat;
        Point offset, pk, shared;
        Scalar a;
        masked_tag(chat, first[i].c[1-b], i, b, &first[i]);
        hash_point(offset, i, b, chat);
        if (crypto_core_ristretto255_add(pk, first[i].r, offset)) abort();
        crypto_core_ristretto255_scalar_random(a);
        if (crypto_scalarmult_ristretto255_base(second[i][b].Y, a)) abort();
        if (crypto_scalarmult_ristretto255(shared, a, pk)) abort();
        mask_message(second[i][b].masked, messages[i][b], i, b, shared);
    }
}

static void decrypt(int i) {
    int b = choices[i];
    Point shared;
    if (crypto_scalarmult_ristretto255(shared, secret[i], second[i][b].Y)) abort();
    mask_message(recovered[i], second[i][b].masked, i, b, shared);
}

int main(void) {
    if (sodium_init() < 0) return 1;
    _Static_assert(sizeof(First) == 96 && sizeof(Cipher) == 48, "wire layout");
    puts("trial,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms");
    for (int trial = 0; trial < 33; ++trial) {
        randombytes_buf(sid, sizeof sid);
        randombytes_buf(choices, sizeof choices);
        for (int i = 0; i < n; ++i) choices[i] &= 1;
        randombytes_buf(messages, sizeof messages);
        double t0 = time_ms();
        for (int i = 0; i < n; ++i) make_first(i);
        double t1 = time_ms();
        for (int i = 0; i < n; ++i) encrypt_pair(i);
        double t2 = time_ms();
        for (int i = 0; i < n; ++i) decrypt(i);
        double t3 = time_ms();
        for (int i = 0; i < n; ++i)
            if (memcmp(recovered[i], messages[i][choices[i]], message_bytes)) return 1;
        printf("%d,%zu,%zu,%.3f,%.3f,%.3f\n", trial, sizeof second, sizeof first,
               t2-t1, (t1-t0)+(t3-t2), t3-t0);
    }
    return 0;
}

