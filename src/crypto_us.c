#include "crypto.h"

#include <openssl/sha.h>
#include <openssl/bio.h>
#include <openssl/evp.h>
#include <openssl/buffer.h>

int b64_encode(const unsigned char* in, int in_len, char* out, int out_len) {
  int ret = 0;
  BIO *b64 = BIO_new(BIO_f_base64());
  BIO *bio = BIO_new(BIO_s_mem());
  BIO_set_flags(b64, BIO_FLAGS_BASE64_NO_NL);
  BIO_push(b64, bio);
  ret = BIO_write(b64, in, in_len);
  BIO_flush(b64);
  if (ret > 0) {
    ret = BIO_read(bio, out, out_len);
  }
  
  BIO_free_all(b64);
  return ret;
}

