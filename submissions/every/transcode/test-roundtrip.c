#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "conv.h"
int main(int argc, char **argv) {
  static u8 o[OLD_F], n[NEW_F], o2[OLD_F];
  int bad = 0;
  for (int a = 1; a + 1 < argc; a += 2) {
    FILE *f = fopen(argv[a], "rb"); fread(o, 1, OLD_F, f); fclose(f);
    int r = rf_old_to_new(o, n);
    if (r) { printf("enc fail %d %s\n", r, argv[a]); bad++; continue; }
    FILE *g = fopen(argv[a+1], "rb"); static u8 ref[NEW_F]; fread(ref, 1, NEW_F, g); fclose(g);
    if (memcmp(n, ref, NEW_F)) { printf("mismatch vs python %s\n", argv[a]); bad++; }
    r = rf_new_to_old(n, o2);
    if (r || memcmp(o, o2, OLD_F)) { printf("roundtrip fail %d %s\n", r, argv[a]); bad++; }
  }
  printf("done bad=%d\n", bad);
  return bad;
}
