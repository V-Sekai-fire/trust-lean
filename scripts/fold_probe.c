/* A probe for the optimizing mode (scripts/vsrel_crosscheck.sh): a literal pair for every operation it folds, the
 * identities it removes, and folds it must not make (a result at 2^31 or above, a shift by 32). */
#include "fold_probe.h"

uint32_t fold_probe(uint32_t x, uint32_t *restrict out) {
uint32_t i = 0u; (void)i;
{ i = ((3u + 4u) * x); i = ((2u * 3u) + (10u - 4u)); i = ((12u & 10u) ^ (5u | 2u)); i = ((1u << 4u) + (256u >> 4u)); i = (i + 0u); i = ((x >> 3u) | (1u << 4u)); out[(i * 1u)] = (x & 4294967295u); i = ((2147483647u + 2u) + x); i = ((1u << 32u) + (3u - 5u)); return i; }
}
