#!/usr/bin/bash
# Every kernel, both inputs (.vsrel, .c), every format (microc, vsrel, c): the Lean path (convert) against the vsrel
# path (via-vsrel), byte for byte, written under the same names in two directories.
# Usage: [MODE=--optimize] VSREL_BIN=<dir> scripts/vsrel_crosscheck.sh <relations dir> <kernels dir> (after lake build
# vsrel_microc). The kernels dir holds generated .c files (morton2d_gen, phase_gen, scan_run_gen, as present).
B=${VSREL_BIN:?set VSREL_BIN to the dir with vsrel_to_json, vkrc and vkr_native}; export VSREL_TO_JSON=$B/vsrel_to_json VSREL_BIN=$B
T=$(cd "$(dirname "$0")/.." && pwd)/.lake/build/bin/vsrel_microc; R=${1:?the relations dir (hidama-logic-language relations/tools/microc)}
G=${2:?a dir with phase_gen.c and scan_run_gen.c (garrison server/src)}; X=$(mktemp -d); rm -rf $X; mkdir -p $X/in $X/L $X/V
pass=0; fail=0
cmpf() { if cmp -s "$1" "$2"; then pass=$((pass+1)); else fail=$((fail+1)); echo "  DIFFER $3"; fi; }
MODE=${MODE:-}   # MODE=--optimize compares the optimizing modes
srcs=""; for src in morton2d_gen phase_gen scan_run_gen fold_probe; do [ -f $G/$src.c ] && srcs="$srcs $src"; done
for src in $srcs; do $T convert $G/$src.c vsrel $X/in/$src >/dev/null; done   # inputs faithful: each path optimizes itself
# one function gives <src>.vsrel, several give <src>/<name>.vsrel
for V in $X/in/*/*.vsrel; do cp $V $X/in/$(basename $V); done
for V in $X/in/*.vsrel; do k=$(basename $V .vsrel); $T convert $V c $X/in/$k >/dev/null; done
for k in $(ls $X/in/*.vsrel | xargs -n1 basename | sed 's/.vsrel$//'); do
	for in in $X/in/$k.vsrel $X/in/$k.c; do kind=${in##*.}
		for fmt in microc vsrel c; do
			mkdir -p $X/L/$kind $X/V/$kind
			$T convert $MODE $in $fmt $X/L/$kind/${k}_$fmt >/dev/null 2>&1 || { echo "  lean failed $k $kind $fmt"; fail=$((fail+1)); continue; }
			$T via-vsrel $MODE $R $in $fmt $X/V/$kind/${k}_$fmt >/dev/null 2>$X/err || { echo "  vsrel failed $k $kind $fmt: $(head -c 160 $X/err)"; fail=$((fail+1)); continue; }
			case $fmt in microc) cmpf $X/L/$kind/${k}_$fmt $X/V/$kind/${k}_$fmt "$k $kind -> microc";;
				vsrel) cmpf $X/L/$kind/${k}_$fmt.vsrel $X/V/$kind/${k}_$fmt.vsrel "$k $kind -> vsrel";;
				c) cmpf $X/L/$kind/${k}_$fmt.c $X/V/$kind/${k}_$fmt.c "$k $kind -> .c"; cmpf $X/L/$kind/${k}_$fmt.h $X/V/$kind/${k}_$fmt.h "$k $kind -> .h";;
			esac
		done
	done
done
echo "same $pass, differ or failed $fail"
[ $fail = 0 ]
