#!/bin/sh
# usage: external_check.sh [Turan5|Three|Powers|PowersFive]
# Exports the theorems with everything they depend on and checks them with nanoda, an independent kernel written in Rust.
# Needs `leanexport` and `nanoda_bin` (part of the Lean 4.36.0 toolchain), Python 3, about 11 GB of memory; with 4 threads 15 minutes for Turan5, 2 h 20 min for Three, 2 minutes for Powers and 2 h 30 min for PowersFive.
set -e
cd "$(dirname "$0")/.."
case "${1:-Turan5}" in
Turan5) M=Turan5.Main; T="Turan5.densityBound Turan5.densityLimit Turan5.stability Turan5.localComparison Turan5.linearStability Turan5.optimalSplit Turan5.exactMaximum Turan5.exactMaximumFull";;
Three) M=Three.Main; T="Three.weighted Three.convexBound Three.fixedCodegree Three.sharp Three.density Three.stability Three.sumOdd Three.exactMaximum Three.exactPowers Three.exactSquares Three.splitUnique Three.splitMonotone Three.sizes Three.ties";;
Powers) M=Powers.FinalFour; T="Powers.final_oddValue Powers.final_mainIneq Powers.final_thresholdUpper Powers.final_thresholdLower Powers.final_notOptimal Powers.final_notOptimalLinear Powers.final_admHand Powers.final_admSmall Powers.final_largeExponents Powers.final_bound Powers.final_bound_sharp Powers.final_stab Powers.final_count Powers.final_exact Powers.final_hinge Powers.final_convexFour Powers.final_powersFour Powers.final_edgeDensity Powers.final_splitFour Powers.final_lam_gt Powers.final_localFour Powers.final_sizes Powers.final_sizes_consecutive Powers.final_squaresOdd Powers.rangeFour Powers.final_fourBound Powers.final_stableFour Powers.final_stableLinear Powers.final_fourExact Powers.final_squaresFour Powers.final_uniqueFour";;
PowersFive) M=PowersFive.Final; T="PowersFive.rangeFive PowersFive.final_fiveBound PowersFive.final_fiveBest PowersFive.final_fiveExact PowersFive.final_classification PowersFive.final_splitFive PowersFive.final_splitFiveFull PowersFive.final_grid PowersFive.final_sizesFive PowersFive.final_sizesExpansion PowersFive.final_localFive PowersFive.final_stableFive PowersFive.final_stableRate PowersFive.final_uniqueFive PowersFive.final_bound";;
esac
D=$(mktemp -d)
lake env leanexport $M -- $T > "$D/all.export"
python3 - "$D" $T <<'P'
import json, sys
d, names = sys.argv[1], sys.argv[2:]
json.dump({"export_file_path": d + "/all.export", "use_stdin": False,
           "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
           "nat_extension": True, "string_extension": True, "num_threads": 4, "pp_declars": names, "pp_to_stdout": True},
          open(d + "/config.json", "w"))
P
lake env nanoda_bin "$D/config.json" && echo "accepted"
rm -r "$D"
