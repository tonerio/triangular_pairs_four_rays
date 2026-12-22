module

import all Solution
import all Signed
import all Boundary
meta import Lean

#print axioms TriangularPairs.four_ray_classification
#print axioms TriangularPairs.sharp_obstruction
#print axioms TriangularPairs.local_iff
#print axioms TriangularPairs.local_global_gap
#print axioms TriangularPairs.strict_cut_required
#print axioms Arxiv.«2608.27697».infinite_sporadic_no_triangular_pair
#print axioms TriangularPairs.Signed.check_iff
#print axioms TriangularPairs.Boundary.all_edges

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for m in #[`Solution, `Signed, `Boundary] do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let cs := env.header.moduleData[i]!.constNames
    if cs.isEmpty then throwError "empty module {m}"
    for c in cs do
      for ax in ← collectAxioms c do
        unless allowed.contains ax do throwError "{c} assumes {ax}"
    logInfo m!"Checked {cs.size} declarations in {m}"
