import BlockEquilibration

/-!
Axioms of the headline theorems. Run with `lake build BlockEquilibrationAudit`; every line must read
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms BlockEquilibration.mainTheorem
#print axioms BlockEquilibration.relErrorBound
#print axioms BlockEquilibration.depthCorollary
#print axioms BlockEquilibration.circuitTheorem
#print axioms BlockEquilibration.designCorollary
#print axioms BlockEquilibration.theoremR
#print axioms BlockEquilibration.theoremRDepth
#print axioms BlockEquilibration.theoremRQubit
