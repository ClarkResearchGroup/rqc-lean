import Designs.TwoCopies.ConnectedBlocks.Equilibration
import Designs.TwoCopies.ConnectedBlocks.CircuitDesign

/-! # Axioms of the theorems on connected blocks

Run with `lake build Designs.TwoCopies.ConnectedBlocksAudit`; every line must read
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms BlockEquilibration.mainTheorem
#print axioms BlockEquilibration.relErrorBound
#print axioms BlockEquilibration.depthCorollary
#print axioms BlockEquilibration.circuitTheorem
#print axioms BlockEquilibration.designCorollary
