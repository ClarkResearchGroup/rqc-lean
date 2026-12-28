import Misc.Designs.Sharpenings.HubCircuit.ActiveChain
import Misc.Designs.Sharpenings.HubCircuit.ActiveHub
import Misc.Designs.Sharpenings.HubCircuit.ActiveLineDecay
import Misc.Designs.Sharpenings.HubCircuit.Assembly
import Misc.Designs.Sharpenings.HubCircuit.LabelChain
import Misc.Designs.Sharpenings.HubCircuit.LabelHub
import Misc.Designs.Sharpenings.HubCircuit.LabelMiddle

/-!
# Strong 2-designs with the fewest gates: the hub circuit

## Main result

* **`strongDesignFewGates`**: for `n` a power of two there is a fixed circuit with `(1 + o(1)) n log n / (4 log ((q² + 1)/2))`
  gates that is a strong 2-design with additive error `ε`. By `GateCountLower` (`Results/LowerBounds/GateCount`) no circuit
  with error at most `1/4` has fewer gates to leading order.

The proof puts the parts of this folder together: the middle of the circuit (`LabelMiddle`, with the decay estimate of
`ActiveLineDecay`), the chain of active sites (`ActiveChain`, `ActiveHub`), the chain of labels (`LabelChain`, `LabelHub`),
and the choice of the parameters (`Assembly`).
-/

noncomputable section

namespace StrongDesign

/-- **Strong 2-designs with few gates.** -/
theorem strongDesignFewGates : StrongDesignFewGates :=
  HubCircuit.strongDesignFewGates_of (fun _ _ => HubCircuit.midTheorem _ (HubCircuit.lineDecay _))
    (fun _ _ => HubCircuit.midTheorem _ (HubCircuit.lineDecay _)) HubCircuit.activeScrambler HubCircuit.labelScrambler
    HubCircuit.activeReduction HubCircuit.labelReduction HubCircuit.activeHub HubCircuit.labelHub

end StrongDesign

end
