import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels

/-!
# `Zeta4Facts d`: the five ζ_μ identities (AX5) as a hypothesis structure

`Zeta4Facts d` bundles the five ζ_μ identities (**AX5**, field `zeta_four`: the values of `ψ_{δ+μ}(1+c)` for
the five partitions `μ ⊢ 4`) that the fluctuation channel (`Fluct/Process.lean`, `Fluct.zeta4_psi`) uses as its
only classical input.  The structure is proved outright as `CChannel.zeta4Facts` in `CChannel/Zeta4Proof.lean`;
the accessors `Zeta4Facts.zeta_4`, `zeta_31`, `zeta_22`, `zeta_211`, `zeta_1111` give the five identities one by one.
-/

open Rqc (partLabel)
open Rqc.PowerSums
open Rqc.Spherical Finset

namespace CChannel

/-- **AX5** (Lemma m2, Step 1; proved as `CChannel.zeta4Facts`):
`ζ_μ := ψ_{δ+μ}(1+c)`, `p_j = p c j`; the five identities of plan 2.14, valid for `d ≥ 4`
(so that `(1⁴)` fits), `c` injective, `‖c‖ < 1`, `Σ c = 0`. -/
structure Zeta4Facts (d : ℕ) : Prop where
  zeta_four : ∀ (c : Fin d → ℝ), 4 ≤ d → Function.Injective c → ‖c‖ < 1 → ∑ i, c i = 0 →
    (alternantPsi (partLabel d [4]) (fun i => 1 + c i)
        = 1 + 12 * (p c 2 / 2) / (d * (d + 1)) + 24 * (p c 3 / 3) / (d * (d + 1) * (d + 2))
          + 24 * (p c 4 / 4 + p c 2 ^ 2 / 8) / (d * (d + 1) * (d + 2) * (d + 3))) ∧
    (alternantPsi (partLabel d [3, 1]) (fun i => 1 + c i)
        = 1 + 8 * (p c 2 / 2) / (d * (d + 1)) - 4 * (p c 2 / 2) / (d * (d - 1))
          + 8 * (p c 3 / 3) / (d * (d + 1) * (d + 2)) - 8 * (p c 3 / 3) / ((d - 1) * d * (d + 1))
          - 8 * (p c 4 / 4 + p c 2 ^ 2 / 8) / ((d - 1) * d * (d + 1) * (d + 2))) ∧
    (alternantPsi (partLabel d [2, 2]) (fun i => 1 + c i)
        = 1 + 6 * (p c 2 / 2) / (d * (d + 1)) - 6 * (p c 2 / 2) / (d * (d - 1))
          - 12 * (p c 3 / 3) / ((d - 1) * d * (d + 1))
          + 12 * (p c 2 ^ 2 / 4) / ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1))) ∧
    (alternantPsi (partLabel d [2, 1, 1]) (fun i => 1 + c i)
        = 1 + 4 * (p c 2 / 2) / (d * (d + 1)) - 8 * (p c 2 / 2) / (d * (d - 1))
          - 8 * (p c 3 / 3) / ((d - 1) * d * (d + 1)) + 8 * (p c 3 / 3) / (d * (d - 1) * (d - 2))
          + 8 * (p c 4 / 4 - p c 2 ^ 2 / 8) / ((d - 2) * (d - 1) * d * (d + 1))) ∧
    (alternantPsi (partLabel d [1, 1, 1, 1]) (fun i => 1 + c i)
        = 1 - 12 * (p c 2 / 2) / (d * (d - 1)) + 24 * (p c 3 / 3) / (d * (d - 1) * (d - 2))
          + 24 * (-(p c 4 / 4) + p c 2 ^ 2 / 8) / (d * (d - 1) * (d - 2) * (d - 3)))

namespace Zeta4Facts

variable {d : ℕ}

theorem zeta_4 (H : Zeta4Facts d) (c : Fin d → ℝ) (hd : 4 ≤ d) (hc : Function.Injective c)
    (hn : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    alternantPsi (partLabel d [4]) (fun i => 1 + c i)
      = 1 + 12 * (p c 2 / 2) / (d * (d + 1)) + 24 * (p c 3 / 3) / (d * (d + 1) * (d + 2))
        + 24 * (p c 4 / 4 + p c 2 ^ 2 / 8) / (d * (d + 1) * (d + 2) * (d + 3)) :=
  (H.zeta_four c hd hc hn hc0).1

theorem zeta_31 (H : Zeta4Facts d) (c : Fin d → ℝ) (hd : 4 ≤ d) (hc : Function.Injective c)
    (hn : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    alternantPsi (partLabel d [3, 1]) (fun i => 1 + c i)
      = 1 + 8 * (p c 2 / 2) / (d * (d + 1)) - 4 * (p c 2 / 2) / (d * (d - 1))
        + 8 * (p c 3 / 3) / (d * (d + 1) * (d + 2)) - 8 * (p c 3 / 3) / ((d - 1) * d * (d + 1))
        - 8 * (p c 4 / 4 + p c 2 ^ 2 / 8) / ((d - 1) * d * (d + 1) * (d + 2)) :=
  (H.zeta_four c hd hc hn hc0).2.1

theorem zeta_22 (H : Zeta4Facts d) (c : Fin d → ℝ) (hd : 4 ≤ d) (hc : Function.Injective c)
    (hn : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    alternantPsi (partLabel d [2, 2]) (fun i => 1 + c i)
      = 1 + 6 * (p c 2 / 2) / (d * (d + 1)) - 6 * (p c 2 / 2) / (d * (d - 1))
        - 12 * (p c 3 / 3) / ((d - 1) * d * (d + 1))
        + 12 * (p c 2 ^ 2 / 4) / ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) :=
  (H.zeta_four c hd hc hn hc0).2.2.1

theorem zeta_211 (H : Zeta4Facts d) (c : Fin d → ℝ) (hd : 4 ≤ d) (hc : Function.Injective c)
    (hn : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    alternantPsi (partLabel d [2, 1, 1]) (fun i => 1 + c i)
      = 1 + 4 * (p c 2 / 2) / (d * (d + 1)) - 8 * (p c 2 / 2) / (d * (d - 1))
        - 8 * (p c 3 / 3) / ((d - 1) * d * (d + 1)) + 8 * (p c 3 / 3) / (d * (d - 1) * (d - 2))
        + 8 * (p c 4 / 4 - p c 2 ^ 2 / 8) / ((d - 2) * (d - 1) * d * (d + 1)) :=
  (H.zeta_four c hd hc hn hc0).2.2.2.1

theorem zeta_1111 (H : Zeta4Facts d) (c : Fin d → ℝ) (hd : 4 ≤ d) (hc : Function.Injective c)
    (hn : ‖c‖ < 1) (hc0 : ∑ i, c i = 0) :
    alternantPsi (partLabel d [1, 1, 1, 1]) (fun i => 1 + c i)
      = 1 - 12 * (p c 2 / 2) / (d * (d - 1)) + 24 * (p c 3 / 3) / (d * (d - 1) * (d - 2))
        + 24 * (-(p c 4 / 4) + p c 2 ^ 2 / 8) / (d * (d - 1) * (d - 2) * (d - 3)) :=
  (H.zeta_four c hd hc hn hc0).2.2.2.2

end Zeta4Facts


end CChannel
