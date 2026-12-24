import StrongKDesign.Bridge2
import StrongKDesign.Hyp
import StrongKDesign.Sandwich.Assembly2

/-!
# Assembly of the sandwiching bound, part (ii), and `OneSidedSandwich` (Eisert notes, §3.3)

Part (ii) of `OneSidedSandwich` (`StrongKDesign/Hyp.lean`): the last letter of the word is `U†` or `Uᵀ`. It
reduces to part (i) for `U† = B† V† A†`. Letters are exchanged by `flipQ` (`U ↔ U†`, `Uᵀ ↔ Ū`), so that
`(flipQ Q)(U†) = Q(U)`. An experiment on the word `w` for `U` is then the same experiment on the word `flipW w` for
`U†`, and the Haar measure is invariant under `U ↦ U†`.

## Main results

* `flipQ`, `flipW`: the letter exchange, with `flipQ_apply : (flipQ Q).apply Uᴴ = Q.apply U`, `kProb_flipW` and
  `wordLink_flipW`.
* `haarLaw_conjTranspose`: `E_Haar f(U†) = E_Haar f(U)`.
* `wordErrLe_flip`: `WordErrLe μ w ε` gives `WordErrLe μ† (flipW w) ε` for the law `μ†` of `U†`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The letter exchange -/

/-- The letter exchange `U ↔ U†`, `Uᵀ ↔ Ū`: `(flipQ Q)(U†) = Q(U)`. -/
def flipQ : Query → Query
  | .fwd => .adj
  | .trans => .conj
  | .adj => .fwd
  | .conj => .trans

theorem flipQ_apply {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) : (flipQ Q).apply Uᴴ = Q.apply U := by
  cases Q <;> ext i j <;> simp [flipQ, Query.apply]

/-- The word with every letter exchanged. -/
def flipW {r : ℕ} (w : Word r) : Word r := fun j => flipQ (w j)

theorem flipW_apply {r : ℕ} (w : Word r) (j : Fin r) : flipW w j = flipQ (w j) := rfl

theorem wordLink_flipW {ι : Type*} {r : ℕ} (w : Word r) (U : Matrix ι ι ℂ) :
    wordLink (flipW w) Uᴴ = wordLink w U := by
  simp only [wordLink, flipW_apply, flipQ_apply]

section Experiments

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem kOutput_flipW {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kOutput (flipW w) c Uᴴ = kOutput w c U := by
  simp only [kOutput, queryStep, flipW_apply, flipQ_apply]

theorem kProb_flipW {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb (flipW w) c Uᴴ o = kProb w c U o := by
  simp only [kProb, kOutput_flipW]

end Experiments

/-! ## Inversion -/

/-- The Haar law is invariant under `U ↦ U†`. -/
theorem haarLaw_conjTranspose (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    haarLaw (fun U => f Uᴴ) = haarLaw f := by
  unfold haarLaw
  exact integral_inv_eq_self (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q))

/-- **Inversion of experiments.** If every experiment on `w` has error at most `ε` for `μ`, then every experiment on
`flipW w` has error at most `ε` for the law of `U†`, `U ∼ μ`. -/
theorem wordErrLe_flip {μ : Avg n q} {r : ℕ} {w : Word r} {ε : ℝ} (h : WordErrLe μ w ε) :
    WordErrLe (fun f => μ fun U => f Uᴴ) (flipW w) ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 : ∀ o, (fun U => kProb (flipW w) c Uᴴ o) = fun U => kProb w c U o :=
    fun o => funext fun U => kProb_flipW w c U o
  have h2 : ∀ o, haarLaw (n := n) (q := q) (fun U => kProb (flipW w) c U o) = haarLaw (fun U => kProb w c U o) :=
    fun o => (haarLaw_conjTranspose (fun U => kProb (flipW w) c U o)).symm.trans (congrArg haarLaw (h1 o))
  show tv (fun o => μ fun U => kProb (flipW w) c Uᴴ o) (fun o => haarLaw fun U => kProb (flipW w) c U o) ≤ ε
  simp only [h1, h2]
  exact h α κ Ω c

end StrongKDesign
