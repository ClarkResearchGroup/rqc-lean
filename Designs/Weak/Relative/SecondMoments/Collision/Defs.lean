import Designs.TwoCopies.ConnectedBlocks.CircuitDesign
import Designs.TwoCopies.Criteria.SameKernel

/-!
# Collision probability and relative error: definitions

Notation for the comparison of the relative error of a circuit with its mean collision probability, two copies. Labels
`x ∈ {±1}ⁿ` say on each site whether the two copies are symmetric or antisymmetric; `piWeight q` is their product law
and `schedKernel q S` the transition kernel of a schedule `S` (the first gate of the list acts first).

* `act q S f`: the gates of `S` applied to a density `f` with respect to `piWeight q`, the first gate first.
* `relDev q S a b`: relative deviation of the kernel of `S` from its Haar value. At `a = b = plus` it is the relative
  deviation of the mean collision probability.
* `xFactor`, `zFactor`, `blockProd`: the functions `χ_R - q^{-|R|}` and `1 - q^{-|R|} χ_R` of a set `R` of sites, and
  products of them.
* `setBasis q A`: the product of `x_i - 1/q` over `A` and of `1 - x_i/q` over the other sites. `setStep` and `setAct`
  are the action of one gate and of a schedule on coefficients in this basis.
* `unitState q P ζ`: the product law conditioned on the parity `ζ R` of every part `R` of a partition `P`.
* `LooseRare q c η f`: `f` is a mixture of unit states whose parts are single sites, sets with at least `c` sites, or
  the set of all sites, and all sites of `Z` are single with probability at most `η ^ |Z|`.
* `cuts F A`: how often the membership in `A` changes along the list `F` of sites.

The last section has facts that several files use: bounds on the rates `moveRate` and `signCost`, and lemmas on
concatenated and reversed schedules and on the distance `|E Δ A|` of two sets.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-! ## Gates acting on densities -/

/-- `u = q/(q² + 1)`, the probability with which a gate moves one end of a set. -/
def moveRate (q : ℝ) : ℝ := q / (q ^ 2 + 1)

/-- `r = (q + 1)/(q - 1)`. -/
def signCost (q : ℝ) : ℝ := (q + 1) / (q - 1)

/-- The labels that are all `+`. -/
def plus : Config n := fun _ => true

/-- One gate as a conditional expectation. -/
def gateAvg (q : ℝ) (e : Gate n) : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) := (gateKernel q e).mulVecLin

/-- The gates of `S` applied to a density, the head of the list first. -/
def act (q : ℝ) : List (Gate n) → (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ)
  | [] => LinearMap.id
  | e :: S => act q S ∘ₗ gateAvg q e

/-- The density of the point mass at `a`. -/
def pointDensity (q : ℝ) (a : Config n) : Config n → ℝ := fun b => if b = a then (piWeight q a)⁻¹ else 0

/-- The density of `piWeight q` conditioned on the parity of `a`. -/
def haarDensity (q : ℝ) (a : Config n) : Config n → ℝ := fun b => sectorKernel q a b / piWeight q b

/-- Relative deviation of the kernel of `S` from the Haar value, for labels of equal parity. -/
def relDev (q : ℝ) (S : List (Gate n)) (a b : Config n) : ℝ := schedKernel q S a b / sectorWeight q b - 1

/-! ## Factors of blocks -/

/-- `χ_R - q^{-|R|}`. -/
def xFactor (q : ℝ) (R : Finset (Fin n)) (x : Config n) : ℝ := charF R x - q⁻¹ ^ R.card

/-- `1 - q^{-|R|} χ_R`. -/
def zFactor (q : ℝ) (R : Finset (Fin n)) (x : Config n) : ℝ := 1 - q⁻¹ ^ R.card * charF R x

/-- `xFactor` for the colour `true` (inside), `zFactor` for the colour `false` (outside). -/
def factor (q : ℝ) (c : Bool) (R : Finset (Fin n)) : Config n → ℝ := if c then xFactor q R else zFactor q R

/-- The product of the factors of a list of coloured blocks. -/
def blockProd (q : ℝ) (L : List (Bool × Finset (Fin n))) (x : Config n) : ℝ :=
  (L.map fun p => factor q p.1 p.2 x).prod

/-! ## The basis indexed by sets of sites -/

/-- `∏_{i ∈ A} (x_i - 1/q) ∏_{i ∉ A} (1 - x_i/q)`. -/
def setBasis (q : ℝ) (A : Finset (Fin n)) (x : Config n) : ℝ :=
  ∏ i, if i ∈ A then spin (x i) - q⁻¹ else 1 - q⁻¹ * spin (x i)

/-- One gate on coefficients in `setBasis`. -/
def setStep (q : ℝ) (e : Gate n) (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  if e.fst ∈ A ↔ e.snd ∈ A then c A
  else moveRate q * (c (insert e.fst (insert e.snd A)) + c ((A.erase e.fst).erase e.snd))

/-- A schedule on coefficients in `setBasis`, the head of the list first. -/
def setAct (q : ℝ) : List (Gate n) → (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ
  | [], c => c
  | e :: S, c => setAct q S (setStep q e c)

/-- Neither empty nor the set of all sites. -/
def Transient (A : Finset (Fin n)) : Prop := A ≠ ∅ ∧ A ≠ univ

instance (A : Finset (Fin n)) : Decidable (Transient A) := by unfold Transient; infer_instance

/-! ## Unit states -/

/-- `∏_R (1 + ζ_R χ_R)/(1 + ζ_R q^{-|R|})` over the parts `R` of `P`. -/
def unitState (q : ℝ) (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool) (x : Config n) : ℝ :=
  ∏ R ∈ P.parts, (1 + spin (ζ R) * charF R x) / (1 + spin (ζ R) * q⁻¹ ^ R.card)

/-- `f` is a mixture of unit states in which single sites are rare. -/
def LooseRare (q : ℝ) (c : ℕ) (η : ℝ) (f : Config n → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (P : Ω → Finpartition (univ : Finset (Fin n)))
    (ζ : Ω → Finset (Fin n) → Bool),
    (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧ (∀ x, f x = ∑ ω, w ω * unitState q (P ω) (ζ ω) x) ∧
    (∀ ω, ∀ R ∈ (P ω).parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ) ∧
    ∀ Z : Finset (Fin n), ∑ ω with ∀ z ∈ Z, {z} ∈ (P ω).parts, w ω ≤ η ^ Z.card

/-! ## Orders of the sites -/

/-- The number of neighbouring pairs of the list that `A` separates. -/
def cuts : List (Fin n) → Finset (Fin n) → ℕ
  | a :: b :: F, A => (if a ∈ A ↔ b ∈ A then 0 else 1) + cuts (b :: F) A
  | _, _ => 0

/-- `F` lists every site once. -/
def IsOrder (F : List (Fin n)) : Prop := F.Nodup ∧ ∀ i, i ∈ F

/-- The gates of `W` connect all sites. -/
def ConnectedWord (W : List (Gate n)) : Prop := (gateGraph W).Connected

/-- `m` copies of `W`, one after the other. -/
def repeated (W : List (Gate n)) (m : ℕ) : List (Gate n) := (List.replicate m W).flatten

/-- A step `T` on coefficients is monotone, and from a transient set with at least `m` cuts
along `F` it has total weight at most `κ m`, also when every changed site is charged a factor `y`. -/
def StepBound (F : List (Fin n)) (y : ℝ) (κ : ℕ → ℝ) (T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ) : Prop :=
  Monotone T ∧ ∀ (E A : Finset (Fin n)) (m : ℕ), 1 ≤ m → Transient A → m ≤ cuts F A →
    T (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤ κ m * y ^ (symmDiff E A).card

/-! ## Facts that several files use -/

theorem moveRate_pos {q : ℝ} (hq : 1 < q) : 0 < moveRate q :=
  div_pos (zero_lt_one.trans hq) (add_pos_of_nonneg_of_pos (sq_nonneg q) one_pos)

theorem two_mul_moveRate_lt {q : ℝ} (hq : 1 < q) : 2 * moveRate q < 1 := by
  have h1 : 0 < q ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg q) one_pos
  have h2 : 0 < (q - 1) ^ 2 := pow_pos (sub_pos.2 hq) 2
  have h3 : (q - 1) ^ 2 = q ^ 2 + 1 - 2 * q := by ring
  unfold moveRate
  rw [← mul_div_assoc, div_lt_one h1]
  linarith only [h2, h3]

/-- `u (1 + q⁻²) = q⁻¹`. -/
theorem moveRate_mul {q : ℝ} (hq : 1 < q) : moveRate q * (1 + q⁻¹ ^ 2) = q⁻¹ := by
  have hq0 : q ≠ 0 := by linarith
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  have h2 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  unfold moveRate
  rw [div_mul_eq_mul_div, div_eq_iff h1]
  linear_combination (q⁻¹ - q) * h2

theorem one_le_signCost {q : ℝ} (hq : 1 < q) : 1 ≤ signCost q := by
  have h0 : 0 < q - 1 := by linarith only [hq]
  unfold signCost
  rw [one_le_div h0]
  linarith only [hq]

theorem act_append {q : ℝ} (S T : List (Gate n)) (f : Config n → ℝ) : act q (S ++ T) f = act q T (act q S f) := by
  induction S generalizing f with
  | nil => rfl
  | cons e S ih => exact ih (gateAvg q e f)

theorem connectedWord_reverse {W : List (Gate n)} (h : ConnectedWord W) : ConnectedWord W.reverse := by
  have h1 : gateGraph W.reverse = gateGraph W := by
    unfold gateGraph
    simp only [List.mem_reverse]
  unfold ConnectedWord
  rw [h1]
  exact h

/-- Changing the membership of one site changes the distance to `E` by at most one. -/
theorem card_symmDiff_le_add_one (E : Finset (Fin n)) {A B : Finset (Fin n)} (z : Fin n)
    (h : ∀ x, x ≠ z → (x ∈ B ↔ x ∈ A)) : (symmDiff E B).card ≤ (symmDiff E A).card + 1 := by
  have hsub : symmDiff E B ⊆ insert z (symmDiff E A) := by
    intro x hx
    by_cases hxz : x = z
    · exact mem_insert.2 (Or.inl hxz)
    · refine mem_insert.2 (Or.inr ?_)
      rw [mem_symmDiff] at hx ⊢
      rw [h x hxz] at hx
      exact hx
  exact (card_le_card hsub).trans (card_insert_le _ _)

end BlockEquilibration.Collision

end
