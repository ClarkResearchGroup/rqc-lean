import Designs.LowerBounds.StrongRelativeOrder.CutProof
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.Criteria.MixedLower
import Misc.Designs.ExactTwoDesigns.Basics

/-!
# One-dimensional brickwork: `n - 2` layers are never a strong 2-design

An operator that acts only on the first site has spread to at most `T + 1` sites after `T` layers of brickwork. If
`T ≤ n - 2`, it is still trivial at the last site, for every choice of the gates. One query to `U` and one to `Ū`
measure the Pauli strings of `U P U†`, where `P` is a Pauli operator at the first site (`hasExp_fwd_conj`). The outcome
"trivial at the last site" has probability `1` for the circuit, and at most `1/q` for a Haar random unitary.

* `isTriv_chainGates`, `isTriv_chainCircuit`: one layer, and `T` layers, spread an operator by one site, and by `T`
  sites.
* `sum_trivialOn_of_isTriv`: a unitary that is trivial at `y` has all its weight on the Pauli strings trivial at `y`.
* `exactBrickworkLower`: the error is at least `1 - 1/q`, for every joint law of the gates.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.MixedLower
open StrongRelativeOrder (IsTriv isTriv_embedGate commute_embedGate isTriv_siteOp siteIns siteIns_self siteIns_of_ne
  update_siteIns apply_siteIns)

variable {n q : ℕ}

/-! ## The light cone -/

/-- Conjugation by the product of the matrices `f 0, f 1, …`, where `f i` is a unitary on the sites `b + i` and
`b + i + 1`. If `A` is trivial beyond the site `c`, the result is `A` itself if `c < b`, and it is always trivial beyond
`c + 1`. -/
private theorem conj_ofFn_prod {c : ℕ} {A : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : ∀ z : Fin n, c < z.1 → IsTriv z A) :
    ∀ (m b : ℕ) (f : Fin m → Matrix (Reg n q) (Reg n q) ℂ),
      (∀ (i : Fin m) (z : Fin n), z.1 ≠ b + i.1 → z.1 ≠ b + i.1 + 1 →
        IsTriv z (f i) ∧ IsTriv z (f i)ᴴ) →
      (∀ (i : Fin m) (B : Matrix (Reg n q) (Reg n q) ℂ), (∀ z : Fin n, b + i.1 ≤ z.1 → IsTriv z B) →
        f i * B * (f i)ᴴ = B) →
      (c < b → (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ = A) ∧
        ∀ z : Fin n, c + 1 < z.1 → IsTriv z ((List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ) := by
  intro m
  induction m with
  | zero =>
    intro b f _ _
    have h1 : (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ = A := by
      rw [List.ofFn_zero, List.prod_nil, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
    exact ⟨fun _ => rfl, fun z hz => hA z (by omega)⟩
  | succ m ih =>
    intro b f hf1 hf2
    have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    have hs : ∀ i : Fin m, (i.succ : ℕ) = i.1 + 1 := fun _ => rfl
    obtain ⟨ih1, ih2⟩ := ih (b + 1) (fun i => f i.succ)
      (fun i z hz hz' => hf1 i.succ z (by have := hs i; omega) (by have := hs i; omega))
      (fun i B hB => hf2 i.succ B fun z hz => hB z (by have := hs i; omega))
    have hassoc : (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ =
        f 0 * ((List.ofFn fun i : Fin m => f i.succ).prod * A * ((List.ofFn fun i : Fin m => f i.succ).prod)ᴴ) *
          (f 0)ᴴ := by
      rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hfst : c < b → f 0 * ((List.ofFn fun i : Fin m => f i.succ).prod * A *
        ((List.ofFn fun i : Fin m => f i.succ).prod)ᴴ) * (f 0)ᴴ = A := by
      intro hc
      rw [ih1 (by omega)]
      exact hf2 0 A fun z hz => hA z (by omega)
    refine ⟨hfst, fun z hz => ?_⟩
    by_cases hc : c < b
    · rw [hfst hc]
      exact hA z (by omega)
    · obtain ⟨t1, t2⟩ := hf1 0 z (by omega) (by omega)
      exact (t1.mul (ih2 z hz)).mul t2

/-- One layer of brickwork spreads an operator by at most one site. -/
theorem isTriv_chainGates (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) {A : Matrix (Reg n q) (Reg n q) ℂ} {c : ℕ}
    (hA : ∀ z : Fin n, c < z.1 → IsTriv z A) (z : Fin n) (hz : c + 1 < z.1) :
    IsTriv z (chainGates r h * A * (chainGates r h)ᴴ) := by
  have hv1 : ∀ i : Fin (n - 1), (pathEdge n i).1.1.1 = i.1 := fun _ => rfl
  have hv2 : ∀ i : Fin (n - 1), (pathEdge n i).1.2.1 = i.1 + 1 := fun _ => rfl
  unfold chainGates
  refine (conj_ofFn_prod hA (n - 1) 0 (fun i : Fin (n - 1) => if i.1 % 2 = r then
    embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1) ?_ ?_).2 z hz
  · intro i w hw hw'
    by_cases hi : i.1 % 2 = r
    · have e1 : w ≠ (pathEdge n i).1.1 := fun e => by
        have e' := congrArg Fin.val e
        have := hv1 i
        omega
      have e2 : w ≠ (pathEdge n i).1.2 := fun e => by
        have e' := congrArg Fin.val e
        have := hv2 i
        omega
      simp only [ite_eq_left hi]
      refine ⟨isTriv_embedGate e1 e2 _, ?_⟩
      rw [conjTranspose_embedGate]
      exact isTriv_embedGate e1 e2 _
    · simp only [ite_eq_right hi, Matrix.conjTranspose_one]
      exact ⟨fun _ => Commute.one_right _, fun _ => Commute.one_right _⟩
  · intro i B hB
    by_cases hi : i.1 % 2 = r
    · simp only [ite_eq_left hi]
      have t1 : IsTriv (pathEdge n i).1.1 B := hB _ (by have := hv1 i; omega)
      have t2 : IsTriv (pathEdge n i).1.2 B := hB _ (by have := hv2 i; omega)
      have hc : embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * B =
          B * embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
        (commute_embedGate t1 t2 _).eq
      have hu : embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
          (embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ = 1 :=
        (Unitary.mem_iff.1 (Mixed.embedGate_mem_unitary (h i).2)).2
      rw [hc, Matrix.mul_assoc, hu, Matrix.mul_one]
    · simp only [ite_eq_right hi]
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The first layer of a brickwork circuit, split off. -/
private theorem chainCircuit_split {T : ℕ} (s : ℕ) (g : GateArray n q (T + 1)) :
    chainCircuit s g = chainCircuit (s + 1) (fun t : Fin T => g t.succ) * chainGates (s % 2) (g 0) := by
  simp only [chainCircuit, ofFn_reverse_prod_succ, Fin.val_succ, Fin.val_zero, add_zero, add_assoc, add_comm 1]

/-- `T` layers of brickwork spread an operator by at most `T` sites. -/
theorem isTriv_chainCircuit {T : ℕ} (s : ℕ) (g : GateArray n q T) {A : Matrix (Reg n q) (Reg n q) ℂ} {c : ℕ}
    (hA : ∀ z : Fin n, c < z.1 → IsTriv z A) (z : Fin n) (hz : c + T < z.1) :
    IsTriv z (chainCircuit s g * A * (chainCircuit s g)ᴴ) := by
  induction T generalizing s c A with
  | zero => simpa [chainCircuit] using hA z (by omega)
  | succ T ih =>
    have h1 : chainCircuit s g * A * (chainCircuit s g)ᴴ =
        chainCircuit (s + 1) (fun t : Fin T => g t.succ) *
          (chainGates (s % 2) (g 0) * A * (chainGates (s % 2) (g 0))ᴴ) *
          (chainCircuit (s + 1) (fun t : Fin T => g t.succ))ᴴ := by
      rw [chainCircuit_split, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact ih (s + 1) _ (isTriv_chainGates (s % 2) (g 0) hA) (by omega)

/-! ## The error -/

/-- An average over the law of the circuit is an average over the gates. -/
private theorem measureLaw_chainLaw {T : ℕ} (s : ℕ) (P : Measure (GateArray n q T))
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ApproxDesign.measureLaw (chainLaw s P) f = ∫ g, f (chainCircuit s g) ∂P := by
  show ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂chainLaw s P = _
  rw [chainLaw_eq_map]
  exact integral_map (continuous_chainCircuit_ug s).measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable

/-- An operator that is trivial at `y` does not change if the site `y` is averaged. -/
theorem siteAvg_of_isTriv [NeZero q] {y : Fin n} {M : Matrix (Reg n q) (Reg n q) ℂ} (h : IsTriv y M) :
    siteAvg y M = M := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have e : ∀ i : Reg n q, i = siteIns y (i y) fun k => i k.1 := fun i => by
    funext k
    by_cases hk : k = y
    · rw [hk, siteIns_self]
    · rw [siteIns_of_ne _ _ hk]
  ext i j
  change (if i y = j y then (∑ c, M (Function.update i y c) (Function.update j y c)) / (q : ℂ) else 0) = M i j
  split_ifs with hij
  · have hu : ∀ (i : Reg n q) (c : Fin q), Function.update i y c = siteIns y c fun k => i k.1 := fun i c =>
      (congrArg (fun i' => Function.update i' y c) (e i)).trans (update_siteIns y (i y) c _)
    have hc : ∀ c, M (Function.update i y c) (Function.update j y c) = M i j := fun c => by
      rw [hu i, hu j, apply_siteIns h c (i y), ← e i, hij, ← e j]
    rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hq0]
  · exact (h.apply_eq_zero hij).symm

/-- A unitary that is trivial at `y` has all its weight on the Pauli strings that are trivial at `y`. -/
theorem sum_trivialOn_of_isTriv [NeZero q] {y : Fin n} {M : Matrix (Reg n q) (Reg n q) ℂ} (hM : Mᴴ * M = 1)
    (h : IsTriv y M) : ∑ s ∈ trivialOn q {y}, ‖pc M s‖ ^ 2 = 1 := by
  refine le_antisymm ((Finset.sum_le_univ_sum_of_nonneg fun s => by positivity).trans_eq
    (sum_norm_pc_of_unitary hM)) ?_
  have h1 := sum_trivialOn_ge {y} hM
  have h0 : hsSq (0 : Matrix (Reg n q) (Reg n q) ℂ) = 0 := by simp [hsSq]
  rwa [Finset.sum_singleton, siteAvg_of_isTriv h, sub_self, h0, zero_div, sub_zero] at h1

/-- Haar: the evolved operator is trivial at `y` with probability at most `1/q`. -/
private theorem sum_haarKernel_trivialOn_le [NeZero q] (hq : 2 ≤ q) {s₀ : PString n q} (hs0 : s₀ ≠ 0) (y : Fin n) :
    ∑ s ∈ trivialOn q {y}, haarKernel s₀ s ≤ 1 / (q : ℝ) := by
  have hn : 1 ≤ n := Fin.pos y
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((q : ℝ) * q) ^ (n - 1) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ one_le_pow₀ (by nlinarith only [hq2])
  have hQ : (q : ℝ) ^ (2 * n) = C * (q : ℝ) ^ 2 := by
    rw [hC, ← pow_two, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hk : ∀ s : PString n q, haarKernel s₀ s = (1 - if s = 0 then (1 : ℝ) else 0) / (C * (q : ℝ) ^ 2 - 1) := by
    intro s
    unfold haarKernel
    simp only [hs0, ↓reduceIte, hQ]
    split_ifs <;> simp
  have h0 : (0 : PString n q) ∈ trivialOn q {y} := by simp [trivialOn]
  have hcard : ((trivialOn q {y}).card : ℝ) = C := by
    rw [card_trivialOn, Finset.card_singleton, hC]
    push_cast
    rfl
  have hsum : ∑ s ∈ trivialOn q {y}, haarKernel s₀ s = (C - 1) / (C * (q : ℝ) ^ 2 - 1) := by
    simp_rw [hk]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq' (trivialOn q {y})]
    simp only [h0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have h4 : 4 ≤ C * (q : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hC1) (sq_nonneg (q : ℝ)), hq2]
  have h5 : 0 ≤ C * q * ((q : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  rw [hsum, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [h5, hq2]

/-- **Brickwork with at most `n - 2` layers has strong 2-design error at least `1 - 1/q`**, for every joint law of the
gates. -/
theorem exactBrickworkLower : ExactBrickworkLower := by
  intro n q s T P ε hq hT hP hdes
  have : NeZero q := ⟨by omega⟩
  have hν : IsProbabilityMeasure (chainLaw s P) := isProbabilityMeasure_chainLaw s P
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨n - 1, by omega⟩
  have hx : x.1 = 0 := rfl
  have hy : y.1 = n - 1 := rfl
  -- a Pauli operator at the first site
  obtain ⟨l₀, hl0⟩ : ∃ l : Fin q × Fin q, l ≠ 0 := by
    refine ⟨(⟨1, hq⟩, 0), fun h => ?_⟩
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp at this
  let s₀ : PString n q := Function.update 0 x l₀
  have hsx : s₀ x = l₀ := Function.update_self _ _ _
  have hs0 : s₀ ≠ 0 := fun h => hl0 (by rw [← hsx, h]; rfl)
  have hA : ∀ z : Fin n, 0 < z.1 → IsTriv z (pauli s₀) := by
    intro z hz
    have h1 : siteOp x (weyl q l₀) = pauli s₀ := siteOp_weyl x l₀
    rw [← h1]
    exact isTriv_siteOp (fun h => by have h' := congrArg Fin.val h; omega) _
  obtain ⟨e, hacc, hhaar⟩ := hasExp_fwd_conj hq (by omega) s₀ (trivialOn q {y})
  -- the experiment accepts the circuit for every choice of the gates
  have hg1 : ∀ g : GateArray n q T, accept .fwd .conj e (chainCircuit s g) = 1 := fun g => by
    have hU := chainCircuit_mem_unitary s g
    rw [hacc _ hU]
    exact sum_trivialOn_of_isTriv
      (Unitary.mem_iff.1 (mul_mem (mul_mem hU (Rqc.pauliStr_mem_unitary s₀)) (Unitary.star_mem hU))).1
      (isTriv_chainCircuit s g hA y (by omega))
  have hg0 : ∀ g : GateArray n q T, accept .fwd .conj e.compl (chainCircuit s g) = 0 := fun g => by
    rw [accept_compl _ _ e (chainCircuit_mem_unitary s g), hg1, sub_self]
  have hlaw : ∀ (e' : Experiment n q (Reg n q)) (v : ℝ),
      (∀ g : GateArray n q T, accept .fwd .conj e' (chainCircuit s g) = v) →
      ApproxDesign.measureLaw (chainLaw s P) (fun U => accept .fwd .conj e' U) = v := by
    intro e' v hv
    have hc : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => accept .fwd .conj e' U :=
      StrongDesign.continuous_accept .fwd .conj e' (Ψ := fun U : Matrix (Reg n q) (Reg n q) ℂ => U) continuous_id
    rw [measureLaw_chainLaw s P hc]
    simp only [hv]
    simp
  -- it accepts a Haar random unitary with probability at most `1/q`
  have hH : haarLaw (fun U : Matrix (Reg n q) (Reg n q) ℂ => accept .fwd .conj e U) ≤ 1 / (q : ℝ) :=
    (show haarLaw (fun U : Matrix (Reg n q) (Reg n q) ℂ => accept .fwd .conj e U) = _ from hhaar).trans_le
      (sum_haarKernel_trivialOn_le hq hs0 y)
  have herr : wordErr (ApproxDesign.measureLaw (chainLaw s P)) (![.fwd, .conj] : Word 2) (expKComb e) ≤ ε :=
    (ApproxDesign.isStrongDesign_iff_sErrLe (chainLaw s P) 2 ε).1 hdes 2 le_rfl _ (Reg n q) Unit Bool (expKComb e)
  unfold wordErr tv at herr
  simp only [Fintype.sum_bool, kProb_expKComb_true, kProb_expKComb_false, haarLaw_accept_compl] at herr
  rw [hlaw e 1 hg1, hlaw e.compl 0 hg0] at herr
  have h1 := le_abs_self (1 - haarLaw (fun U : Matrix (Reg n q) (Reg n q) ℂ => accept .fwd .conj e U))
  have h2 := neg_le_abs (0 - (1 - haarLaw (fun U : Matrix (Reg n q) (Reg n q) ℂ => accept .fwd .conj e U)))
  linarith

end StrongKDesign
