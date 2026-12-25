import Designs.Model.PathGapStatement
import Designs.Strong.Relative.MatchingNorm
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# The norm of one-dimensional brickwork

`T` alternating layers of brickwork on an open chain of `n ≥ 2` sites with independent Haar gates on `U(q²)`, `q ≥ 2`,
approximate the global twirl `E` with error at most `(2 q / (q² + 1))^(T − 1)` in Hilbert–Schmidt operator norm. This
holds in every sector `(p, p')`, for every reference `α` and for either kind of first layer.

## Proof

Let `A` and `B` be the twirls of the layers of even and of odd edges, and `c = 2 q / (q² + 1)`. Both are orthogonal
projections, and `E` absorbs both. Let `E Y = 0`. Then `‖A B Y‖ ≤ c ‖Y‖` by `brickworkBound_two_overlap`
(`Designs/KCopies/Step2GatesToRegion/PathGapValue.lean`). For `W = B A Y` one has `‖W‖² = ⟨A W, A Y⟩ ≤ ‖A W‖ ‖A Y‖`, and
`‖A W‖ = ‖A B W‖ ≤ c ‖W‖`, so `‖B A Y‖ ≤ c ‖Y‖` as well. After at least one layer the current matrix is fixed by the
twirl of the last layer, so the next layer decreases its norm by the factor `c`.

## Main results

* `hsN_chainLayer_chainLayer_le`: `‖P_r P_r' Y‖ ≤ c ‖Y‖` for the two layers in either order, if `E Y = 0`;
* **`hsN_chainBrickwork_sub_haarCE_le`**: `‖Φ_T X − E X‖ ≤ c^(T − 1) ‖X‖` for `T` layers of brickwork;
* `isLayered_chainBrickwork`: the gate list of `T` layers of brickwork has depth `T`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The layers of the chain -/

/-- The layer `chainLayer n r` is the parity layer of the identity order of the sites. -/
theorem chainLayer_eq_parityLayer (n r : ℕ) :
    chainLayer n r = parityLayer (1 : Equiv.Perm (Fin n)).toEmbedding r := rfl

/-- The gates of a brickwork layer are pairwise disjoint. -/
theorem pairwise_chainLayer (n r : ℕ) : (chainLayer n r).Pairwise fun e f => ¬ Touches e f := by
  rw [chainLayer_eq_parityLayer]
  exact pairwise_parityLayer _ r

/-- Brickwork with `T + 1` layers is brickwork with `T` layers followed by one more layer. -/
theorem chainBrickwork_succ (n s T : ℕ) :
    chainBrickwork n s (T + 1) = chainBrickwork n s T ++ chainLayer n ((s + T) % 2) := by
  unfold chainBrickwork
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Brickwork of depth `a + b` consists of brickwork of depth `a` and brickwork of depth `b`. -/
theorem chainBrickwork_add (n s a b : ℕ) :
    chainBrickwork n s (a + b) = chainBrickwork n s a ++ chainBrickwork n (s + a) b := by
  induction b with
  | zero => simp [chainBrickwork]
  | succ b ih => rw [← Nat.add_assoc, chainBrickwork_succ, ih, List.append_assoc, chainBrickwork_succ, Nat.add_assoc s]

/-- The gate list of `T` layers of brickwork consists of `T` layers of disjoint gates. -/
theorem isLayered_chainBrickwork (n s T : ℕ) : IsLayered (chainBrickwork n s T).get T := by
  refine ⟨(List.range T).map fun t => chainLayer n ((s + t) % 2), by rw [List.length_map, List.length_range],
    fun M hM => ?_, (List.ofFn_get _).trans List.flatMap_def⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
  exact (pairwise_chainLayer n _).imp fun h =>
    ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e))),
      fun e => h (Or.inr (Or.inr (Or.inr e)))⟩

/-! ## Two lists of disjoint gates -/

section Lists

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The order of the gates in a list of disjoint gates can be reversed. -/
theorem chanList_reverse_apply {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l.reverse X = chanList p p' α l X := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.reverse_cons, chanList_append, ih hl.2, chanList_cons, chanList_cons, chanList_nil,
      gateCE_comm_chanList p p' α hl.1]

/-- **The bound for two layers in the other order.** Let `A` and `B` be the twirls of two lists of disjoint gates and
`E` the global twirl. If `‖A B Y‖ ≤ c ‖Y‖` whenever `E Y = 0`, then `‖B A Y‖ ≤ c ‖Y‖` whenever `E Y = 0`. -/
theorem hsN_two_lists_swap_le {l₀ l₁ : List (Edge n)} (h₀ : l₀.Pairwise fun e f => ¬ Touches e f)
    (h₁ : l₁.Pairwise fun e f => ¬ Touches e f) {c : ℝ} (hc : 0 < c)
    (hb : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α Y = 0 →
      hsN (chanList p p' α l₀ (chanList p p' α l₁ Y)) ≤ c ^ 2 * hsN Y)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : haarCE p p' α Y = 0) :
    hsN (chanList p p' α l₁ (chanList p p' α l₀ Y)) ≤ c ^ 2 * hsN Y := by
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hW : haarCE p p' α (chanList p p' α l₁ (chanList p p' α l₀ Y)) = 0 := by
    rw [haarCE_chanList, haarCE_chanList, hY]
  have hfix : chanList p p' α l₁ (chanList p p' α l₁ (chanList p p' α l₀ Y)) =
      chanList p p' α l₁ (chanList p p' α l₀ Y) := chanList_chanList_of_subset h₁ (fun _ he => he) _
  have h1 := hb _ hW
  rw [hfix] at h1
  have e1 : hsN (chanList p p' α l₁ (chanList p p' α l₀ Y)) =
      ((chanList p p' α l₀ Y)ᴴ * chanList p p' α l₁ (chanList p p' α l₀ Y)).trace.re :=
    (congrArg Complex.re (trace_chanList_adjoint l₁ h₁ (chanList p p' α l₀ Y) (chanList p p' α l₀ Y))).symm
  have e2 : ((chanList p p' α l₁ (chanList p p' α l₀ Y))ᴴ * chanList p p' α l₀ Y).trace =
      ((chanList p p' α l₀ (chanList p p' α l₁ (chanList p p' α l₀ Y)))ᴴ * chanList p p' α l₀ Y).trace :=
    trace_chanList_adjoint l₀ h₀ _ _
  have hsw : ∀ U V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      (Uᴴ * V).trace.re = (Vᴴ * U).trace.re := fun U V => by
    have h : Uᴴ * V = (Vᴴ * U)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h, trace_conjTranspose]
    exact Complex.conj_re _
  rw [hsw, e2] at e1
  have h2 := two_mul_re_trace_le (inv_pos.2 hc2)
    (chanList p p' α l₀ Y) (chanList p p' α l₀ (chanList p p' α l₁ (chanList p p' α l₀ Y)))
  rw [hsw, ← e1, inv_inv] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc2.le)
  rw [inv_mul_cancel_left₀ hc2.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_left (hsN_chanList_le_hsN α l₀ Y) hc2.le
  linarith only [h2, h3, h4]

end Lists

/-! ## The two layers of the chain -/

section Chain

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `‖A B Y‖ ≤ 2 q / (q² + 1) ‖Y‖` for the even layer `A` and the odd layer `B`, if `E Y = 0`. -/
theorem hsN_chainLayer_zero_one_le (hq : 2 ≤ q) (hn : 2 ≤ n)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : haarCE p p' α Y = 0) :
    hsN (chanList p p' α (chainLayer n 0) (chanList p p' α (chainLayer n 1) Y)) ≤
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 * hsN Y := by
  have hc : 2 * PathGap.overlap q = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
    unfold PathGap.overlap
    rw [mul_div_assoc]
  have h := hsN_parityLayers_sub_blockTwirl_le (p := p) (p' := p') (α := α) (1 : Equiv.Perm (Fin n)).toEmbedding
    (brickworkBound_two_overlap hq hn (p + p')) Y
  rw [blockTwirl_perm_eq_haarCE, hY, sub_zero, hc, List.map_reverse, List.map_reverse] at h
  change hsN (chanList p p' α (chainLayer n 0).reverse (chanList p p' α (chainLayer n 1).reverse Y)) ≤ _ at h
  rwa [chanList_reverse_apply (pairwise_chainLayer n 0),
    chanList_reverse_apply (pairwise_chainLayer n 1)] at h

/-- **Two consecutive layers of brickwork**: if `E Y = 0`, then `‖P_(m + 1) P_m Y‖ ≤ 2 q / (q² + 1) ‖Y‖`, where `P_m` is
the twirl of the layer of parity `m % 2`. -/
theorem hsN_chainLayer_chainLayer_le (hq : 2 ≤ q) (hn : 2 ≤ n) (m : ℕ)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : haarCE p p' α Y = 0) :
    hsN (chanList p p' α (chainLayer n ((m + 1) % 2)) (chanList p p' α (chainLayer n (m % 2)) Y)) ≤
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 * hsN Y := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [h, show (m + 1) % 2 = 1 by omega]
    exact hsN_two_lists_swap_le (pairwise_chainLayer n 0) (pairwise_chainLayer n 1) (by positivity)
      (fun _ hZ => hsN_chainLayer_zero_one_le hq hn hZ) hY
  · rw [h, show (m + 1) % 2 = 0 by omega]
    exact hsN_chainLayer_zero_one_le hq hn hY

/-- If `E Y = 0`, then `T + 1` layers of brickwork map `Y` to a matrix of norm at most
`(2 q / (q² + 1))^T ‖Y‖`. -/
theorem hsN_chainBrickwork_succ_le (hq : 2 ≤ q) (hn : 2 ≤ n) (s T : ℕ)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : haarCE p p' α Y = 0) :
    hsN (chanList p p' α (chainBrickwork n s (T + 1)) Y) ≤
      ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T) ^ 2 * hsN Y := by
  induction T with
  | zero =>
    rw [pow_zero, one_pow, one_mul]
    exact hsN_chanList_le_hsN α _ Y
  | succ T ih =>
    have hfix : chanList p p' α (chainLayer n ((s + T) % 2)) (chanList p p' α (chainBrickwork n s (T + 1)) Y) =
        chanList p p' α (chainBrickwork n s (T + 1)) Y := by
      rw [chainBrickwork_succ, chanList_append]
      exact chanList_chanList_of_subset (pairwise_chainLayer n _) (fun _ he => he) _
    have h := hsN_chainLayer_chainLayer_le (p := p) (p' := p') (α := α) hq hn (s + T)
      (Y := chanList p p' α (chainBrickwork n s (T + 1)) Y) (by rw [haarCE_chanList, hY])
    rw [hfix] at h
    rw [chainBrickwork_succ n s (T + 1), chanList_append]
    refine h.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    ring

end Chain

/-- **Contraction of one-dimensional brickwork**: `‖(Φ_T − E) X‖ ≤ (2 q / (q² + 1))^(T − 1) ‖X‖` for `T` alternating
layers on a chain of `n ≥ 2` sites, `q ≥ 2`, in every sector `(p, p')`. For `T = 0` and `T = 1` the factor is `1`. -/
theorem hsN_chainBrickwork_sub_haarCE_le {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hn : 2 ≤ n) (s T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α (chainBrickwork n s T) X - haarCE p p' α X) ≤
      ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (T - 1)) ^ 2 * hsN X := by
  have hZ : haarCE p p' α (X - haarCE p p' α X) = 0 := by
    rw [map_sub, (isCondExp_haarCE p p' α).idem, sub_self]
  have hX : hsN (X - haarCE p p' α X) ≤ hsN X := hsN_sub_map_le (isCondExp_haarCE p p' α) X
  have e : chanList p p' α (chainBrickwork n s T) X - haarCE p p' α X =
      chanList p p' α (chainBrickwork n s T) (X - haarCE p p' α X) := by rw [map_sub, chanList_haarCE]
  rw [e]
  cases T with
  | zero =>
    rw [Nat.zero_sub, pow_zero, one_pow, one_mul]
    exact (hsN_chanList_le_hsN α _ _).trans hX
  | succ T =>
    rw [Nat.add_sub_cancel]
    exact (hsN_chainBrickwork_succ_le hq hn s T hZ).trans (mul_le_mul_of_nonneg_left hX (sq_nonneg _))

end StrongKDesign

end
