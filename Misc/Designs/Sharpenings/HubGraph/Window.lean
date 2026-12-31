import Misc.Designs.Sharpenings.HubGraph.PolicyTools

/-!
# Opposite directions: the window

In every block the fraction of the sites outside the support falls to `1/q² + ε₁` within `O(N)` gates
(**`windowFill : WindowFill`**) and stays there (**`windowKeep : WindowKeep`**). Both follow
from the drift in one block (`drift_block`).

The namespace `Win` contains the tools: probabilities of the support chain (`prb`), their composition over several rounds of gates
(`prb_iter_add`), the weights of the pairs (`pw`), the change of the support in a block under one gate (`cnt_gate`), and the
estimate for a potential with a barrier (`barrier_fill`).
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-- The exponential weight of the sites of the block `b` outside `B`. -/
def expOut (lam : ℝ) (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) : ℝ :=
  Real.exp (lam * ((cell blk b \ B).card : ℝ))

/-- Every site of the block `b` outside the support, if it is hit, meets a site of the support with probability at least `a`. -/
def Supply (a : ℝ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (b : Fin m) (B : Finset (Fin N)) : Prop :=
  ∀ x, blk x = b → x ∉ B → a * siteRate w x ≤ rateTo w x B

/-- **A policy is close to `w` in total variation**, at every time: `v = (1 - ε) w` plus a part of mass at most `ε`. -/
theorem IsPolicy.sum_mul_le {ε M : ℝ} {w : Edge N → ℝ} {v : Policy N} (h : IsPolicy ε w v) (hw : ∑ e, w e = 1)
    (hε1 : ε ≤ 1) {t : ℕ} {U : Finset (Fin N)} (hU : (U.card : ℝ) ≤ ε * (t + 1)) {F : Edge N → ℝ} (hF : ∀ e, F e ≤ M)
    (hM : 0 ≤ M) : ∑ e, v t U e * F e ≤ (1 - ε) * ∑ e, w e * F e + ε * M := by
  have _ := hε1
  have h1 : ∀ e, v t U e * F e ≤ (1 - ε) * (w e * F e) + (v t U e - (1 - ε) * w e) * M := fun e => by
    have h2 := mul_le_mul_of_nonneg_left (hF e) (sub_nonneg.2 (h.lower t U e hU))
    linarith only [h2]
  have h3 : ∑ e, ((1 - ε) * (w e * F e) + (v t U e - (1 - ε) * w e) * M) =
      (1 - ε) * ∑ e, w e * F e + (∑ e, v t U e - (1 - ε) * ∑ e, w e) * M := by
    rw [sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  have h4 := mul_le_mul_of_nonneg_right (h.sum_le t U) hM
  have h5 : ∑ e, v t U e * F e ≤ (1 - ε) * ∑ e, w e * F e + (∑ e, v t U e - (1 - ε) * ∑ e, w e) * M :=
    (sum_le_sum fun e _ => h1 e).trans_eq h3
  rw [hw] at h5
  linarith only [h4, h5]

namespace Win

/-! ## Indicators and probabilities of the support chain -/

open Classical in
/-- The indicator of `P`. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_of {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact ite_eq_left h

theorem ind_of_not {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind
  exact ite_eq_right h

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · exact zero_le_one.trans (ind_of h).ge
  · exact (ind_of_not h).ge

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P
  · exact (ind_of h).le
  · exact (ind_of_not h).le.trans zero_le_one

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · exact (ind_of hP).le.trans (ind_of (h hP)).ge
  · exact (ind_of_not hP).le.trans (ind_nonneg Q)

theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem coefP_nonneg' (q : ℕ) : 0 ≤ coefP q := by
  unfold coefP
  positivity

theorem sum_ind (S : Finset (Fin N)) : ∑ x, ind (x ∈ S) = (S.card : ℝ) :=
  calc ∑ x, ind (x ∈ S) = ∑ x ∈ S, ind (x ∈ S) :=
        (sum_subset (subset_univ S) fun x _ hx => ind_of_not hx).symm
    _ = ∑ _x ∈ S, (1 : ℝ) := sum_congr rfl fun x hx => ind_of hx
    _ = S.card := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem suppEx_le_one (hq : 1 ≤ q) (S : List (Edge N)) {F : (Finset (Fin N) → Finset (Fin N)) → ℝ} (h : ∀ φ, F φ ≤ 1) :
    suppEx q S F ≤ 1 :=
  (suppEx_mono_nested hq S (G := fun _ => 1) fun φ _ _ => h φ).trans_eq (suppEx_const q S 1)

/-- The probability that the support that starts from `B` does not have the property `G` after `k` gates of the policy `v`. -/
def prb (q : ℕ) (v : Policy N) (s k : ℕ) (U B : Finset (Fin N)) (G : Finset (Fin N) → Prop) : ℝ :=
  polMean v s k U fun S => suppEx q S.reverse fun φ => ind (¬ G (φ B))

theorem prb_zero (v : Policy N) (s : ℕ) (U B : Finset (Fin N)) (G : Finset (Fin N) → Prop) :
    prb q v s 0 U B G = ind (¬ G B) :=
  suppEx_nil q fun φ : Finset (Fin N) → Finset (Fin N) => ind (¬ G (φ B))

section Prb

variable {v : Policy N}

theorem prb_le_one (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (s k : ℕ)
    (U B : Finset (Fin N)) (G : Finset (Fin N) → Prop) : prb q v s k U B G ≤ 1 :=
  polMean_le_const hv hv1 s k U zero_le_one fun S _ => suppEx_le_one hq S.reverse fun φ => ind_le_one (¬ G (φ B))

theorem prb_mono (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q) (s k : ℕ) (U B : Finset (Fin N))
    {G H : Finset (Fin N) → Prop} (h : ∀ A, G A → H A) : prb q v s k U B H ≤ prb q v s k U B G :=
  polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun _ _ _ => ind_mono fun h1 h2 => h1 (h _ h2)

/-- Comparison of a mean over the support chain with `prb`. -/
theorem le_prb (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q) (s k : ℕ) (U B : Finset (Fin N)) (G : Finset (Fin N) → Prop)
    {f : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ} (h : ∀ S φ, Monotone φ → f S φ ≤ ind (¬ G (φ B))) :
    polMean v s k U (fun S => suppEx q S.reverse (f S)) ≤ prb q v s k U B G :=
  polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ hφ _ => h S φ hφ

/-- Means over the lists commute with means over the outcomes of a fixed list. -/
theorem polMean_suppEx_comm (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (S₁ : List (Edge N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    polMean v s k U (fun S => suppEx q S₁ fun φ => F S φ) = suppEx q S₁ fun φ => polMean v s k U fun S => F S φ :=
  (polMean_sum univ v s k U fun (mk : Fin S₁.length → Mark) S => wtSeq q mk * F S (suppMap S₁.get mk)).trans
    (sum_congr rfl fun mk _ => polMean_const_mul v s k U (wtSeq q mk) fun S => F S (suppMap S₁.get mk))

/-- **Two stages.** First `a` gates, then `b` gates. The second stage is bounded by a function of the support in between. -/
theorem prb_comp_le (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q) (s a b : ℕ) (U B : Finset (Fin N))
    (G : Finset (Fin N) → Prop) (ψ : Finset (Fin N) → ℝ)
    (h : ∀ U' B' : Finset (Fin N), (B.Nonempty → B'.Nonempty) → prb q v s b U' B' G ≤ ψ B') :
    prb q v s (a + b) U B G ≤ polMean v (s + b) a U fun S => suppEx q S.reverse fun φ => ψ (φ B) := by
  unfold prb
  rw [polMean_comp]
  refine polMean_mono hv _ _ _ fun S₁ _ => ?_
  have e1 : (fun S₂ : List (Edge N) => suppEx q (S₁ ++ S₂).reverse fun φ => ind (¬ G (φ B))) =
      fun S₂ => suppEx q S₁.reverse fun φ₁ => suppEx q S₂.reverse fun φ₂ => ind (¬ G (φ₂ (φ₁ B))) :=
    funext fun S₂ => suppEx_append_reverse S₁ S₂ fun φ => ind (¬ G (φ B))
  have e2 : polMean v s b (Cover.rest U S₁) (fun S₂ => suppEx q S₁.reverse fun φ₁ => suppEx q S₂.reverse fun φ₂ =>
      ind (¬ G (φ₂ (φ₁ B)))) = suppEx q S₁.reverse fun φ₁ => prb q v s b (Cover.rest U S₁) (φ₁ B) G :=
    polMean_suppEx_comm v s b (Cover.rest U S₁) S₁.reverse fun S₂ φ₁ =>
      suppEx q S₂.reverse fun φ₂ => ind (¬ G (φ₂ (φ₁ B)))
  exact ((congrArg (polMean v s b (Cover.rest U S₁)) e1).trans e2).le.trans
    (suppEx_mono_nested hq S₁.reverse fun φ₁ _ hne => h _ _ (hne B))

theorem prb_comp (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (s a b : ℕ)
    (U B : Finset (Fin N)) (G H : Finset (Fin N) → Prop) {δ₁ δ₂ β : ℝ} (h0 : 0 ≤ δ₂) (hβ : 0 ≤ β)
    (hG : prb q v (s + b) a U B G ≤ δ₁)
    (hH : ∀ U' B' : Finset (Fin N), (B.Nonempty → B'.Nonempty) → prb q v s b U' B' H ≤ δ₂ + β * ind (¬ G B')) :
    prb q v s (a + b) U B H ≤ δ₂ + β * δ₁ := by
  refine (prb_comp_le hv hq s a b U B H (fun B' => δ₂ + β * ind (¬ G B')) hH).trans ?_
  have e1 : (fun S : List (Edge N) => suppEx q S.reverse fun φ => δ₂ + β * ind (¬ G (φ B))) =
      fun S => δ₂ + β * suppEx q S.reverse fun φ => ind (¬ G (φ B)) := funext fun S => by
    show suppEx q S.reverse (fun φ => δ₂ + β * ind (¬ G (φ B))) = _
    rw [suppEx_add q S.reverse (fun _ => δ₂) (fun φ => β * ind (¬ G (φ B))), suppEx_const, suppEx_const_mul]
  have e2 : polMean v (s + b) a U (fun S => δ₂ + β * suppEx q S.reverse fun φ => ind (¬ G (φ B))) =
      polMean v (s + b) a U (fun _ => δ₂) + β * prb q v (s + b) a U B G :=
    (polMean_add v (s + b) a U (fun _ => δ₂) fun S => β * suppEx q S.reverse fun φ => ind (¬ G (φ B))).trans
      (congrArg (polMean v (s + b) a U (fun _ => δ₂) + ·)
        (polMean_const_mul v (s + b) a U β fun S => suppEx q S.reverse fun φ => ind (¬ G (φ B))))
  have h1 : polMean v (s + b) a U (fun _ => δ₂) ≤ δ₂ := polMean_le_const hv hv1 _ _ _ h0 fun _ _ => le_rfl
  exact ((congrArg (polMean v (s + b) a U) e1).trans e2).le.trans
    (add_le_add h1 (mul_le_mul_of_nonneg_left hG hβ))

/-- Two stages: the probabilities of failure add. -/
theorem prb_comp_add (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (s a b : ℕ)
    (U B : Finset (Fin N)) (G H : Finset (Fin N) → Prop) {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₂)
    (hG : prb q v (s + b) a U B G ≤ δ₁) (hH : ∀ U' B' : Finset (Fin N), G B' → prb q v s b U' B' H ≤ δ₂) :
    prb q v s (a + b) U B H ≤ δ₂ + δ₁ := by
  have h := prb_comp hv hv1 hq s a b U B G H h0 zero_le_one hG fun U' B' _ => by
    by_cases hg : G B'
    · rw [ind_of_not (not_not.2 hg), mul_zero, add_zero]
      exact hH U' B' hg
    · rw [ind_of hg, mul_one]
      exact (prb_le_one hv hv1 hq s b U' B' H).trans (le_add_of_nonneg_left h0)
  rwa [one_mul] at h

/-- Two stages: the probabilities of success multiply. -/
theorem prb_comp_mul (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (s a b : ℕ)
    (U B : Finset (Fin N)) (G H : Finset (Fin N) → Prop) {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₂) (h1 : δ₂ ≤ 1)
    (hG : prb q v (s + b) a U B G ≤ δ₁) (hH : ∀ U' B' : Finset (Fin N), G B' → prb q v s b U' B' H ≤ δ₂) :
    prb q v s (a + b) U B H ≤ δ₂ + (1 - δ₂) * δ₁ :=
  prb_comp hv hv1 hq s a b U B G H h0 (sub_nonneg.2 h1) hG fun U' B' _ => by
    by_cases hg : G B'
    · rw [ind_of_not (not_not.2 hg), mul_zero, add_zero]
      exact hH U' B' hg
    · rw [ind_of hg, mul_one]
      have h2 := prb_le_one hv hv1 hq s b U' B' H
      linarith only [h2]

/-- **Rounds of `l` gates.** If every round leads from `G i` to `G (i + 1)` up to the probability `δ`, then `R` rounds lead from
`G 0` to `G R` up to `R δ`. -/
theorem prb_iter_add (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (l s₁ : ℕ) {δ : ℝ}
    (h0 : 0 ≤ δ) (G : ℕ → Finset (Fin N) → Prop) (R : ℕ)
    (h : ∀ i, i < R → ∀ s, s₁ ≤ s → ∀ U B, G i B → prb q v s l U B (G (i + 1)) ≤ δ) :
    ∀ s, s₁ ≤ s → ∀ U B, G 0 B → prb q v s (R * l) U B (G R) ≤ R * δ := by
  induction R with
  | zero =>
    intro s _ U B hB
    have e : prb q v s (0 * l) U B (G 0) = 0 := by
      rw [Nat.zero_mul, prb_zero, ind_of_not (not_not.2 hB)]
    exact e.le.trans (mul_nonneg (Nat.cast_nonneg _) h0)
  | succ R ih =>
    intro s hs U B hB
    have h1 := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self R))) (s + l) (hs.trans (Nat.le_add_right s l)) U B hB
    have h2 := prb_comp_add hv hv1 hq s (R * l) l U B (G R) (G (R + 1)) h0 h1
      fun U' B' hB' => h R (Nat.lt_succ_self R) s hs U' B' hB'
    have e1 : (R + 1) * l = R * l + l := by ring
    rw [e1]
    refine h2.trans (le_of_eq ?_)
    push_cast
    ring

/-- Rounds of `l` gates: the probabilities of success multiply. -/
theorem prb_iter_mul (hv : ∀ t U e, 0 ≤ v t U e) (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hq : 1 ≤ q) (l s₁ : ℕ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (G : ℕ → Finset (Fin N) → Prop) (R : ℕ)
    (h : ∀ i, i < R → ∀ s, s₁ ≤ s → ∀ U B, G i B → prb q v s l U B (G (i + 1)) ≤ δ) :
    ∀ s, s₁ ≤ s → ∀ U B, G 0 B → prb q v s (R * l) U B (G R) ≤ 1 - (1 - δ) ^ R := by
  induction R with
  | zero =>
    intro s _ U B hB
    have e : prb q v s (0 * l) U B (G 0) = 0 := by
      rw [Nat.zero_mul, prb_zero, ind_of_not (not_not.2 hB)]
    have e1 : (1 : ℝ) - (1 - δ) ^ 0 = 0 := by rw [pow_zero, sub_self]
    exact (e.trans e1.symm).le
  | succ R ih =>
    intro s hs U B hB
    have h2 := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self R))) (s + l) (hs.trans (Nat.le_add_right s l)) U B hB
    have h3 := prb_comp_mul hv hv1 hq s (R * l) l U B (G R) (G (R + 1)) h0 h1 h2
      fun U' B' hB' => h R (Nat.lt_succ_self R) s hs U' B' hB'
    have e1 : (R + 1) * l = R * l + l := by ring
    rw [e1]
    refine h3.trans (le_of_eq ?_)
    rw [pow_succ]
    ring

end Prb

/-! ## One gate -/

/-- The mean of `f` after one gate with law `μ`. -/
def stp (q : ℕ) (μ : Edge N → ℝ) (B : Finset (Fin N)) (f : Finset (Fin N) → ℝ) : ℝ :=
  ∑ e, μ e * ∑ mk, wt q mk * f (gateS e mk B)

theorem markMean_const (q : ℕ) (a : ℝ) : ∑ mk, wt q mk * a = a := by
  rw [← sum_mul, sum_wt, one_mul]

theorem markMean_mono (hq : 1 ≤ q) {F G : Mark → ℝ} (h : ∀ mk, F mk ≤ G mk) :
    ∑ mk, wt q mk * F mk ≤ ∑ mk, wt q mk * G mk :=
  sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h mk) (wt_nonneg hq mk)

section Step

variable {μ : Edge N → ℝ}

theorem stp_add (q : ℕ) (μ : Edge N → ℝ) (B : Finset (Fin N)) (f g : Finset (Fin N) → ℝ) :
    stp q μ B (fun A => f A + g A) = stp q μ B f + stp q μ B g := by
  unfold stp
  simp only [mul_add, sum_add_distrib]

theorem stp_const_mul (q : ℕ) (μ : Edge N → ℝ) (B : Finset (Fin N)) (a : ℝ) (f : Finset (Fin N) → ℝ) :
    stp q μ B (fun A => a * f A) = a * stp q μ B f := by
  unfold stp
  simp only [mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun mk _ => by ring

theorem stp_zero (q : ℕ) (μ : Edge N → ℝ) (B : Finset (Fin N)) : stp q μ B (fun _ => 0) = 0 := by
  unfold stp
  simp only [mul_zero, sum_const_zero]

theorem stp_sum {ι : Type*} (q : ℕ) (μ : Edge N → ℝ) (B : Finset (Fin N)) (I : Finset ι)
    (f : ι → Finset (Fin N) → ℝ) : stp q μ B (fun A => ∑ i ∈ I, f i A) = ∑ i ∈ I, stp q μ B (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact stp_zero q μ B
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [stp_add q μ B (f a) (fun A => ∑ i ∈ s, f i A), ih]

theorem stp_mono (hμ : ∀ e, 0 ≤ μ e) (hq : 1 ≤ q) (B : Finset (Fin N)) {f g : Finset (Fin N) → ℝ}
    (h : ∀ A, f A ≤ g A) : stp q μ B f ≤ stp q μ B g :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (markMean_mono hq fun mk => h (gateS e mk B)) (hμ e)

theorem stp_le_const (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) (B : Finset (Fin N))
    {f : Finset (Fin N) → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ e mk, f (gateS e mk B) ≤ a) : stp q μ B f ≤ a := by
  have h1 : stp q μ B f ≤ ∑ e, μ e * a := sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left ((markMean_mono hq fun mk => h e mk).trans_eq (markMean_const q a)) (hμ e)
  rw [← sum_mul] at h1
  exact h1.trans (mul_le_of_le_one_left ha hμ1)

/-- **A function that decreases on average**, for one support. The number of the gates to come is `s + i`. -/
theorem polMean_le_of_step {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q)
    (f : ℕ → Finset (Fin N) → ℝ) (s k : ℕ)
    (hstep : ∀ i, i < k → ∀ U B, stp q (v (s + i) U) B (f i) ≤ f (i + 1) B) (U B : Finset (Fin N)) :
    polMean v s k U (fun S => suppEx q S.reverse fun φ => f 0 (φ B)) ≤ f k B := by
  have hs : ∀ t, s ≤ t → t < s + k → ∀ U B B' : Finset (Fin N), True →
      ∑ e, v t U e * ∑ mk, wt q mk * f (t - s) (gateS e mk B) ≤ f (t + 1 - s) B := by
    intro t h1 h2 U' B₁ _ _
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h3 := hstep i (by omega) U' B₁
    have h4 : s + i - s = i := by omega
    have h5 : s + i + 1 - s = i + 1 := by omega
    rw [h4, h5]
    exact h3
  have h := polMean_state_le (q := q) hv hq (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun t _ A _ => f (t - s) A) s k hs U B B trivial
  have h1 : s - s = 0 := by omega
  have h2 : s + k - s = k := by omega
  simp only [h1, h2] at h
  exact h

end Step

/-! ## The weights of the pairs -/

/-- The weight of the ordered pair `(x, y)`. -/
def pwo (w : Edge N → ℝ) (x y : Fin N) : ℝ := if h : x ≠ y then w ⟨(x, y), h⟩ else 0

/-- The probability that the random edge has the ends `x` and `y`. -/
def pw (w : Edge N → ℝ) (x y : Fin N) : ℝ := pwo w x y + pwo w y x

theorem pwo_ne (w : Edge N → ℝ) {x y : Fin N} (h : x ≠ y) : pwo w x y = w ⟨(x, y), h⟩ := by
  unfold pwo
  exact dite_eq_left h

theorem pwo_self (w : Edge N → ℝ) (x : Fin N) : pwo w x x = 0 := by
  unfold pwo
  exact dite_eq_right (fun h => h rfl)

theorem pw_self (w : Edge N → ℝ) (x : Fin N) : pw w x x = 0 := by
  unfold pw
  rw [pwo_self, add_zero]

theorem pw_comm (w : Edge N → ℝ) (x y : Fin N) : pw w x y = pw w y x := add_comm _ _

theorem pw_ne (w : Edge N → ℝ) {x y : Fin N} (h : x ≠ y) :
    pw w x y = w ⟨(x, y), h⟩ + w ⟨(y, x), h.symm⟩ := by
  unfold pw
  rw [pwo_ne w h, pwo_ne w h.symm]

/-- A sum over the edges of a function of the two ends, as a sum over the ordered pairs of sites. -/
theorem sum_ends (w : Edge N → ℝ) (φ : Fin N → Fin N → ℝ) :
    ∑ e : Edge N, w e * (φ e.1.1 e.1.2 + φ e.1.2 e.1.1) = ∑ x, ∑ y, pw w x y * φ x y := by
  have h1 : ∑ e : Edge N, w e * (φ e.1.1 e.1.2 + φ e.1.2 e.1.1) =
      ∑ x, ∑ y, pwo w x y * (φ x y + φ y x) := by
    refine Eq.trans ?_ (sum_edge (fun x y => pwo w x y * (φ x y + φ y x)) fun x => ?_)
    · refine sum_congr rfl fun e _ => ?_
      have h2 : pwo w e.1.1 e.1.2 = w e := pwo_ne w e.2
      show _ = pwo w e.1.1 e.1.2 * (φ e.1.1 e.1.2 + φ e.1.2 e.1.1)
      rw [h2]
    · show pwo w x x * (φ x x + φ x x) = 0
      rw [pwo_self, zero_mul]
  have h3 : ∑ x, ∑ y, pwo w x y * φ y x = ∑ x, ∑ y, pwo w y x * φ x y := sum_comm
  rw [h1]
  unfold pw
  simp only [mul_add, add_mul, sum_add_distrib]
  rw [h3]

/-- `rateTo` as a sum over the partners. -/
theorem rateTo_eq (w : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) : rateTo w x A = ∑ y ∈ A, pw w x y := by
  have h1 : rateTo w x A = ∑ e : Edge N, w e * (ind (e.1.1 = x ∧ e.1.2 ∈ A) + ind (e.1.2 = x ∧ e.1.1 ∈ A)) := by
    unfold rateTo
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : e.1.1 = x ∧ e.1.2 ∈ A
    · have h2 : ¬ (e.1.2 = x ∧ e.1.1 ∈ A) := fun h => e.2 (h1.1.trans h.1.symm)
      have h3 : (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) := Or.inl h1
      rw [ite_eq_left h3, ind_of h1, ind_of_not h2, add_zero, mul_one]
    · by_cases h2 : e.1.2 = x ∧ e.1.1 ∈ A
      · have h3 : (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) := Or.inr h2
        rw [ite_eq_left h3, ind_of_not h1, ind_of h2, zero_add, mul_one]
      · have h3 : ¬ ((e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A)) := fun h => h.elim h1 h2
        rw [ite_eq_right h3, ind_of_not h1, ind_of_not h2, add_zero, mul_zero]
  refine (h1.trans (sum_ends w fun a b => ind (a = x ∧ b ∈ A))).trans ?_
  rw [sum_eq_single x]
  · have h2 : ∑ y ∈ A, pw w x y * ind (x = x ∧ y ∈ A) = ∑ y, pw w x y * ind (x = x ∧ y ∈ A) :=
      sum_subset (subset_univ A) fun y _ hy => by
        have h3 : ¬ (x = x ∧ y ∈ A) := fun h => hy h.2
        rw [ind_of_not h3, mul_zero]
    rw [← h2]
    exact sum_congr rfl fun y hy => by
      have h3 : x = x ∧ y ∈ A := ⟨rfl, hy⟩
      rw [ind_of h3, mul_one]
  · intro a _ ha
    exact sum_eq_zero fun y _ => by
      have h3 : ¬ (a = x ∧ y ∈ A) := fun h => ha h.1
      rw [ind_of_not h3, mul_zero]
  · exact fun h => absurd (mem_univ x) h

/-- `siteRate` as a sum over the partners. -/
theorem siteRate_eq (w : Edge N → ℝ) (x : Fin N) : siteRate w x = ∑ y, pw w x y := by
  rw [← rateTo_eq w x univ]
  unfold siteRate rateTo
  exact sum_congr rfl fun e _ => if_congr ⟨fun h => h.imp (fun h => ⟨h, mem_univ _⟩) fun h => ⟨h, mem_univ _⟩,
    fun h => h.imp And.left And.left⟩ rfl rfl

theorem rateTo_ind (w : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) :
    rateTo w x A = ∑ y, pw w x y * ind (y ∈ A) := by
  have h2 : ∑ y ∈ A, pw w x y * ind (y ∈ A) = ∑ y, pw w x y * ind (y ∈ A) :=
    sum_subset (subset_univ A) fun y _ hy => by rw [ind_of_not hy, mul_zero]
  rw [rateTo_eq, ← h2]
  exact sum_congr rfl fun y hy => by rw [ind_of hy, mul_one]

theorem mem_cell {blk : Fin N → Fin m} {b : Fin m} {x : Fin N} : x ∈ cell blk b ↔ blk x = b := by
  unfold cell
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩

/-- The sum over the blocks. -/
theorem rateTo_cells (w : Edge N → ℝ) (blk : Fin N → Fin m) (x : Fin N) (B : Finset (Fin N)) :
    ∑ b, rateTo w x (B ∩ cell blk b) = rateTo w x B := by
  have h1 : ∀ b, B ∩ cell blk b = B.filter fun y => blk y = b := fun b => by
    ext y
    rw [mem_inter, mem_filter, mem_cell]
  simp only [rateTo_eq, h1]
  exact sum_fiberwise B blk (pw w x)

theorem card_out (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) :
    ((cell blk b \ B).card : ℝ) = (cell blk b).card - ((B ∩ cell blk b).card : ℝ) := by
  have h := card_sdiff_add_card_inter (cell blk b) B
  rw [inter_comm] at h
  have h1 : ((cell blk b \ B).card : ℝ) + ((B ∩ cell blk b).card : ℝ) = (cell blk b).card := by exact_mod_cast h
  linarith only [h1]

theorem card_out_le (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) :
    ((cell blk b \ B).card : ℝ) ≤ (cell blk b).card := by
  have h : (0 : ℝ) ≤ ((B ∩ cell blk b).card : ℝ) := Nat.cast_nonneg _
  linarith only [h, card_out blk b B]

theorem card_cell_le (blk : Fin N → Fin m) (b : Fin m) : ((cell blk b).card : ℝ) ≤ N := by
  have h : (cell blk b).card ≤ Fintype.card (Fin N) := card_le_univ _
  rw [Fintype.card_fin] at h
  exact_mod_cast h

section Weights

variable {c C ε₀ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ}

theorem pwo_nonneg (hw : ∀ e, 0 ≤ w e) (x y : Fin N) : 0 ≤ pwo w x y := by
  by_cases h : x = y
  · have h1 : pwo w x y = 0 := by rw [h, pwo_self]
    exact h1.ge
  · rw [pwo_ne w h]
    exact hw _

theorem pw_nonneg (hw : ∀ e, 0 ≤ w e) (x y : Fin N) : 0 ≤ pw w x y := add_nonneg (pwo_nonneg hw x y) (pwo_nonneg hw y x)

theorem rateTo_nonneg (hw : ∀ e, 0 ≤ w e) (x : Fin N) (A : Finset (Fin N)) : 0 ≤ rateTo w x A := by
  rw [rateTo_eq]
  exact sum_nonneg fun y _ => pw_nonneg hw x y

theorem rateTo_mono (hw : ∀ e, 0 ≤ w e) (x : Fin N) {A A' : Finset (Fin N)} (h : A ⊆ A') :
    rateTo w x A ≤ rateTo w x A' := by
  rw [rateTo_eq, rateTo_eq]
  exact sum_le_sum_of_subset_of_nonneg h fun y _ _ => pw_nonneg hw x y

theorem rateTo_le_siteRate (hw : ∀ e, 0 ≤ w e) (x : Fin N) (A : Finset (Fin N)) : rateTo w x A ≤ siteRate w x := by
  rw [rateTo_eq, siteRate_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ => pw_nonneg hw x y

theorem siteRate_nonneg (hw : ∀ e, 0 ≤ w e) (x : Fin N) : 0 ≤ siteRate w x :=
  (rateTo_nonneg hw x ∅).trans (rateTo_le_siteRate hw x ∅)

/-- The weight of a pair depends only on the blocks of the two sites. -/
theorem pw_blocks (hg : GoodWeight c C ε₀ L blk w) {x y x' y' : Fin N} (hx : blk x = blk x') (hy : blk y = blk y')
    (h : x ≠ y) (h' : x' ≠ y') : pw w x y = pw w x' y' := by
  rw [pw_ne w h, pw_ne w h', hg.blocks ⟨(x, y), h⟩ ⟨(x', y'), h'⟩ hx hy,
    hg.blocks ⟨(y, x), h.symm⟩ ⟨(y', x'), h'.symm⟩ hy hx]

/-- All sites of a block are hit with the same probability. -/
theorem siteRate_block (hg : GoodWeight c C ε₀ L blk w) {x x' : Fin N} (hx : blk x = blk x') :
    siteRate w x = siteRate w x' := by
  by_cases h : x = x'
  · rw [h]
  rw [siteRate_eq, siteRate_eq, ← Equiv.sum_comp (Equiv.swap x x') fun y => pw w x y]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : y = x
  · rw [h1, Equiv.swap_apply_left, pw_comm]
  · by_cases h2 : y = x'
    · rw [h2, Equiv.swap_apply_right, pw_self, pw_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact pw_blocks hg hx rfl (Ne.symm h1) (Ne.symm h2)

theorem upper_nonneg (hg : GoodWeight c C ε₀ L blk w) (hN : 1 ≤ N) : 0 ≤ C := by
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rcases isEmpty_or_nonempty (Edge N) with h | ⟨⟨e⟩⟩
  · have h1 := hg.sum_one
    rw [univ_eq_empty, sum_empty] at h1
    exact absurd h1 zero_ne_one
  · have h1 : 0 ≤ C / (N : ℝ) ^ 2 := (hg.nonneg e).trans (hg.le e)
    have h2 := mul_nonneg h1 hN2.le
    rwa [div_mul_cancel₀ _ hN2.ne'] at h2

theorem pw_le (hg : GoodWeight c C ε₀ L blk w) (hN : 1 ≤ N) (x y : Fin N) : pw w x y ≤ 2 * C / (N : ℝ) ^ 2 := by
  have hC := upper_nonneg hg hN
  have h0 : 0 ≤ C / (N : ℝ) ^ 2 := by positivity
  have e1 : 2 * C / (N : ℝ) ^ 2 = C / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 2 := by ring
  rw [e1]
  by_cases h : x = y
  · rw [h, pw_self]
    exact add_nonneg h0 h0
  · rw [pw_ne w h]
    exact add_le_add (hg.le _) (hg.le _)

/-- The probability to meet a set of `|A|` sites is at most `2 C |A|/N²`. -/
theorem rateTo_le (hg : GoodWeight c C ε₀ L blk w) (hN : 1 ≤ N) (x : Fin N) (A : Finset (Fin N)) :
    rateTo w x A ≤ A.card * (2 * C / (N : ℝ) ^ 2) := by
  rw [rateTo_eq]
  refine (sum_le_sum fun y _ => pw_le hg hN x y).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

theorem siteRate_le (hg : GoodWeight c C ε₀ L blk w) (hN : 1 ≤ N) (x : Fin N) : siteRate w x ≤ 2 * C / N := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  rw [siteRate_eq]
  refine (sum_le_sum fun y _ => pw_le hg hN x y).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The weights from the site `x` to the block `b'` are equal. -/
theorem exists_cell_weight (hg : GoodWeight c C ε₀ L blk w) (x : Fin N) (b' : Fin m) : ∃ W : ℝ, 0 ≤ W ∧
    (∀ y ∈ cell blk b', pw w x y ≤ W) ∧ ∀ y ∈ cell blk b', y ≠ x → pw w x y = W := by
  by_cases h : ∃ y₀ ∈ cell blk b', y₀ ≠ x
  · obtain ⟨y₀, hy₀, hne⟩ := h
    have h1 : ∀ y ∈ cell blk b', y ≠ x → pw w x y = pw w x y₀ := fun y hy hyx =>
      pw_blocks hg rfl ((mem_cell.1 hy).trans (mem_cell.1 hy₀).symm) hyx.symm hne.symm
    refine ⟨pw w x y₀, pw_nonneg hg.nonneg x y₀, fun y hy => ?_, h1⟩
    by_cases hyx : y = x
    · rw [hyx, pw_self]
      exact pw_nonneg hg.nonneg x y₀
    · exact (h1 y hy hyx).le
  · refine ⟨0, le_rfl, fun y hy => ?_, fun y hy hyx => absurd ⟨y, hy, hyx⟩ h⟩
    have h1 : y = x := by_contra fun hh => h ⟨y, hy, hh⟩
    exact ((congrArg (pw w x) h1).trans (pw_self w x)).le

/-- If the fraction `α` of the block `b'` is in `B`, a site outside `B` that is hit from `b'` is hit from `B` with the
probability `α` at least. -/
theorem rateTo_cell_ge (hg : GoodWeight c C ε₀ L blk w) {x : Fin N} {B : Finset (Fin N)} (hx : x ∉ B) {b' : Fin m}
    {α : ℝ} (hα : 0 ≤ α) (h : α * (cell blk b').card ≤ (B ∩ cell blk b').card) :
    α * rateTo w x (cell blk b') ≤ rateTo w x (B ∩ cell blk b') := by
  obtain ⟨W, hW, hle, heq⟩ := exists_cell_weight hg x b'
  have h1 : rateTo w x (cell blk b') ≤ (cell blk b').card * W := by
    rw [rateTo_eq]
    refine (sum_le_sum hle).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have h2 : rateTo w x (B ∩ cell blk b') = (B ∩ cell blk b').card * W := by
    have h3 : ∑ y ∈ B ∩ cell blk b', pw w x y = ∑ _y ∈ B ∩ cell blk b', W := sum_congr rfl fun y hy =>
      heq y (mem_inter.1 hy).2 fun hyx => hx (hyx ▸ (mem_inter.1 hy).1)
    rw [rateTo_eq, h3, sum_const, nsmul_eq_mul]
  calc α * rateTo w x (cell blk b') ≤ α * ((cell blk b').card * W) := mul_le_mul_of_nonneg_left h1 hα
    _ = α * (cell blk b').card * W := by ring
    _ ≤ (B ∩ cell blk b').card * W := mul_le_mul_of_nonneg_right h hW
    _ = rateTo w x (B ∩ cell blk b') := h2.symm

/-- If the fraction `α` of every block is in the support, every block has the supply `α`. -/
theorem supply_of_all (hg : GoodWeight c C ε₀ L blk w) {B : Finset (Fin N)} {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ b', α * (cell blk b').card ≤ (B ∩ cell blk b').card) (b : Fin m) : Supply α blk w b B := by
  intro x _ hx
  have h1 : siteRate w x = ∑ b', rateTo w x (cell blk b') := by
    have h2 := rateTo_cells w blk x univ
    simp only [univ_inter] at h2
    rw [h2, siteRate_eq, rateTo_eq]
  rw [h1, mul_sum, ← rateTo_cells w blk x B]
  exact sum_le_sum fun b' _ => rateTo_cell_ge hg hx hα (h b')

/-- The supply from one block `b'`. -/
theorem supply_of_one (hg : GoodWeight c C ε₀ L blk w) {B : Finset (Fin N)} {α σ : ℝ} (hα : 0 ≤ α) (b b' : Fin m)
    (h : α * (cell blk b').card ≤ (B ∩ cell blk b').card)
    (hσ : ∀ x, blk x = b → σ * siteRate w x ≤ rateTo w x (cell blk b')) : Supply (α * σ) blk w b B := by
  intro x hxb hx
  calc α * σ * siteRate w x = α * (σ * siteRate w x) := by ring
    _ ≤ α * rateTo w x (cell blk b') := mul_le_mul_of_nonneg_left (hσ x hxb) hα
    _ ≤ rateTo w x (B ∩ cell blk b') := rateTo_cell_ge hg hx hα h
    _ ≤ rateTo w x B := rateTo_mono hg.nonneg x inter_subset_left

/-- There is an edge from the block `b'` to the block `b`. -/
def Adj (blk : Fin N → Fin m) (w : Edge N → ℝ) (b' b : Fin m) : Prop :=
  ∃ e : Edge N, w e ≠ 0 ∧ blk e.1.1 = b' ∧ blk e.1.2 = b

/-- A site of `b` meets the neighbour block `b'` with probability at least `c²/N`. -/
theorem rateTo_adj (hg : GoodWeight c C ε₀ L blk w) (hc : 0 < c) (hN : 1 ≤ N) {b' b : Fin m} (hne : b' ≠ b)
    (h : Adj blk w b' b) {x : Fin N} (hx : blk x = b) : c ^ 2 / N ≤ rateTo w x (cell blk b') := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨e, he, h1, h2⟩ := h
  have h3 : ∀ y ∈ cell blk b', c / (N : ℝ) ^ 2 ≤ pw w x y := by
    intro y hy
    have hy' := mem_cell.1 hy
    have hxy : x ≠ y := fun hh => hne (hy'.symm.trans ((congrArg blk hh).symm.trans hx))
    rw [pw_ne w hxy]
    have h4 : w ⟨(y, x), hxy.symm⟩ = w e := hg.blocks _ _ (hy'.trans h1.symm) (hx.trans h2.symm)
    have h5 := (hg.ge e).resolve_left he
    have h6 := hg.nonneg ⟨(x, y), hxy⟩
    rw [h4]
    linarith only [h5, h6]
  rw [rateTo_eq]
  have h7 : ∑ _y ∈ cell blk b', c / (N : ℝ) ^ 2 ≤ ∑ y ∈ cell blk b', pw w x y := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h7
  refine le_trans ?_ h7
  have hN' : (N : ℝ) ≠ 0 := hN0.ne'
  have h8 : c * N * (c / (N : ℝ) ^ 2) ≤ (cell blk b').card * (c / (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (hg.card_ge b') (by positivity)
  refine (le_of_eq ?_).trans h8
  field_simp

/-- The blocks have a numbering by which every block except `a` has a neighbour with a smaller number. -/
theorem exists_depth (R : Fin m → Fin m → Prop) (a : Fin m)
    (hR : ∀ A : Finset (Fin m), a ∈ A → A ≠ univ → ∃ b' ∈ A, ∃ b, b ∉ A ∧ R b' b) :
    ∃ d : Fin m → ℕ, d a = 0 ∧ (∀ b, d b ≤ m) ∧ ∀ b, b = a ∨ ∃ b', R b' b ∧ d b' < d b := by
  have key : ∀ j : ℕ, ∃ (A : Finset (Fin m)) (d : Fin m → ℕ), a ∈ A ∧ (j + 1 ≤ A.card ∨ A = univ) ∧ d a = 0 ∧
      (∀ b ∈ A, d b ≤ j) ∧ ∀ b ∈ A, b = a ∨ ∃ b' ∈ A, R b' b ∧ d b' < d b := by
    intro j
    induction j with
    | zero =>
      exact ⟨{a}, fun _ => 0, mem_singleton_self a, Or.inl (card_singleton a).ge, rfl, fun _ _ => le_rfl,
        fun b hb => Or.inl (mem_singleton.1 hb)⟩
    | succ j ih =>
      obtain ⟨A, d, ha, hc, hd0, hdj, hdR⟩ := ih
      by_cases hA : A = univ
      · exact ⟨A, d, ha, Or.inr hA, hd0, fun b hb => (hdj b hb).trans (Nat.le_succ j), hdR⟩
      · obtain ⟨b', hb', b, hb, hRb⟩ := hR A ha hA
        have hne : ∀ x ∈ A, x ≠ b := fun x hx h => hb (h ▸ hx)
        have hup : ∀ x ∈ A, Function.update d b (j + 1) x = d x := fun x hx => Function.update_of_ne (hne x hx) _ _
        have hub : Function.update d b (j + 1) b = j + 1 := Function.update_self _ _ _
        have hc' : j + 1 ≤ A.card := hc.resolve_right hA
        refine ⟨insert b A, Function.update d b (j + 1), mem_insert_of_mem ha, Or.inl ?_, (hup a ha).trans hd0,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [card_insert_of_notMem hb]
          omega
        · rcases mem_insert.1 hx with h | h
          · have h1 : Function.update d b (j + 1) x = j + 1 := by
              rw [h]
              exact hub
            exact h1.le
          · exact (hup x h).le.trans ((hdj x h).trans (Nat.le_succ j))
        · rcases mem_insert.1 hx with h | h
          · refine Or.inr ⟨b', mem_insert_of_mem hb', ?_, ?_⟩
            · rw [h]
              exact hRb
            · rw [h, hub, hup b' hb']
              exact Nat.lt_succ_of_le (hdj b' hb')
          · rcases hdR x h with h1 | ⟨y, hy, h2, h3⟩
            · exact Or.inl h1
            · refine Or.inr ⟨y, mem_insert_of_mem hy, h2, ?_⟩
              rw [hup y hy, hup x h]
              exact h3
  obtain ⟨A, d, _, hc, hd0, hdj, hdR⟩ := key m
  have hA : A = univ := by
    rcases hc with h | h
    · have h1 : A.card ≤ Fintype.card (Fin m) := card_le_univ A
      rw [Fintype.card_fin] at h1
      omega
    · exact h
  have hbA : ∀ b, b ∈ A := fun b => by
    rw [hA]
    exact mem_univ b
  refine ⟨d, hd0, fun b => hdj b (hbA b), fun b => ?_⟩
  rcases hdR b (hbA b) with h | ⟨b', _, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨b', h1, h2⟩

theorem exists_depth_blocks (hg : GoodWeight c C ε₀ L blk w) (a : Fin m) :
    ∃ d : Fin m → ℕ, d a = 0 ∧ (∀ b, d b ≤ m) ∧ ∀ b, b = a ∨ ∃ b', Adj blk w b' b ∧ d b' < d b := by
  refine exists_depth (Adj blk w) a fun A ha hA => ?_
  obtain ⟨e, h1, h2, h3⟩ := hg.conn A ⟨a, ha⟩ hA
  exact ⟨blk e.1.1, h1, blk e.1.2, h2, e, h3, rfl, rfl⟩

end Weights

/-! ## The number of the sites of the support in a set, after one gate -/

theorem forall_mark {P : Mark → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ mk, P mk := by
  intro mk
  fin_cases mk
  · exact h0
  · exact h1
  · exact h2

theorem mem_gate_fst (e : Edge N) (mk : Mark) (B : Finset (Fin N)) :
    e.1.1 ∈ gateS e mk B ↔ (suppOut mk (bits e B)).1 = true := by
  unfold gateS
  exact mem_setPair_fst e _ _ B

theorem mem_gate_snd (e : Edge N) (mk : Mark) (B : Finset (Fin N)) :
    e.1.2 ∈ gateS e mk B ↔ (suppOut mk (bits e B)).2 = true := by
  unfold gateS
  exact mem_setPair_snd e _ _ B

theorem bits_or (e : Edge N) (B : Finset (Fin N)) :
    (decide (e.1.1 ∈ B) || decide (e.1.2 ∈ B)) = true ↔ e.1.1 ∈ B ∨ e.1.2 ∈ B := by
  rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

theorem gate0_fst (e : Edge N) (B : Finset (Fin N)) : e.1.1 ∈ gateS e 0 B ↔ e.1.1 ∈ B ∨ e.1.2 ∈ B :=
  (mem_gate_fst e 0 B).trans (bits_or e B)

theorem gate0_snd (e : Edge N) (B : Finset (Fin N)) : e.1.2 ∈ gateS e 0 B ↔ e.1.1 ∈ B ∨ e.1.2 ∈ B :=
  (mem_gate_snd e 0 B).trans (bits_or e B)

theorem gate1_fst (e : Edge N) (B : Finset (Fin N)) : e.1.1 ∈ gateS e 1 B ↔ e.1.1 ∈ B ∨ e.1.2 ∈ B :=
  (mem_gate_fst e 1 B).trans (bits_or e B)

theorem gate1_snd (e : Edge N) (B : Finset (Fin N)) : e.1.2 ∉ gateS e 1 B := fun h =>
  Bool.false_ne_true ((mem_gate_snd e 1 B).1 h)

theorem gate2_fst (e : Edge N) (B : Finset (Fin N)) : e.1.1 ∉ gateS e 2 B := fun h =>
  Bool.false_ne_true ((mem_gate_fst e 2 B).1 h)

theorem gate2_snd (e : Edge N) (B : Finset (Fin N)) : e.1.2 ∈ gateS e 2 B ↔ e.1.1 ∈ B ∨ e.1.2 ∈ B :=
  (mem_gate_snd e 2 B).trans (bits_or e B)

theorem mem_gate_of_ne (e : Edge N) (mk : Mark) (B : Finset (Fin N)) {x : Fin N} (h : ¬ Ends x e) :
    x ∈ gateS e mk B ↔ x ∈ B := by
  unfold gateS
  exact mem_setPair_of_ne e _ _ B (fun h1 => h (Or.inl h1.symm)) fun h1 => h (Or.inr h1.symm)

/-- The number of sites of `T` in `A`, split along the gate `e`. -/
theorem card_inter_split (e : Edge N) (T A : Finset (Fin N)) : ((T ∩ A).card : ℝ) =
    ((Graphical.rest e T ∩ A).card : ℝ) + ind (e.1.1 ∈ T ∩ A) + ind (e.1.2 ∈ T ∩ A) := by
  have h := card_rest e (T ∩ A)
  have hr : Graphical.rest e (T ∩ A) = Graphical.rest e T ∩ A := by
    ext x
    simp only [Graphical.rest, mem_filter, mem_inter]
    tauto
  rw [hr] at h
  have h1 : ∀ z : Fin N, (((if z ∈ T ∩ A then 1 else 0 : ℕ)) : ℝ) = ind (z ∈ T ∩ A) := fun z => by
    by_cases hz : z ∈ T ∩ A
    · rw [ite_eq_left hz, ind_of hz, Nat.cast_one]
    · rw [ite_eq_right hz, ind_of_not hz, Nat.cast_zero]
  have h2 := congrArg (fun k : ℕ => (k : ℝ)) h
  simp only [Nat.cast_add] at h2
  rw [h2, h1, h1]

theorem rest_gate (e : Edge N) (mk : Mark) (B : Finset (Fin N)) :
    Graphical.rest e (gateS e mk B) = Graphical.rest e B := by
  unfold gateS
  exact rest_setPair e _ _ B

theorem site_on {T A B : Finset (Fin N)} {z z' : Fin N} (h : z ∈ T ↔ z ∈ B ∨ z' ∈ B) :
    ind (z ∈ T ∩ A) = ind (z ∈ B ∩ A) + ind (z ∈ A \ B) * ind (z' ∈ B) := by
  by_cases hA : z ∈ A
  · by_cases hB : z ∈ B
    · have i1 : ind (z ∈ T ∩ A) = 1 := ind_of (mem_inter.2 ⟨h.2 (Or.inl hB), hA⟩)
      have i2 : ind (z ∈ B ∩ A) = 1 := ind_of (mem_inter.2 ⟨hB, hA⟩)
      have i3 : ind (z ∈ A \ B) = 0 := ind_of_not fun h1 => (mem_sdiff.1 h1).2 hB
      rw [i1, i2, i3, zero_mul, add_zero]
    · have i2 : ind (z ∈ B ∩ A) = 0 := ind_of_not fun h1 => hB (mem_inter.1 h1).1
      by_cases hB' : z' ∈ B
      · have i1 : ind (z ∈ T ∩ A) = 1 := ind_of (mem_inter.2 ⟨h.2 (Or.inr hB'), hA⟩)
        have i3 : ind (z ∈ A \ B) = 1 := ind_of (mem_sdiff.2 ⟨hA, hB⟩)
        rw [i1, i2, i3, ind_of hB', mul_one, zero_add]
      · have i1 : ind (z ∈ T ∩ A) = 0 := ind_of_not fun h1 => (h.1 (mem_inter.1 h1).1).elim hB hB'
        rw [i1, i2, ind_of_not hB', mul_zero, zero_add]
  · have i1 : ind (z ∈ T ∩ A) = 0 := ind_of_not fun h1 => hA (mem_inter.1 h1).2
    have i2 : ind (z ∈ B ∩ A) = 0 := ind_of_not fun h1 => hA (mem_inter.1 h1).2
    have i3 : ind (z ∈ A \ B) = 0 := ind_of_not fun h1 => hA (mem_sdiff.1 h1).1
    rw [i1, i2, i3, zero_mul, add_zero]

/-- The site `x` of `A` joins the support if its partner `y` is in it and its output is not zero. -/
def up (A B : Finset (Fin N)) (x y : Fin N) : ℝ := ind (x ∈ A \ B) * ind (y ∈ B)

theorem up_nonneg (A B : Finset (Fin N)) (x y : Fin N) : 0 ≤ up A B x y := mul_nonneg (ind_nonneg _) (ind_nonneg _)

theorem up_le_one (A B : Finset (Fin N)) (x y : Fin N) : up A B x y ≤ 1 :=
  mul_le_one_aux (ind_le_one _) (ind_nonneg _) (ind_le_one _)

/-- **The number of the sites of the support in `A` after one gate**, for the three outcomes. -/
theorem cnt_gate (e : Edge N) (A B : Finset (Fin N)) :
    ((gateS e 0 B ∩ A).card : ℝ) = (B ∩ A).card + (up A B e.1.1 e.1.2 + up A B e.1.2 e.1.1) ∧
    ((gateS e 1 B ∩ A).card : ℝ) = (B ∩ A).card + (up A B e.1.1 e.1.2 - ind (e.1.2 ∈ B ∩ A)) ∧
    ((gateS e 2 B ∩ A).card : ℝ) = (B ∩ A).card + (up A B e.1.2 e.1.1 - ind (e.1.1 ∈ B ∩ A)) := by
  have h := card_inter_split e B A
  have h0 := card_inter_split e (gateS e 0 B) A
  have h1 := card_inter_split e (gateS e 1 B) A
  have h2 := card_inter_split e (gateS e 2 B) A
  rw [rest_gate] at h0 h1 h2
  rw [site_on (gate0_fst e B), site_on ((gate0_snd e B).trans or_comm)] at h0
  have i1 : ind (e.1.2 ∈ gateS e 1 B ∩ A) = 0 := ind_of_not fun h => gate1_snd e B (mem_inter.1 h).1
  have i2 : ind (e.1.1 ∈ gateS e 2 B ∩ A) = 0 := ind_of_not fun h => gate2_fst e B (mem_inter.1 h).1
  rw [site_on (gate1_fst e B), i1] at h1
  rw [i2, site_on ((gate2_snd e B).trans or_comm)] at h2
  unfold up
  exact ⟨by linarith only [h, h0], by linarith only [h, h1], by linarith only [h, h2]⟩

/-- One gate changes the number of the sites of the support in `A` by at most two. -/
theorem cnt_gate_ge (e : Edge N) (mk : Mark) (A B : Finset (Fin N)) :
    ((B ∩ A).card : ℝ) - 2 ≤ (gateS e mk B ∩ A).card := by
  obtain ⟨h0, h1, h2⟩ := cnt_gate e A B
  have a1 := up_nonneg A B e.1.1 e.1.2
  have a2 := up_nonneg A B e.1.2 e.1.1
  have a3 := ind_le_one (e.1.1 ∈ B ∩ A)
  have a4 := ind_le_one (e.1.2 ∈ B ∩ A)
  refine forall_mark (P := fun mk => ((B ∩ A).card : ℝ) - 2 ≤ (gateS e mk B ∩ A).card) ?_ ?_ ?_ mk
  · show ((B ∩ A).card : ℝ) - 2 ≤ (gateS e 0 B ∩ A).card
    linarith only [h0, a1, a2]
  · show ((B ∩ A).card : ℝ) - 2 ≤ (gateS e 1 B ∩ A).card
    linarith only [h1, a1, a4]
  · show ((B ∩ A).card : ℝ) - 2 ≤ (gateS e 2 B ∩ A).card
    linarith only [h2, a2, a3]

/-! ## The drift in one block -/

theorem exp_le_quad {u : ℝ} (h : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
  linarith only [h1]

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]

/-- The part of the site `x` in the mean change of the number of sites outside the support, if its partner is `y`. -/
def psi (q : ℕ) (A B : Finset (Fin N)) (x y : Fin N) : ℝ := coefB q * ind (x ∈ B ∩ A) - coefP q * up A B x y

theorem coefP_eq_mul (q : ℕ) : coefP q = (q : ℝ) ^ 2 * coefB q := by
  unfold coefP coefB
  ring

theorem coefB_le_one (q : ℕ) : coefB q ≤ 1 := by
  have h1 := one_sub_coefP q
  have h2 := coefP_nonneg' q
  linarith only [h1, h2]

theorem coefB_pos' (q : ℕ) : 0 < coefB q := by
  unfold coefB
  positivity

theorem psi_le_one (q : ℕ) (A B : Finset (Fin N)) (x y : Fin N) : psi q A B x y ≤ 1 := by
  have h1 : coefB q * ind (x ∈ B ∩ A) ≤ 1 := mul_le_one_aux (coefB_le_one q) (ind_nonneg _) (ind_le_one _)
  have h2 : 0 ≤ coefP q * up A B x y := mul_nonneg (coefP_nonneg' q) (up_nonneg A B x y)
  unfold psi
  linarith only [h1, h2]

/-- The exponential weight of a block after one gate on the edge `e`. -/
theorem exp_edge (hq : 1 ≤ q) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) (blk : Fin N → Fin m) (b : Fin m)
    (B : Finset (Fin N)) (e : Edge N) : ∑ mk, wt q mk * expOut lam blk b (gateS e mk B) ≤ expOut lam blk b B *
      (1 + lam * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) + 4 * lam ^ 2) := by
  obtain ⟨c0, c1, c2⟩ := cnt_gate e (cell blk b) B
  have hE : 0 < expOut lam blk b B := Real.exp_pos _
  have key : ∀ (mk : Mark) (D : ℝ), ((gateS e mk B ∩ cell blk b).card : ℝ) = (B ∩ cell blk b).card + D → |D| ≤ 2 →
      expOut lam blk b (gateS e mk B) ≤ expOut lam blk b B * (1 - lam * D + 4 * lam ^ 2) := by
    intro mk D h h2
    have e1 : expOut lam blk b (gateS e mk B) = expOut lam blk b B * Real.exp (-(lam * D)) := by
      unfold expOut
      rw [← Real.exp_add, card_out blk b (gateS e mk B), card_out blk b B, h]
      congr 1
      ring
    have h3 : |-(lam * D)| ≤ 1 := by
      rw [abs_neg, abs_mul, abs_of_nonneg h0]
      calc lam * |D| ≤ 1 / 2 * 2 := mul_le_mul h1 h2 (abs_nonneg D) (by norm_num)
        _ = 1 := by norm_num
    have h4 := exp_le_quad h3
    have h6 : D ^ 2 ≤ 2 ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h5 : (-(lam * D)) ^ 2 ≤ 4 * lam ^ 2 :=
      calc (-(lam * D)) ^ 2 = lam ^ 2 * D ^ 2 := by ring
        _ ≤ lam ^ 2 * 2 ^ 2 := mul_le_mul_of_nonneg_left h6 (sq_nonneg lam)
        _ = 4 * lam ^ 2 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith only [h4, h5]) hE.le
  have a1 := up_nonneg (cell blk b) B e.1.1 e.1.2
  have a1' := up_le_one (cell blk b) B e.1.1 e.1.2
  have a2 := up_nonneg (cell blk b) B e.1.2 e.1.1
  have a2' := up_le_one (cell blk b) B e.1.2 e.1.1
  have a3 := ind_nonneg (e.1.1 ∈ B ∩ cell blk b)
  have a3' := ind_le_one (e.1.1 ∈ B ∩ cell blk b)
  have a4 := ind_nonneg (e.1.2 ∈ B ∩ cell blk b)
  have a4' := ind_le_one (e.1.2 ∈ B ∩ cell blk b)
  have k0 := mul_le_mul_of_nonneg_left (key 0 _ c0 (abs_le.2 ⟨by linarith only [a1, a2], by linarith only [a1', a2']⟩))
    (coefA_nonneg hq)
  have k1 := mul_le_mul_of_nonneg_left (key 1 _ c1 (abs_le.2 ⟨by linarith only [a1, a4'], by linarith only [a1', a4]⟩))
    (coefB_nonneg q)
  have k2 := mul_le_mul_of_nonneg_left (key 2 _ c2 (abs_le.2 ⟨by linarith only [a2, a3'], by linarith only [a2', a3]⟩))
    (coefB_nonneg q)
  have hA : coefA q = 1 - 2 * coefB q := by linarith only [coefA_add_two_coefB q]
  have hP : coefP q = 1 - coefB q := by linarith only [one_sub_coefP q]
  rw [Fin.sum_univ_three]
  show coefA q * expOut lam blk b (gateS e 0 B) + coefB q * expOut lam blk b (gateS e 1 B) +
    coefB q * expOut lam blk b (gateS e 2 B) ≤ _
  refine (add_le_add (add_le_add k0 k1) k2).trans (le_of_eq ?_)
  unfold psi
  rw [hA, hP]
  ring

/-- The mean change of the number of sites of the block `b` outside the support, with the law `w`. -/
theorem sum_psi_le {c C ε₀ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hg : GoodWeight c C ε₀ L blk w) {a : ℝ}
    {b : Fin m} {B : Finset (Fin N)} (hs : Supply a blk w b B) {x₀ : Fin N} (hx₀ : blk x₀ = b) :
    ∑ e : Edge N, w e * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) ≤
      siteRate w x₀ * (coefB q * (B ∩ cell blk b).card - coefP q * a * (cell blk b \ B).card) := by
  rw [sum_ends w (psi q (cell blk b) B)]
  have h1 : ∀ x, ∑ y, pw w x y * psi q (cell blk b) B x y =
      coefB q * ind (x ∈ B ∩ cell blk b) * siteRate w x - coefP q * ind (x ∈ cell blk b \ B) * rateTo w x B := by
    intro x
    rw [siteRate_eq, rateTo_ind, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold psi up
    ring
  have h2 : ∀ x, ∑ y, pw w x y * psi q (cell blk b) B x y ≤
      siteRate w x₀ * (coefB q * ind (x ∈ B ∩ cell blk b) - coefP q * a * ind (x ∈ cell blk b \ B)) := by
    intro x
    rw [h1 x]
    by_cases hx : x ∈ cell blk b
    · have hr : siteRate w x = siteRate w x₀ := siteRate_block hg ((mem_cell.1 hx).trans hx₀.symm)
      by_cases hB : x ∈ B
      · have i1 : ind (x ∈ B ∩ cell blk b) = 1 := ind_of (mem_inter.2 ⟨hB, hx⟩)
        have i2 : ind (x ∈ cell blk b \ B) = 0 := ind_of_not fun h => (mem_sdiff.1 h).2 hB
        rw [i1, i2, hr]
        exact le_of_eq (by ring)
      · have i1 : ind (x ∈ B ∩ cell blk b) = 0 := ind_of_not fun h => hB (mem_inter.1 h).1
        have i2 : ind (x ∈ cell blk b \ B) = 1 := ind_of (mem_sdiff.2 ⟨hx, hB⟩)
        rw [i1, i2]
        have h3 := hs x (mem_cell.1 hx) hB
        rw [hr] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 (coefP_nonneg' q)
        linarith only [h4]
    · have i1 : ind (x ∈ B ∩ cell blk b) = 0 := ind_of_not fun h => hx (mem_inter.1 h).2
      have i2 : ind (x ∈ cell blk b \ B) = 0 := ind_of_not fun h => hx (mem_sdiff.1 h).1
      rw [i1, i2]
      exact le_of_eq (by ring)
  refine (sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ind, sum_ind]

/-- `drift_block` with constants that do not depend on `a`. -/
theorem drift_core (hq : 1 ≤ q) {c C ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ lam κ ε' : ℝ, 0 < lam ∧ lam ≤ 1 / 2 ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∀ (N m : ℕ)
      (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), 1 ≤ N → GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v →
      ∀ (t : ℕ) (U B : Finset (Fin N)) (b : Fin m) (a : ℝ), 0 < a → Supply a blk w b B →
        (1 / (1 + (q : ℝ) ^ 2 * a) + ξ) * (cell blk b).card ≤ (cell blk b \ B).card →
        stp q (v t U) B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B := by
  have hr := coefB_pos' q
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min 1 (3 / 2 * (c * ξ * coefB q)) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := hd.le.trans (min_le_left _ _)
  have hd2 : d ≤ 3 / 2 * (c * ξ * coefB q) := hd.le.trans (min_le_right _ _)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = d / 16 := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have hl1 : lam ≤ 1 / 2 := by rw [hlam]; linarith only [hd1]
  have hld : 0 < lam * d := mul_pos hl0 hd0
  have hld1 : lam * d ≤ 1 / 2 := by
    have h := mul_le_mul hl1 hd1 hd0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h]
  refine ⟨lam, lam * d / 2, lam * d / 12, hl0, hl1, by positivity, by linarith only [hld1], by positivity, ?_⟩
  intro ε hε hεle N m blk w v hN hg hv t U B b a ha hs hout
  have hE : 0 < expOut lam blk b B := Real.exp_pos _
  by_cases hU : (U.card : ℝ) ≤ ε * (t + 1)
  swap
  · have h1 : stp q (v t U) B (expOut lam blk b) = 0 := sum_eq_zero fun e _ => by
      rw [hv.stop t U e (not_le.1 hU), zero_mul]
    rw [h1]
    exact mul_nonneg (by linarith only [hld1]) hE.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : c * N ≤ (cell blk b).card := hg.card_ge b
  have hK0 : (0 : ℝ) < (cell blk b).card := lt_of_lt_of_le (mul_pos hc hN0) hK
  obtain ⟨x₀, hx₀⟩ : (cell blk b).Nonempty := card_pos.1 (by exact_mod_cast hK0)
  have hx₀' := mem_cell.1 hx₀
  -- the mean change with the law `w`
  have hW : ∑ e : Edge N, w e * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) ≤ -d := by
    refine (sum_psi_le hg hs hx₀').trans ?_
    have hσ := hg.rate_ge x₀
    have hσ0 := siteRate_nonneg hg.nonneg x₀
    have hD : 0 < 1 + (q : ℝ) ^ 2 * a := by positivity
    have hD' := hD.ne'
    have hN' := hN0.ne'
    have h1 : (1 + (q : ℝ) ^ 2 * a) * ((1 / (1 + (q : ℝ) ^ 2 * a) + ξ) * (cell blk b).card) =
        (cell blk b).card + ξ * (cell blk b).card + (q : ℝ) ^ 2 * a * (ξ * (cell blk b).card) := by
      field_simp
      ring
    have h2 := mul_le_mul_of_nonneg_left hout hD.le
    rw [h1] at h2
    have h3 : 0 ≤ (q : ℝ) ^ 2 * a * (ξ * (cell blk b).card) := by positivity
    have h4 : (B ∩ cell blk b).card - (q : ℝ) ^ 2 * a * (cell blk b \ B).card ≤ -(ξ * (cell blk b).card) := by
      have h5 := card_out blk b B
      linarith only [h2, h3, h5]
    have h6 : coefB q * (B ∩ cell blk b).card - coefP q * a * (cell blk b \ B).card ≤
        -(coefB q * (ξ * (cell blk b).card)) := by
      have h7 := mul_le_mul_of_nonneg_left h4 hr.le
      rw [coefP_eq_mul]
      linarith only [h7]
    refine (mul_le_mul_of_nonneg_left h6 hσ0).trans ?_
    have h8 : (1 - 1 / 4) * (2 / N) * (coefB q * (ξ * (c * N))) ≤
        siteRate w x₀ * (coefB q * (ξ * (cell blk b).card)) :=
      mul_le_mul hσ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hξ.le) hr.le) (by positivity) hσ0
    have h9 : (1 - 1 / 4) * (2 / N) * (coefB q * (ξ * (c * N))) = 3 / 2 * (c * ξ * coefB q) := by
      field_simp
      ring
    rw [h9] at h8
    linarith only [h8, hd2]
  -- the law of the policy
  obtain ⟨F, hF⟩ : ∃ F : Edge N → ℝ, F = fun e =>
      1 + lam * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) + 4 * lam ^ 2 := ⟨_, rfl⟩
  have hFe : ∀ e : Edge N, F e =
      1 + lam * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) + 4 * lam ^ 2 := fun e => by
    rw [hF]
  have hl2 : 4 * lam ^ 2 ≤ lam * d / 4 := by
    rw [hlam]
    exact le_of_eq (by ring)
  have hl3 : 4 * lam ^ 2 ≤ 1 := by linarith only [hl2, hld1]
  have hF3 : ∀ e, F e ≤ 3 := by
    intro e
    have h1 := psi_le_one q (cell blk b) B e.1.1 e.1.2
    have h2 := psi_le_one q (cell blk b) B e.1.2 e.1.1
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hl0.le
    rw [hFe e]
    linarith only [h3, hl1, hl3]
  have hFw : ∑ e, w e * F e ≤ 1 - 3 / 4 * (lam * d) := by
    have h1 : ∑ e, w e * F e = (1 + 4 * lam ^ 2) * ∑ e, w e +
        lam * ∑ e : Edge N, w e * (psi q (cell blk b) B e.1.1 e.1.2 + psi q (cell blk b) B e.1.2 e.1.1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [hFe e]
      ring
    have h2 := mul_le_mul_of_nonneg_left hW hl0.le
    rw [h1, hg.sum_one]
    linarith only [h2, hl2]
  have hε1 : ε ≤ 1 := by linarith only [hεle, hld1]
  have h1 := hv.sum_mul_le hg.sum_one hε1 hU hF3 (by norm_num)
  have h2 : stp q (v t U) B (expOut lam blk b) ≤ expOut lam blk b B * ∑ e, v t U e * F e := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (exp_edge hq hl0.le hl1 blk b B e) (hv.nonneg t U e)
    refine h3.trans (le_of_eq ?_)
    rw [hFe e]
    ring
  have h4 : ∑ e, v t U e * F e ≤ 1 - lam * d / 2 := by
    have h5 := mul_le_mul_of_nonneg_left hFw (sub_nonneg.2 hε1)
    have h6 : 0 ≤ ε * (1 - 3 / 4 * (lam * d)) := mul_nonneg hε.le (by linarith only [hld1])
    linarith only [h1, h5, h6, hεle]
  refine h2.trans ((mul_le_mul_of_nonneg_left h4 hE.le).trans (le_of_eq ?_))
  ring

/-! ## A potential with a barrier -/

/-- In every block `b` at most the fraction `u b` of the sites is outside `B`. -/
def Lev (u : Fin m → ℝ) (blk : Fin N → Fin m) (B : Finset (Fin N)) : Prop :=
  ∀ b, ((cell blk b \ B).card : ℝ) ≤ u b * (cell blk b).card

theorem Lev_mono {u u' : Fin m → ℝ} {blk : Fin N → Fin m} {B : Finset (Fin N)} (h : Lev u blk B) (hu : ∀ b, u b ≤ u' b) :
    Lev u' blk B := fun b => (h b).trans (mul_le_mul_of_nonneg_right (hu b) (Nat.cast_nonneg _))

/-- The exponential weight of the block `b`, relative to the fraction `z`. -/
def potX (lam z : ℝ) (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) : ℝ :=
  Real.exp (lam * (((cell blk b \ B).card : ℝ) - z * (cell blk b).card))

theorem potX_nonneg (lam z : ℝ) (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) : 0 ≤ potX lam z blk b B :=
  (Real.exp_pos _).le

theorem potX_eq (lam z : ℝ) (blk : Fin N → Fin m) (b : Fin m) (B : Finset (Fin N)) :
    potX lam z blk b B = Real.exp (-(lam * (z * (cell blk b).card))) * expOut lam blk b B := by
  unfold potX expOut
  rw [← Real.exp_add]
  congr 1
  ring

theorem stp_potX_drift {μ : Edge N → ℝ} {lam κ z : ℝ} {blk : Fin N → Fin m} {b : Fin m} {B : Finset (Fin N)}
    (h : stp q μ B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B) :
    stp q μ B (potX lam z blk b) ≤ (1 - κ) * potX lam z blk b B := by
  have h1 : potX lam z blk b = fun A => Real.exp (-(lam * (z * (cell blk b).card))) * expOut lam blk b A :=
    funext fun A => potX_eq lam z blk b A
  rw [h1, stp_const_mul]
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(lam * (z * (cell blk b).card)))).le
  refine h2.trans (le_of_eq ?_)
  ring

theorem stp_potX_le {μ : Edge N → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) {lam y z : ℝ} (hl : 0 ≤ lam)
    {blk : Fin N → Fin m} {b : Fin m} {B : Finset (Fin N)} (h : ((cell blk b \ B).card : ℝ) ≤ y * (cell blk b).card) :
    stp q μ B (potX lam z blk b) ≤ Real.exp (lam * (2 + (y - z) * (cell blk b).card)) := by
  refine stp_le_const hμ hμ1 hq B (Real.exp_pos _).le fun e mk => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
  have h1 := cnt_gate_ge e mk (cell blk b) B
  have h2 := card_out blk b B
  have h3 := card_out blk b (gateS e mk B)
  linarith only [h, h1, h2, h3]

/-- The potential: a barrier at the fractions `u`, and a weight that decays above the fractions `g`. -/
def potH (lam κ A D : ℝ) (blk : Fin N → Fin m) (u g : Fin m → ℝ) (i : ℕ) (B : Finset (Fin N)) : ℝ :=
  A * ∑ b, potX lam (u b) blk b B + ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ i * potX lam (g b) blk b B + D * i

section Barrier

variable {c C lam κ μ A ε : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} {v : Policy N} {u g : Fin m → ℝ}

theorem potH_step (hq : 1 ≤ q) (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hμ : 0 < μ)
    (hK : ∀ b, c * N ≤ (cell blk b).card) {ρ : Edge N → ℝ} (hρ : ∀ e, 0 ≤ ρ e) (hρ1 : ∑ e, ρ e ≤ 1)
    (hA : A = Real.exp (-(lam * μ * (c * N)))) (i : ℕ) {B : Finset (Fin N)}
    (hu : ∀ b, u b < 1 → u b * (cell blk b).card ≤ (cell blk b \ B).card →
      stp q ρ B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B)
    (hd : ∀ b, g b < 1 → (g b - μ) * (cell blk b).card ≤ (cell blk b \ B).card →
      stp q ρ B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B) :
    stp q ρ B (potH lam κ A (6 * m * A) blk u g i) ≤ potH lam κ A (6 * m * A) blk u g (i + 1) B := by
  have hA0 : 0 < A := by rw [hA]; exact Real.exp_pos _
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.2 hκ1
  have h3 : Real.exp (lam * 2) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith only [hl1])).trans exp_one_le_three
  have hU : ∀ b, stp q ρ B (potX lam (u b) blk b) ≤ potX lam (u b) blk b B + 3 := by
    intro b
    have h0 := potX_nonneg lam (u b) blk b B
    have hlow : ((cell blk b \ B).card : ℝ) ≤ u b * (cell blk b).card →
        stp q ρ B (potX lam (u b) blk b) ≤ potX lam (u b) blk b B + 3 := by
      intro h
      have h4 := stp_potX_le hρ hρ1 hq (z := u b) hl0.le h
      have e1 : lam * (2 + (u b - u b) * (cell blk b).card) = lam * 2 := by ring
      rw [e1] at h4
      linarith only [h4, h3, h0]
    by_cases hb : u b < 1
    · by_cases h : u b * (cell blk b).card ≤ (cell blk b \ B).card
      · have h4 := stp_potX_drift (z := u b) (hu b hb h)
        have h5 := mul_nonneg hκ0.le h0
        linarith only [h4, h5]
      · exact hlow (not_le.1 h).le
    · refine hlow ((card_out_le blk b B).trans ?_)
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (not_lt.1 hb)
  have hG : ∀ b ∈ univ.filter (fun b => g b < 1), stp q ρ B (fun A' => (1 - κ) ^ i * potX lam (g b) blk b A') ≤
      (1 - κ) ^ (i + 1) * potX lam (g b) blk b B + 3 * A := by
    intro b hb
    have hb1 : g b < 1 := (mem_filter.1 hb).2
    have h0 := potX_nonneg lam (g b) blk b B
    have hp0 : 0 ≤ (1 - κ) ^ i := pow_nonneg h1κ i
    have hp1 : (1 - κ) ^ i ≤ 1 := pow_le_one₀ h1κ (by linarith only [hκ0])
    rw [stp_const_mul]
    by_cases h : (g b - μ) * (cell blk b).card ≤ (cell blk b \ B).card
    · have h4 := mul_le_mul_of_nonneg_left (stp_potX_drift (z := g b) (hd b hb1 h)) hp0
      have e1 : (1 - κ) ^ i * ((1 - κ) * potX lam (g b) blk b B) = (1 - κ) ^ (i + 1) * potX lam (g b) blk b B := by
        rw [pow_succ]
        ring
      rw [e1] at h4
      linarith only [h4, hA0]
    · have h4 := stp_potX_le hρ hρ1 hq (z := g b) hl0.le (not_le.1 h).le
      have h5 : Real.exp (lam * (2 + (g b - μ - g b) * (cell blk b).card)) ≤ 3 * A := by
        have e1 : lam * (2 + (g b - μ - g b) * (cell blk b).card) = lam * 2 + -(lam * μ * (cell blk b).card) := by ring
        rw [e1, Real.exp_add, hA]
        refine mul_le_mul h3 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by norm_num)
        exact mul_le_mul_of_nonneg_left (hK b) (mul_pos hl0 hμ).le
      have h6 : 0 ≤ (1 - κ) ^ (i + 1) * potX lam (g b) blk b B := mul_nonneg (pow_nonneg h1κ _) h0
      have h7 : (1 - κ) ^ i * stp q ρ B (potX lam (g b) blk b) ≤ (1 - κ) ^ i * (3 * A) :=
        mul_le_mul_of_nonneg_left (h4.trans h5) hp0
      have h8 : (1 - κ) ^ i * (3 * A) ≤ 1 * (3 * A) := mul_le_mul_of_nonneg_right hp1 (by linarith only [hA0])
      linarith only [h6, h7, h8]
  have hD0 : (0 : ℝ) ≤ 6 * m * A * i := by positivity
  have a1 := stp_sum q ρ B univ fun b => potX lam (u b) blk b
  have a2 := stp_sum q ρ B (univ.filter fun b => g b < 1) fun b A' => (1 - κ) ^ i * potX lam (g b) blk b A'
  have a3 := stp_const_mul q ρ B A fun A' => ∑ b, potX lam (u b) blk b A'
  have a4 := stp_add q ρ B (fun A' => A * ∑ b, potX lam (u b) blk b A')
    fun A' => ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ i * potX lam (g b) blk b A'
  have a5 := stp_add q ρ B (fun A' => A * ∑ b, potX lam (u b) blk b A' +
    ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ i * potX lam (g b) blk b A') fun _ => 6 * m * A * i
  have a6 : stp q ρ B (fun _ => 6 * m * A * i) ≤ 6 * m * A * i := stp_le_const hρ hρ1 hq B hD0 fun _ _ => le_rfl
  have b1 := mul_le_mul_of_nonneg_left (sum_le_sum fun b (_ : b ∈ univ) => hU b) hA0.le
  have b2 := sum_le_sum hG
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b1
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b2
  have b3 : ((univ.filter fun b => g b < 1).card : ℝ) * (3 * A) ≤ m * (3 * A) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hA0])
    have h4 : (univ.filter fun b => g b < 1).card ≤ Fintype.card (Fin m) := card_le_univ _
    rw [Fintype.card_fin] at h4
    exact_mod_cast h4
  have e0 : stp q ρ B (potH lam κ A (6 * m * A) blk u g i) = stp q ρ B (fun A' => A * ∑ b, potX lam (u b) blk b A' +
      ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ i * potX lam (g b) blk b A' + 6 * m * A * i) := rfl
  rw [e0, a5, a4, a3, a1, a2]
  unfold potH
  push_cast
  linarith only [a6, b1, b2, b3]

/-- **The barrier holds and the fractions fall below `g`.** At a support within the fractions `u + μ`, the sites of the block `b`
outside the support decrease on average (`stp … ≤ (1 - κ) …`) as long as their fraction is at least `u b`, or at least
`g b - μ`. This is needed only if `u b < 1`, or `g b < 1`. -/
theorem barrier_fill (hq : 1 ≤ q) (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hμ : 0 < μ)
    (hc : 0 < c) (hN : 1 ≤ N) (hK : ∀ b, c * N ≤ (cell blk b).card) (hv : ∀ t U e, 0 ≤ v t U e)
    (hv1 : ∀ t U, ∑ e, v t U e ≤ 1) (hg0 : ∀ b, 0 ≤ g b)
    (hu : ∀ t U B b, Lev (fun b => u b + μ) blk B → u b < 1 → u b * (cell blk b).card ≤ (cell blk b \ B).card →
      stp q (v t U) B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B)
    (hd : ∀ t U B b, Lev (fun b => u b + μ) blk B → g b < 1 → (g b - μ) * (cell blk b).card ≤ (cell blk b \ B).card →
      stp q (v t U) B (expOut lam blk b) ≤ (1 - κ) * expOut lam blk b B)
    (s k : ℕ) (U B : Finset (Fin N)) (hB : Lev u blk B) :
    prb q v s k U B (fun B' => Lev (fun b => u b + μ) blk B' ∧ Lev g blk B') ≤
      Real.exp (-(lam * μ * (c * N))) * (m + 6 * m * k) +
        ((univ.filter fun b => g b < 1).card : ℝ) * ((1 - κ) ^ k * Real.exp (lam * N)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (-(lam * μ * (c * N))) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact Real.exp_pos _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.2 hκ1
  have t1 : ∀ B' : Finset (Fin N), 0 ≤ A * ∑ b, potX lam (u b) blk b B' := fun B' =>
    mul_nonneg hA0.le (sum_nonneg fun b _ => potX_nonneg _ _ _ _ _)
  have t2 : ∀ (i : ℕ) (B' : Finset (Fin N)), ∀ b ∈ univ.filter (fun b => g b < 1),
      0 ≤ (1 - κ) ^ i * potX lam (g b) blk b B' := fun i B' b _ =>
    mul_nonneg (pow_nonneg h1κ i) (potX_nonneg _ _ _ _ _)
  have t3 : ∀ i : ℕ, (0 : ℝ) ≤ 6 * m * A * i := fun i => by positivity
  -- outside the barrier the potential is at least one
  have hout : ∀ (i : ℕ) (B' : Finset (Fin N)), ¬ Lev (fun b => u b + μ) blk B' →
      1 ≤ potH lam κ A (6 * m * A) blk u g i B' := by
    intro i B' h
    obtain ⟨b, hb⟩ := not_forall.1 h
    have hb' : (u b + μ) * (cell blk b).card < (cell blk b \ B').card := not_le.1 hb
    have h1 : Real.exp (lam * μ * (c * N)) ≤ potX lam (u b) blk b B' := by
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left (hK b) (mul_pos hl0 hμ).le
      have h3 := mul_le_mul_of_nonneg_left hb'.le hl0.le
      linarith only [h2, h3]
    have h4 : potX lam (u b) blk b B' ≤ ∑ b, potX lam (u b) blk b B' :=
      single_le_sum (f := fun b => potX lam (u b) blk b B') (fun b _ => potX_nonneg _ _ _ _ _) (mem_univ b)
    have h5 := mul_le_mul_of_nonneg_left (h1.trans h4) hA0.le
    have h6 : A * Real.exp (lam * μ * (c * N)) = 1 := by
      rw [hA, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h6] at h5
    have h7 := sum_nonneg (t2 i B')
    have h8 := t3 i
    unfold potH
    linarith only [h5, h7, h8]
  have h1 : ∀ B' : Finset (Fin N), ind (¬ (Lev (fun b => u b + μ) blk B' ∧ Lev g blk B')) ≤
      min 1 (potH lam κ A (6 * m * A) blk u g 0 B') := by
    intro B'
    refine le_min (ind_le_one _) ?_
    have hp : 0 ≤ potH lam κ A (6 * m * A) blk u g 0 B' := by
      have h7 := sum_nonneg (t2 0 B')
      have h8 := t3 0
      have h9 := t1 B'
      unfold potH
      linarith only [h7, h8, h9]
    by_cases hL : Lev (fun b => u b + μ) blk B'
    swap
    · exact (ind_le_one _).trans (hout 0 B' hL)
    by_cases hG : Lev g blk B'
    · exact (ind_of_not fun h => h ⟨hL, hG⟩).le.trans hp
    · refine (ind_le_one _).trans ?_
      obtain ⟨b, hb⟩ := not_forall.1 hG
      have hb' : g b * (cell blk b).card < (cell blk b \ B').card := not_le.1 hb
      have hK0 : (0 : ℝ) < (cell blk b).card := lt_of_lt_of_le (mul_pos hc hN0) (hK b)
      have hgb : g b < 1 := by
        have h2 := hb'.trans_le (card_out_le blk b B')
        by_contra h3
        have h4 := mul_le_mul_of_nonneg_right (not_lt.1 h3) hK0.le
        linarith only [h2, h4]
      have h3 : 1 ≤ (1 - κ) ^ 0 * potX lam (g b) blk b B' := by
        rw [pow_zero, one_mul]
        exact Real.one_le_exp (mul_nonneg hl0.le (sub_nonneg.2 hb'.le))
      have h4 : (1 - κ) ^ 0 * potX lam (g b) blk b B' ≤
          ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ 0 * potX lam (g b) blk b B' :=
        single_le_sum (f := fun b => (1 - κ) ^ 0 * potX lam (g b) blk b B') (t2 0 B')
          (mem_filter.2 ⟨mem_univ b, hgb⟩)
      have h8 := t3 0
      have h9 := t1 B'
      unfold potH
      linarith only [h3, h4, h8, h9]
  have hstep : ∀ i, i < k → ∀ U B, stp q (v (s + i) U) B (fun B' => min 1 (potH lam κ A (6 * m * A) blk u g i B')) ≤
      min 1 (potH lam κ A (6 * m * A) blk u g (i + 1) B) := by
    intro i _ U B
    have h2 : stp q (v (s + i) U) B (fun B' => min 1 (potH lam κ A (6 * m * A) blk u g i B')) ≤ 1 :=
      stp_le_const (hv _ _) (hv1 _ _) hq B zero_le_one fun _ _ => min_le_left _ _
    refine le_min h2 ?_
    by_cases hL : Lev (fun b => u b + μ) blk B
    · refine (stp_mono (hv _ _) hq B fun B' => min_le_right 1 (potH lam κ A (6 * m * A) blk u g i B')).trans ?_
      exact potH_step hq hl0 hl1 hκ0 hκ1 hμ hK (hv _ _) (hv1 _ _) hA i (fun b => hu _ _ B b hL) fun b => hd _ _ B b hL
    · exact h2.trans (hout (i + 1) B hL)
  have h2 := polMean_le_of_step hv hq (fun i B' => min 1 (potH lam κ A (6 * m * A) blk u g i B')) s k hstep U B
  have h3 : prb q v s k U B (fun B' => Lev (fun b => u b + μ) blk B' ∧ Lev g blk B') ≤
      polMean v s k U fun S => suppEx q S.reverse fun φ => min 1 (potH lam κ A (6 * m * A) blk u g 0 (φ B)) :=
    polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ _ _ => h1 (φ B)
  refine h3.trans (h2.trans ((min_le_right _ _).trans ?_))
  have h4 : ∑ b, potX lam (u b) blk b B ≤ m := by
    have h5 : ∑ b, potX lam (u b) blk b B ≤ ∑ _b : Fin m, (1 : ℝ) := sum_le_sum fun b _ =>
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl0.le (sub_nonpos.2 (hB b)))
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h5
  have h5 : ∑ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ k * potX lam (g b) blk b B ≤
      ((univ.filter fun b => g b < 1).card : ℝ) * ((1 - κ) ^ k * Real.exp (lam * N)) := by
    have h9 : ∀ b ∈ univ.filter (fun b => g b < 1), (1 - κ) ^ k * potX lam (g b) blk b B ≤
        (1 - κ) ^ k * Real.exp (lam * N) := by
      intro b _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg h1κ k)
      refine mul_le_mul_of_nonneg_left ?_ hl0.le
      have h6 := card_out_le blk b B
      have h7 := card_cell_le blk b
      have h8 : 0 ≤ g b * (cell blk b).card := mul_nonneg (hg0 b) (Nat.cast_nonneg _)
      linarith only [h6, h7, h8]
    have h10 := sum_le_sum h9
    rwa [sum_const, nsmul_eq_mul] at h10
  have h6 := mul_le_mul_of_nonneg_left h4 hA0.le
  rw [← hA]
  unfold potH
  linarith only [h5, h6]

end Barrier

/-! ## Numbers -/

/-- `N² exp (-α N)` is small for large `N`. -/
theorem exp_small {α η : ℝ} (hα : 0 < α) (hη : 0 < η) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ^ 2 * Real.exp (-(α * N)) ≤ η := by
  refine ⟨⌈6 / (α ^ 3 * η)⌉₊ + 1, Nat.le_add_left 1 _, fun N hN => ?_⟩
  have h1 : 6 / (α ^ 3 * η) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 := Real.pow_div_factorial_le_exp (α * N) (by positivity) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, div_le_iff₀ (by norm_num)] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (N : ℝ))
  have h5 := mul_le_mul_of_nonneg_left h2 hη.le
  have e1 : (N : ℝ) ^ 2 * (N * (α ^ 3 * η)) = η * (α * N) ^ 3 := by ring
  rw [e1] at h4
  linarith only [h4, h5]

theorem ceil_eq {x : ℝ} {K : ℕ} (h : x = K) : ⌈x⌉₊ = K := by
  rw [h]
  refine le_antisymm (Nat.ceil_le.2 le_rfl) ?_
  have h1 := Nat.le_ceil (K : ℝ)
  exact_mod_cast h1

theorem filter_card_zero (g : Fin m → ℝ) (h : ∀ b, ¬ g b < 1) : ((univ.filter fun b => g b < 1).card : ℝ) = 0 := by
  have h1 : (univ.filter fun b => g b < 1) = ∅ := filter_eq_empty_iff.2 fun b _ => h b
  rw [h1, card_empty, Nat.cast_zero]

theorem in_ge {blk : Fin N → Fin m} {b : Fin m} {B : Finset (Fin N)} {z : ℝ}
    (h : ((cell blk b \ B).card : ℝ) ≤ z * (cell blk b).card) :
    (1 - z) * (cell blk b).card ≤ (B ∩ cell blk b).card := by
  linarith only [h, card_out blk b B]

/-! ## One round of `k₁ N` gates -/

/-- The fractions `u` are kept and the fractions `u'` are reached: at a support within `u + μ`, the blocks have a supply for which
the number of sites outside the support has its limit below `u`, and below `u'`. -/
def RoundOK (q : ℕ) (μ : ℝ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (u u' : Fin m → ℝ) : Prop :=
  ∀ B : Finset (Fin N), Lev (fun b => u b + μ) blk B → ∀ b,
    (u b < 1 → ∃ a : ℝ, 0 < a ∧ Supply a blk w b B ∧ 1 / (1 + (q : ℝ) ^ 2 * a) + μ ≤ u b) ∧
    (u' b < 1 → ∃ a : ℝ, 0 < a ∧ Supply a blk w b B ∧ 1 / (1 + (q : ℝ) ^ 2 * a) + 2 * μ ≤ u' b)

/-- **One round.** -/
theorem one_round (hq : 1 ≤ q) (m : ℕ) {c C μ δ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ (k₁ : ℕ) (ε' : ℝ), 1 ≤ k₁ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m)
      (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v →
      ∀ u u' : Fin m → ℝ, (∀ b, 0 ≤ u' b) → RoundOK q μ blk w u u' →
      ∀ (s : ℕ) (U B : Finset (Fin N)), Lev u blk B → prb q v s (k₁ * N) U B (Lev u' blk) ≤ δ := by
  obtain ⟨lam, κ, ε', hl0, hl1, hκ0, hκ1, hε', hdr⟩ := drift_core (q := q) (C := C) hq hc hμ
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = ⌈2 * lam / κ⌉₊ + 1 := ⟨_, rfl⟩
  have hk1 : 2 * lam ≤ κ * k₁ := by
    have h1 : 2 * lam / κ ≤ k₁ := by
      refine (Nat.le_ceil _).trans ?_
      rw [hk₁]
      exact_mod_cast Nat.le_succ _
    rw [div_le_iff₀ hκ0] at h1
    linarith only [h1]
  refine ⟨k₁, ε', by omega, hε', fun ε hε hεle => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m + 6 * m * k₁ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨N₁, hN₁, hA⟩ := exp_small (α := lam * μ * c) (η := δ / (2 * M)) (by positivity) (by positivity)
  obtain ⟨N₂, _, hA'⟩ := exp_small (α := lam) (η := δ / (2 * (m + 1))) hl0 (by positivity)
  refine ⟨max N₁ N₂, fun N blk w v hN hg hv u u' hu0 hok s U B hB => ?_⟩
  have hN1 : 1 ≤ N := hN₁.trans ((le_max_left _ _).trans hN)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hN1' (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith only [h1, sq (N : ℝ)]
  have h1 := barrier_fill (u := u) (g := u') hq hl0 hl1 hκ0 hκ1 hμ hc hN1 hg.card_ge hv.nonneg hv.sum_le hu0
    (fun t U B b hL hb hout => by
      obtain ⟨a, ha, hsup, hle⟩ := (hok B hL b).1 hb
      exact hdr ε hε hεle N m blk w v hN1 hg hv t U B b a ha hsup
        ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hout))
    (fun t U B b hL hb hout => by
      obtain ⟨a, ha, hsup, hle⟩ := (hok B hL b).2 hb
      exact hdr ε hε hεle N m blk w v hN1 hg hv t U B b a ha hsup
        ((mul_le_mul_of_nonneg_right (by linarith only [hle]) (Nat.cast_nonneg _)).trans hout))
    s (k₁ * N) U B hB
  refine (prb_mono (G := fun B' => Lev (fun b => u b + μ) blk B' ∧ Lev u' blk B') hv.nonneg hq s (k₁ * N) U B
    fun A hA => hA.2).trans (h1.trans ?_)
  have h2 := hA N ((le_max_left _ _).trans hN)
  have h3 := hA' N ((le_max_right _ _).trans hN)
  rw [le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)] at h3
  -- the first term
  have h4 : Real.exp (-(lam * μ * (c * N))) * (m + 6 * m * ((k₁ * N : ℕ) : ℝ)) ≤ δ / 2 := by
    have e1 : lam * μ * (c * N) = lam * μ * c * N := by ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hkm : (0 : ℝ) ≤ 6 * m * k₁ := by positivity
    have h5 : (m : ℝ) + 6 * m * ((k₁ * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * M := by
      have h6 := mul_le_mul_of_nonneg_left hNsq hm0
      have h7 := mul_le_mul_of_nonneg_left hNN hkm
      have h8 := sq_nonneg (N : ℝ)
      rw [hM]
      push_cast
      linarith only [h6, h7, h8]
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(lam * μ * c * N))).le
    rw [e1]
    linarith only [h2, h6]
  -- the second term
  have h5 : ((univ.filter fun b => u' b < 1).card : ℝ) * ((1 - κ) ^ (k₁ * N) * Real.exp (lam * N)) ≤ δ / 2 := by
    have h6 : (1 - κ) ^ (k₁ * N) * Real.exp (lam * N) ≤ Real.exp (-(lam * N)) := by
      have h7 : (1 - κ) ^ (k₁ * N) ≤ Real.exp (-κ) ^ (k₁ * N) :=
        pow_le_pow_left₀ (sub_nonneg.2 hκ1) (Real.one_sub_le_exp_neg κ) _
      rw [← Real.exp_nat_mul] at h7
      refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 := mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      push_cast
      linarith only [h8]
    have h9 : ((univ.filter fun b => u' b < 1).card : ℝ) ≤ m := by
      have h4 : (univ.filter fun b => u' b < 1).card ≤ Fintype.card (Fin m) := card_le_univ _
      rw [Fintype.card_fin] at h4
      exact_mod_cast h4
    have h10 := mul_le_mul h9 h6 (mul_nonneg (pow_nonneg (sub_nonneg.2 hκ1) _) (Real.exp_pos _).le) (Nat.cast_nonneg m)
    have h11 := mul_le_mul_of_nonneg_right hNsq (Real.exp_pos (-(lam * N))).le
    have h12 := mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h13 : 0 ≤ (N : ℝ) ^ 2 * Real.exp (-(lam * N)) := by positivity
    linarith only [h3, h10, h12, h13]
  linarith only [h4, h5]

end Win

open Win

/-- **The drift in one block.** Let `p = q²/(q² + 1)`, `r = 1/(q² + 1)`. If the sites of `b` meet the support with
probability `a`, then the number of the sites of `b` outside the support falls on average by a constant in every gate, as long
as their fraction is larger than `r/(r + p a) = 1/(1 + q² a)`. This holds at every time `t`. -/
theorem drift_block {q : ℕ} (hq : 2 ≤ q) {c C a ξ : ℝ} (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1) (hξ : 0 < ξ) :
    ∃ lam κ ε' : ℝ, 0 < lam ∧ lam ≤ 1 ∧ 0 < κ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N m : ℕ)
      (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v →
      ∀ (t : ℕ) (U B : Finset (Fin N)) (b : Fin m), Supply a blk w b B →
        (1 / (1 + (q : ℝ) ^ 2 * a) + ξ) * (cell blk b).card ≤ (cell blk b \ B).card →
        ∑ e, v t U e * ∑ mk, wt q mk * expOut lam blk b (gateS e mk B) ≤ (1 - κ) * expOut lam blk b B := by
  have _ := ha1
  obtain ⟨lam, κ, ε', hl0, hl1, hκ0, _, hε', h⟩ := drift_core (q := q) (C := C) (le_trans (by norm_num) hq) hc hξ
  exact ⟨lam, κ, ε', hl0, hl1.trans (by norm_num), hκ0, hε', fun ε hε hεle => ⟨1, fun N m blk w v hN hg hv t U B b hs hout =>
    h ε hε hεle N m blk w v hN hg hv t U B b a ha hs hout⟩⟩

/-- **The window is kept.** -/
theorem windowKeep : WindowKeep := by
  intro q m c C ε₁ hq hc hε₁ hε₁'
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
    linarith only [h2]
  have hQ0 : (0 : ℝ) < (q : ℝ) ^ 2 := by linarith only [hQ]
  have hiQ : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hQ
  have hQ' := hQ0.ne'
  have hξ : 0 < ε₁ / 2 := by linarith only [hε₁]
  obtain ⟨lam, κ, ε', hl0, hl1, hκ0, hκ1, hε', hdr⟩ := drift_core (q := q) (C := C) hq1 hc hξ
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = lam * (ε₁ / 2) * c / 2 := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  refine ⟨c₂, ε', hc₂0, hε', fun ε hε hεle => ?_⟩
  obtain ⟨N₀, hN₀, hA⟩ := exp_small (α := c₂) (η := 1 / (7 * m + 1)) hc₂0 (by positivity)
  refine ⟨N₀, fun N blk w v hN hg hv s k hk U B hB => ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - 1 / (q : ℝ) ^ 2 - 2 * ε₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith only [hiQ, hε₁']
  -- the limit fraction for the supply `a`
  have hlim : 1 / (1 + (q : ℝ) ^ 2 * a) ≤ 1 / (q : ℝ) ^ 2 + ε₁ := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 1 + (q : ℝ) ^ 2 * a = (q : ℝ) ^ 2 * (1 - 2 * ε₁) := by
      rw [ha]
      field_simp
      ring
    have e2 : (1 / (q : ℝ) ^ 2 + ε₁) * ((q : ℝ) ^ 2 * (1 - 2 * ε₁)) =
        1 + ε₁ * ((q : ℝ) ^ 2 * (1 - 2 * ε₁) - 2) := by
      field_simp
      ring
    rw [e1, e2]
    have h1 : 4 * (1 - 2 * ε₁) ≤ (q : ℝ) ^ 2 * (1 - 2 * ε₁) :=
      mul_le_mul_of_nonneg_right hQ (by linarith only [hε₁'])
    have h2 : 0 ≤ ε₁ * ((q : ℝ) ^ 2 * (1 - 2 * ε₁) - 2) :=
      mul_nonneg hε₁.le (by linarith only [h1, hε₁'])
    linarith only [h2]
  have hB' : Lev (fun _ => 1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁) blk B := fun b => by
    have h2 : ((cell blk b \ B).card : ℝ) ≤ (1 / (q : ℝ) ^ 2 + ε₁) * (cell blk b).card := hB b
    have h3 : (1 / (q : ℝ) ^ 2 + ε₁) * (cell blk b).card ≤ (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁) * (cell blk b).card :=
      mul_le_mul_of_nonneg_right (by linarith only [hε₁]) (Nat.cast_nonneg _)
    exact h2.trans h3
  have h1 := barrier_fill (u := fun _ => 1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁) (g := fun _ => 1) (blk := blk) (v := v) (μ := ε₁ / 2)
    hq1 hl0 hl1 hκ0 hκ1 hξ hc hN1 hg.card_ge hv.nonneg hv.sum_le (fun _ => zero_le_one)
    (fun t U B b hL _ hout => by
      have hsup : Supply a blk w b B := supply_of_all hg ha0.le (fun b' => by
        have h2 : (1 - (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁ + ε₁ / 2)) * ((cell blk b').card : ℝ) ≤
            (B ∩ cell blk b').card := in_ge (hL b')
        have e1 : 1 - (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁ + ε₁ / 2) = a := by
          rw [ha]
          ring
        rwa [e1] at h2) b
      have h2 : (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁) * ((cell blk b).card : ℝ) ≤ (cell blk b \ B).card := hout
      have h3 : (1 / (1 + (q : ℝ) ^ 2 * a) + ε₁ / 2) * ((cell blk b).card : ℝ) ≤
          (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁) * (cell blk b).card :=
        mul_le_mul_of_nonneg_right (by linarith only [hlim]) (Nat.cast_nonneg _)
      exact hdr ε hε hεle N m blk w v hN1 hg hv t U B b a ha0 hsup (h3.trans h2))
    (fun t U B b _ hb _ => absurd hb (lt_irrefl _))
    s k U B hB'
  rw [filter_card_zero (m := m) (fun _ => 1) (fun _ => lt_irrefl _), zero_mul, add_zero] at h1
  refine (le_prb hv.nonneg hq1 s k U B _ fun S φ _ => ?_).trans (h1.trans ?_)
  · split_ifs with hw
    · exact ind_nonneg _
    · refine (ind_of ?_).ge
      intro h
      refine hw fun b => ?_
      have h2 : ((cell blk b \ φ B).card : ℝ) ≤ (1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁ + ε₁ / 2) * (cell blk b).card := h.1 b
      have e1 : 1 / (q : ℝ) ^ 2 + 3 / 2 * ε₁ + ε₁ / 2 = 1 / (q : ℝ) ^ 2 + 2 * ε₁ := by ring
      rwa [e1] at h2
  · have h2 := hA N hN
    rw [le_div_iff₀ (by positivity)] at h2
    have hkN : (k : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hk
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : (m : ℝ) + 6 * m * k ≤ (N : ℝ) ^ 2 * (7 * m + 1) := by
      have h4 := mul_le_mul_of_nonneg_left hNsq hm0
      have h5 := mul_le_mul_of_nonneg_left hkN (by positivity : (0 : ℝ) ≤ 6 * m)
      have h6 := sq_nonneg (N : ℝ)
      linarith only [h4, h5, h6]
    have e1 : Real.exp (-(lam * (ε₁ / 2) * (c * N))) = Real.exp (-(c₂ * N)) * Real.exp (-(c₂ * N)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hc₂]
      ring
    rw [e1]
    have hE := Real.exp_pos (-(c₂ * N))
    calc Real.exp (-(c₂ * N)) * Real.exp (-(c₂ * N)) * (m + 6 * m * k)
        ≤ Real.exp (-(c₂ * N)) * Real.exp (-(c₂ * N)) * ((N : ℝ) ^ 2 * (7 * m + 1)) :=
          mul_le_mul_of_nonneg_left h3 (mul_pos hE hE).le
      _ = Real.exp (-(c₂ * N)) * ((N : ℝ) ^ 2 * Real.exp (-(c₂ * N)) * (7 * m + 1)) := by ring
      _ ≤ Real.exp (-(c₂ * N)) * 1 := mul_le_mul_of_nonneg_left h2 hE.le
      _ = Real.exp (-(c₂ * N)) := mul_one _

namespace Win

/-! ## From the hub to every block -/

/-- The limit of the fraction outside the support for a small supply `a`. -/
theorem lim_small {Q a z μ : ℝ} (hQ : 4 ≤ Q) (hz : 0 < z) (hz1 : z ≤ 1 / 8) (ha : 33 / 100 * z ≤ a) (hμ : μ ≤ z / 200) :
    1 / (1 + Q * a) + 2 * μ ≤ 1 - z := by
  have ha0 : 0 < a := by linarith only [hz, ha]
  have h1 : 1 + 132 / 100 * z ≤ 1 + Q * a := by
    have h2 := mul_le_mul_of_nonneg_right hQ ha0.le
    linarith only [h2, ha]
  have h3 : 1 / (1 + Q * a) ≤ 1 / (1 + 132 / 100 * z) := one_div_le_one_div_of_le (by linarith only [hz]) h1
  have h4 : 1 / (1 + 132 / 100 * z) ≤ 1 - 101 / 100 * z := by
    rw [div_le_iff₀ (by linarith only [hz])]
    have h5 := mul_le_mul_of_nonneg_left hz1 hz.le
    linarith only [h5, hz]
  linarith only [h3, h4, hμ]

/-- The limit of the fraction outside the support if all blocks have the supply `1 - y`. -/
theorem lim_uniform {Q ν ε₂ μ y : ℝ} (hQ : 4 ≤ Q) (hε₂ : 0 < ε₂) (hμ0 : 0 < μ) (hμ : μ = ν * ε₂ / 100)
    (hy1 : 1 / Q + ε₂ ≤ y) (hy2 : ν / 2 ≤ 1 - y) (hy3 : 0 ≤ y) :
    1 / (1 + Q * (1 - y)) ≤ y - 4 * μ := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hν : 0 < ν := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε₂.le
    linarith only [h1, hμ, hμ0]
  have hy4 : 0 < 1 - y := by linarith only [hν, hy2]
  have hD : 0 < 1 + Q * (1 - y) := by
    have h1 := mul_pos hQ0 hy4
    linarith only [h1]
  rw [div_le_iff₀ hD]
  have hQ' := hQ0.ne'
  have e1 : Q * (1 / Q + ε₂) = 1 + Q * ε₂ := by
    field_simp
  have h1 : 1 + Q * ε₂ ≤ Q * y := by
    have h2 := mul_le_mul_of_nonneg_left hy1 hQ0.le
    rwa [e1] at h2
  have h3 : ν / 2 * (Q * ε₂) ≤ (1 - y) * (Q * y - 1) :=
    mul_le_mul hy2 (by linarith only [h1]) (mul_pos hQ0 hε₂).le hy4.le
  have h4 : Q * (1 - y) ≤ Q * 1 := mul_le_mul_of_nonneg_left (by linarith only [hy3]) hQ0.le
  have h5 : 4 * μ * (1 + Q * (1 - y)) ≤ 4 * μ * (2 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith only [h4, hQ]) (by linarith only [hμ0])
  have h6 : 4 * μ * (2 * Q) = 8 / 100 * (ν * (Q * ε₂)) := by
    rw [hμ]
    ring
  have h7 : 0 < ν * (Q * ε₂) := mul_pos hν (mul_pos hQ0 hε₂)
  have e2 : (y - 4 * μ) * (1 + Q * (1 - y)) = 1 + (1 - y) * (Q * y - 1) - 4 * μ * (1 + Q * (1 - y)) := by ring
  rw [e2]
  linarith only [h3, h5, h6, h7]

/-- The fractions during the first phase: the blocks of depth at most `i` have been reached. -/
def lev1 (θ ρ : ℝ) (d : Fin m → ℕ) (i : ℕ) (b : Fin m) : ℝ := if d b ≤ i then 1 - θ * ρ ^ d b else 1

/-- The fractions during the second phase. -/
def lev2 (ν μ x₁ : ℝ) (i : ℕ) (_ : Fin m) : ℝ := max (1 - ν - i * μ) x₁

/-- **First phase**: the next block is reached from its neighbour. -/
theorem roundOK_lev1 {c C C₁ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hq : 2 ≤ q) (hc : 0 < c) (hN : 1 ≤ N)
    (hg : GoodWeight c C (1 / 4) L blk w) {a : Fin m} (ha : IsHubCell L blk w a) {d : Fin m → ℕ} (hd0 : d a = 0)
    (hdm : ∀ b, d b ≤ m) (hd : ∀ b, b = a ∨ ∃ b', Adj blk w b' b ∧ d b' < d b) (hC₁ : C ≤ C₁) (hC₁0 : 0 < C₁)
    {θ σ μ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσ2 : σ ≤ c ^ 2 / (2 * C₁)) (hμ0 : 0 < μ)
    (hμ : μ ≤ θ * (σ / 4) ^ m / 200) (i : ℕ) :
    RoundOK q μ blk w (lev1 θ (σ / 4) d i) (lev1 θ (σ / 4) d (i + 1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
    linarith only [h2]
  have hρ0 : 0 < σ / 4 := by linarith only [hσ]
  have hρ1 : σ / 4 ≤ 1 := by linarith only [hσ1]
  have hα0 : ∀ j : ℕ, 0 < θ * (σ / 4) ^ j := fun j => mul_pos hθ (pow_pos hρ0 j)
  have hα1 : ∀ j : ℕ, θ * (σ / 4) ^ j ≤ 1 / 8 := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1 : (σ / 4) ^ j ≤ 1) hθ.le
    linarith only [h1, hθ1]
  have hαm : ∀ b, μ ≤ θ * (σ / 4) ^ d b / 200 := fun b => by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 (hdm b)) hθ.le
    linarith only [h1, hμ]
  intro B hB
  -- the active fraction of a block that has been reached
  have hact : ∀ b, d b ≤ i → (θ * (σ / 4) ^ d b - μ) * (cell blk b).card ≤ (B ∩ cell blk b).card := by
    intro b hb
    have h1 : (1 - (lev1 θ (σ / 4) d i b + μ)) * ((cell blk b).card : ℝ) ≤ (B ∩ cell blk b).card := in_ge (hB b)
    have e1 : 1 - (lev1 θ (σ / 4) d i b + μ) = θ * (σ / 4) ^ d b - μ := by
      unfold lev1
      rw [ite_eq_left hb]
      ring
    rwa [e1] at h1
  have key : ∀ b, d b ≤ i + 1 →
      ∃ a' : ℝ, 0 < a' ∧ Supply a' blk w b B ∧ 1 / (1 + (q : ℝ) ^ 2 * a') + 2 * μ ≤ 1 - θ * (σ / 4) ^ d b := by
    intro b hb
    rcases hd b with h | ⟨b', hadj, hlt⟩
    · -- the hub supplies itself
      have hdb : d b = 0 := by rw [h, hd0]
      have h1 := hact b (by omega)
      have h2 := hαm b
      have h3 := hα0 (d b)
      have h4 : 0 ≤ θ * (σ / 4) ^ d b - μ := by linarith only [h2, h3]
      have h5 : 33 / 100 * (θ * (σ / 4) ^ d b) ≤ (θ * (σ / 4) ^ d b - μ) * (1 / 3) := by linarith only [h2, h3]
      refine ⟨(θ * (σ / 4) ^ d b - μ) * (1 / 3), by linarith only [h3, h5], ?_, lim_small hQ h3 (hα1 _) h5 h2⟩
      refine supply_of_one hg h4 b b h1 fun x hx => ?_
      have h6 := (ha x (hx.trans h)).2
      rw [h]
      linarith only [h6]
    · -- a neighbour of smaller depth
      have hne : b' ≠ b := fun hh => by
        rw [hh] at hlt
        exact lt_irrefl _ hlt
      have h1 := hact b' (by omega)
      have h2 := hαm b'
      have h3 := hα0 (d b')
      have h3' := hα0 (d b)
      have h4 : 0 ≤ θ * (σ / 4) ^ d b' - μ := by linarith only [h2, h3]
      have h5 : θ * (σ / 4) ^ d b ≤ σ / 4 * (θ * (σ / 4) ^ d b') := by
        have h6 : (σ / 4) ^ d b ≤ (σ / 4) ^ (d b' + 1) := pow_le_pow_of_le_one hρ0.le hρ1 hlt
        have h7 := mul_le_mul_of_nonneg_left h6 hθ.le
        rw [pow_succ] at h7
        linarith only [h7]
      have h8 : 33 / 100 * (θ * (σ / 4) ^ d b) ≤ (θ * (σ / 4) ^ d b' - μ) * σ := by
        have h9 : θ * (σ / 4) ^ d b' / 2 * σ ≤ (θ * (σ / 4) ^ d b' - μ) * σ :=
          mul_le_mul_of_nonneg_right (by linarith only [h2, h3]) hσ.le
        linarith only [h5, h9, h3']
      refine ⟨(θ * (σ / 4) ^ d b' - μ) * σ, by linarith only [h3', h8], ?_, lim_small hQ h3' (hα1 _) h8 (hαm b)⟩
      refine supply_of_one hg h4 b b' h1 fun x hx => ?_
      refine le_trans ?_ (rateTo_adj hg hc hN hne hadj hx)
      have h9 : siteRate w x ≤ 2 * C₁ / N := (siteRate_le hg hN x).trans
        (div_le_div_of_nonneg_right (by linarith only [hC₁]) hN0.le)
      have h10 := mul_le_mul hσ2 h9 (siteRate_nonneg hg.nonneg x) (by positivity)
      have hN' := hN0.ne'
      have hC' := hC₁0.ne'
      refine h10.trans (le_of_eq ?_)
      field_simp
  intro b
  constructor
  · intro hb
    have hb' : d b ≤ i := by
      by_contra h
      unfold lev1 at hb
      rw [ite_eq_right h] at hb
      exact lt_irrefl _ hb
    obtain ⟨a', h1, h2, h3⟩ := key b (by omega)
    refine ⟨a', h1, h2, ?_⟩
    unfold lev1
    rw [ite_eq_left hb']
    linarith only [h3, hμ0]
  · intro hb
    have hb' : d b ≤ i + 1 := by
      by_contra h
      unfold lev1 at hb
      rw [ite_eq_right h] at hb
      exact lt_irrefl _ hb
    obtain ⟨a', h1, h2, h3⟩ := key b hb'
    refine ⟨a', h1, h2, ?_⟩
    unfold lev1
    rw [ite_eq_left hb']
    exact h3

/-- **Second phase**: all blocks supply each other. -/
theorem roundOK_lev2 {c C L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hq : 2 ≤ q)
    (hg : GoodWeight c C (1 / 4) L blk w) {ν μ ε₂ : ℝ} (hν1 : ν ≤ 1 / 8) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ = ν * ε₂ / 100) (i : ℕ) :
    RoundOK q μ blk w (lev2 ν μ (1 / (q : ℝ) ^ 2 + ε₂) i) (lev2 ν μ (1 / (q : ℝ) ^ 2 + ε₂) (i + 1)) := by
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
    linarith only [h2]
  have hiQ : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hQ
  have hiQ0 : 0 < 1 / (q : ℝ) ^ 2 := one_div_pos.2 (by linarith only [hQ])
  have hν : 0 < ν := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε₂.le
    linarith only [h1, hμ, hμ0]
  have hμν : μ ≤ ν / 200 := by
    have h1 := mul_le_mul_of_nonneg_left hε₂1 hν.le
    linarith only [h1, hμ]
  have hiμ : 0 ≤ (i : ℝ) * μ := mul_nonneg (Nat.cast_nonneg i) hμ0.le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max (1 - ν - i * μ) (1 / (q : ℝ) ^ 2 + ε₂) := ⟨_, rfl⟩
  have hx1 : 1 / (q : ℝ) ^ 2 + ε₂ ≤ x := (le_max_right _ _).trans hx.ge
  have hx2 : x ≤ 1 - ν := by
    rw [hx]
    exact max_le (by linarith only [hiμ]) (by linarith only [hiQ, hε₂1, hν1])
  have hx' : x - μ ≤ max (1 - ν - ((i + 1 : ℕ) : ℝ) * μ) (1 / (q : ℝ) ^ 2 + ε₂) := by
    rcases max_choice (1 - ν - i * μ) (1 / (q : ℝ) ^ 2 + ε₂) with h | h
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [hx, h]
      push_cast
      ring
    · refine le_trans ?_ (le_max_right _ _)
      rw [hx, h]
      linarith only [hμ0]
  have hlim := lim_uniform (y := x + μ) hQ hε₂ hμ0 hμ (by linarith only [hx1, hμ0]) (by linarith only [hx2, hμν, hν])
    (by linarith only [hx1, hiQ0, hε₂, hμ0])
  intro B hB b
  have ha0 : 0 < 1 - (x + μ) := by linarith only [hx2, hμν, hν]
  have hsup : Supply (1 - (x + μ)) blk w b B := supply_of_all hg ha0.le (fun b' => by
    have h1 : ((cell blk b' \ B).card : ℝ) ≤
        (max (1 - ν - i * μ) (1 / (q : ℝ) ^ 2 + ε₂) + μ) * (cell blk b').card := hB b'
    rw [← hx] at h1
    exact in_ge h1) b
  constructor
  · intro _
    refine ⟨1 - (x + μ), ha0, hsup, ?_⟩
    show 1 / (1 + (q : ℝ) ^ 2 * (1 - (x + μ))) + μ ≤ max (1 - ν - i * μ) (1 / (q : ℝ) ^ 2 + ε₂)
    rw [← hx]
    linarith only [hlim, hμ0]
  · intro _
    refine ⟨1 - (x + μ), ha0, hsup, ?_⟩
    show 1 / (1 + (q : ℝ) ^ 2 * (1 - (x + μ))) + 2 * μ ≤ max (1 - ν - ((i + 1 : ℕ) : ℝ) * μ) (1 / (q : ℝ) ^ 2 + ε₂)
    linarith only [hlim, hμ0, hx']

end Win

/-- **From the hub to every block.** -/
theorem windowFill : WindowFill := by
  intro q m c C L θ ε₁ δ hq hc hL hθ hε₁ hδ
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hiQ0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
  -- the constants
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = |C| + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hCC : C ≤ C₁ := by rw [hC₁]; linarith only [le_abs_self C]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min 1 (c ^ 2 / (2 * C₁)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := hσ.le.trans (min_le_left _ _)
  have hσ2 : σ ≤ c ^ 2 / (2 * C₁) := hσ.le.trans (min_le_right _ _)
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = min θ (1 / 8) := ⟨_, rfl⟩
  have hθ0 : 0 < θ' := by rw [hθ']; exact lt_min hθ (by norm_num)
  have hθ1 : θ' ≤ 1 / 8 := hθ'.le.trans (min_le_right _ _)
  have hθ2 : θ' ≤ θ := hθ'.le.trans (min_le_left _ _)
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min ε₁ (1 / 2) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; exact lt_min hε₁ (by norm_num)
  have hε₂1 : ε₂ ≤ 1 / 2 := hε₂.le.trans (min_le_right _ _)
  have hε₂2 : ε₂ ≤ ε₁ := hε₂.le.trans (min_le_left _ _)
  have hρ0 : 0 < σ / 4 := by linarith only [hσ0]
  have hρ1 : σ / 4 ≤ 1 := by linarith only [hσ1]
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = θ' * (σ / 4) ^ m := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact mul_pos hθ0 (pow_pos hρ0 m)
  have hν1 : ν ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1 : (σ / 4) ^ m ≤ 1) hθ0.le
    rw [hν]
    linarith only [h1, hθ1]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ν * ε₂ / 100 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμν : μ ≤ ν / 200 := by
    have h1 := mul_le_mul_of_nonneg_left hε₂1 hν0.le
    linarith only [h1, hμ]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈1 / μ⌉₊ + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ (R : ℝ) * μ := by
    have h1 : 1 / μ ≤ R := by
      refine (Nat.le_ceil _).trans ?_
      rw [hR]
      exact_mod_cast Nat.le_succ _
    rwa [div_le_iff₀ hμ0] at h1
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ / (m + R + 1) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  obtain ⟨k₁, ε', hk₁, hε', hround⟩ := one_round (q := q) hq1 m (C := C) hc hμ0 hδ'0
  have hμν' : μ ≤ θ' * (σ / 4) ^ m / 200 := by
    rw [← hν]
    exact hμν
  refine ⟨(((m + R) * k₁ : ℕ) : ℝ), ε', ?_, hε', fun ε hε hεle => ?_⟩
  · have h1 : 0 < (m + R) * k₁ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  obtain ⟨N₀, hN₀⟩ := hround ε hε hεle
  refine ⟨max N₀ 1, fun N blk w v hN hg hv a ha s U B hB => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hg0 : GoodWeight c C (1 / 4) 0 blk w := hg.mono le_rfl hL.le
  have hrd := hN₀ N blk w v ((le_max_left _ _).trans hN) hg0 hv
  obtain ⟨d, hd0, hdm, hd⟩ := exists_depth_blocks hg a
  -- the start
  have hB0 : Lev (lev1 θ' (σ / 4) d 0) blk B := by
    intro b
    unfold lev1
    by_cases h : d b ≤ 0
    · rw [ite_eq_left h]
      have hdb : d b = 0 := Nat.le_zero.1 h
      have hba : b = a := by
        rcases hd b with h1 | ⟨b', _, h1⟩
        · exact h1
        · omega
      rw [hdb, pow_zero, mul_one, hba]
      have h1 := card_out blk a B
      have h2 := mul_le_mul_of_nonneg_right hθ2 (Nat.cast_nonneg (cell blk a).card : (0 : ℝ) ≤ (cell blk a).card)
      linarith only [h1, h2, hB]
    · rw [ite_eq_right h, one_mul]
      exact card_out_le blk b B
  -- first phase
  have hph1 : ∀ s' : ℕ, prb q v s' (m * (k₁ * N)) U B (Lev (lev1 θ' (σ / 4) d m) blk) ≤ m * δ' := fun s' =>
    prb_iter_add hv.nonneg hv.sum_le hq1 (k₁ * N) 0 hδ'0.le (fun i => Lev (lev1 θ' (σ / 4) d i) blk) m
      (fun i _ s'' _ U' B' hB' => hrd _ _ (fun b => by
          unfold lev1
          split_ifs
          · have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1 : (σ / 4) ^ d b ≤ 1) hθ0.le
            linarith only [h1, hθ1]
          · exact zero_le_one)
        (roundOK_lev1 hq hc hN1 hg ha hd0 hdm hd hCC hC₁0 hθ0 hθ1 hσ0 hσ1 hσ2 hμ0 hμν' i) s'' U' B' hB')
      s' (Nat.zero_le _) U B hB0
  -- second phase
  have hph2 : ∀ U' B' : Finset (Fin N), Lev (lev1 θ' (σ / 4) d m) blk B' →
      prb q v s (R * (k₁ * N)) U' B' (Lev (lev2 ν μ (1 / (q : ℝ) ^ 2 + ε₂) R) blk) ≤ R * δ' := by
    intro U' B' hB'
    refine prb_iter_add hv.nonneg hv.sum_le hq1 (k₁ * N) 0 hδ'0.le
      (fun i => Lev (lev2 ν μ (1 / (q : ℝ) ^ 2 + ε₂) i) blk) R
      (fun i _ s'' _ U' B' hB' => hrd _ _ (fun b => le_max_of_le_right (add_nonneg hiQ0 hε₂0.le))
        (roundOK_lev2 hq hg hν1 hε₂0 hε₂1 hμ0 hμ i) s'' U' B' hB') s (Nat.zero_le _) U' B' ?_
    refine Lev_mono hB' fun b => ?_
    refine le_trans ?_ (le_max_left _ _)
    unfold lev1
    rw [ite_eq_left (hdm b), Nat.cast_zero, zero_mul, sub_zero, hν]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1 (hdm b)) hθ0.le
    linarith only [h1]
  have h1 := prb_comp_add hv.nonneg hv.sum_le hq1 s (m * (k₁ * N)) (R * (k₁ * N)) U B _ _
    (mul_nonneg (Nat.cast_nonneg R) hδ'0.le) (hph1 _) hph2
  have e1 : ⌈(((m + R) * k₁ : ℕ) : ℝ) * N⌉₊ = m * (k₁ * N) + R * (k₁ * N) :=
    ceil_eq (by push_cast; ring)
  rw [e1]
  refine (le_prb hv.nonneg hq1 s _ U B (Lev (lev2 ν μ (1 / (q : ℝ) ^ 2 + ε₂) R) blk) fun S φ _ => ?_).trans (h1.trans ?_)
  · split_ifs with hw
    · exact ind_nonneg _
    · refine (ind_of ?_).ge
      intro h
      refine hw fun b => ?_
      have h2 : ((cell blk b \ φ B).card : ℝ) ≤ max (1 - ν - R * μ) (1 / (q : ℝ) ^ 2 + ε₂) * (cell blk b).card := h b
      have h3 : max (1 - ν - R * μ) (1 / (q : ℝ) ^ 2 + ε₂) ≤ 1 / (q : ℝ) ^ 2 + ε₁ :=
        max_le (by linarith only [hR1, hν0, hiQ0, hε₁]) (by linarith only [hε₂2])
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  · have h2 : (R : ℝ) * δ' + m * δ' = δ - δ' := by
      have hne : (m : ℝ) + R + 1 ≠ 0 := by positivity
      rw [hδ']
      field_simp
      ring
    linarith only [h2, hδ'0]

end StrongDesign.HubGraph

end
