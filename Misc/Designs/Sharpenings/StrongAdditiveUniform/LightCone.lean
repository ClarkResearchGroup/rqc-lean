import Misc.Designs.Sharpenings.MatchingStrongAdditive.Relaxation
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Smooth

/-!
# Smooth inputs have small components on every small set of sites

A component of the output of a circuit on a set `B` of sites is tested by products of one-site operators. Before the circuit each
one-site operator is spread over the past light cone of its site. For most sites the cones are disjoint and their operators have a
small normalized trace, and by the invariance under relabellings they sit at random positions. The placement lemma then gives a
small factor for each site of `B`.

## Main definitions and results

* `ConeLaw`: what is used of the circuit. For every outcome all sites of `B` except the bad ones have disjoint cones of bounded size
  with operators of small trace, and the number of bad sites has a small exponential moment;
* `compNorm_ch_le`: the component on `B` of the output of a smooth operator is at most `2 z ^ |B|`, for the permutations of the
  copies that do not mix the forward and the conjugate copies.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd MatchAdd.TestersAux MatchAdd.RelaxAux

variable {n q p p' : ℕ}

/-- The product of the one-site operators `E i`, `i ∈ B`, before the circuit with the outcome `ω`. -/
def backOp (L : SiteLaw n) (ω : L.Idx) (B : Finset (Fin n)) (E : Fin n → SecOp n q p p' Unit) : SecOp n q p p' Unit :=
  chanList p p' Unit (L.gates ω).reverse (siteProd B E)

/-- **The light cones of the sites of `B`.** Except for the bad sites they are disjoint, meet `B` in their own site only, have at
most `b` further sites and carry operators of normalized trace at most `κ`. The bad sites have the exponential moment `2 ^ |B|` at
the base `X`. -/
def ConeLaw (L : SiteLaw n) (q p p' : ℕ) (B : Finset (Fin n)) (b : ℕ) (κ X : ℝ) : Prop :=
  ∃ bad : L.Idx → Finset (Fin n), (∀ ω, bad ω ⊆ B) ∧ ∑ ω, L.wt ω * X ^ (bad ω).card ≤ 2 ^ B.card ∧
    ∀ (ω : L.Idx) (E : Fin n → SecOp n q p p' Unit), (∀ i ∈ B, SiteTester n q p p' i (E i)) →
      ∃ (g : Fin n → SecOp n q p p' Unit) (W : Fin n → Finset (Fin n)),
        (∀ i ∈ B \ bad ω, (g i).PosSemidef ∧ (1 - g i).PosSemidef ∧ ActsOn p p' Unit (W i) (g i) ∧ (W i).card ≤ b ∧
          Disjoint (W i) B ∧ (g i).trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) ∧
        (∀ i ∈ B \ bad ω, ∀ j ∈ B \ bad ω, i ≠ j → Disjoint (W i) (W j)) ∧
        ((q : ℝ) ^ (2 * (p + p') * (B \ bad ω).card) • siteProd (B \ bad ω) g -
          backOp L ω B E * (backOp L ω B E)ᴴ).PosSemidef

/-! ## Averages with weights -/

theorem re_trace_wavg_sq_le {J m : Type} [Fintype J] [Fintype m] [DecidableEq m] {w : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (A : J → Matrix m m ℂ) {y : Matrix m m ℂ} (hy : y.PosSemidef) :
    ((∑ i, w i • A i) * (∑ i, w i • A i)ᴴ * y).trace.re ≤ ∑ i, w i * (A i * (A i)ᴴ * y).trace.re := by
  obtain ⟨z, hz⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hy
  have h := hsN_sum_smul_le (w := w) hw hw1 fun i => z * A i
  have e : z * ∑ i, w i • A i = ∑ i, ((w i : ℝ) : ℂ) • (z * A i) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, real_smul_eq]
  have h1 : ∀ i, w i * (A i * (A i)ᴴ * (zᴴ * z)).trace.re = w i * hsN (z * A i) := fun i => by rw [re_trace_sq_mul]
  rw [hz, re_trace_sq_mul, e, Finset.sum_congr rfl fun i _ => h1 i]
  exact h

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The partial trace of the averaged output, with the average moved to the operator. -/
theorem traceOut_mul_ch (L : SiteLaw n) (N : SecOp n q p p' Unit) (Y : SecOp n q p p' α) :
    traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * L.ch q p p' α Y) =
      traceOut ((Ops.dropU (∑ ω, L.wt ω • chanList p p' Unit (L.gates ω).reverse N) ⊗ₖ (1 : Matrix α α ℂ)) * Y) := by
  have h1 : traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * L.ch q p p' α Y) =
      ∑ ω, L.wt ω • traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * chanList p p' α (L.gates ω) Y) := by
    have h2 : traceOutL (PReg n q p p') α ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * L.ch q p p' α Y) =
        ∑ ω, L.wt ω • traceOutL (PReg n q p p') α ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * chanList p p' α (L.gates ω) Y) := by
      rw [L.ch_apply, Matrix.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun ω _ => by rw [Matrix.mul_smul, LinearMap.map_smul_of_tower]
    exact h2
  rw [h1]
  ext a b
  rw [Ops.traceOut_dropU_mul, Matrix.sum_apply, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.smul_mul, trace_smul, Matrix.smul_apply, traceOut_mul_chanList, Ops.traceOut_dropU_mul]

/-! ## The testers -/

/-- Relabelling the sites outside of `B` does not change an average over the outcomes. -/
theorem sum_wt_eq_fixAvg (L : SiteLaw n) (B : Finset (Fin n)) (F : L.Idx → ℝ) :
    ∑ ω, L.wt ω * F ω = ∑ ω, L.wt ω * fixAvg B fun ν => F (L.shift ν ω) := by
  have h1 : ∀ ν : Equiv.Perm (Fin n), ∑ ω, L.wt ω * F (L.shift ν ω) = ∑ ω, L.wt ω * F ω := fun ν =>
    Fintype.sum_equiv (L.shift ν) _ _ fun ω => by rw [L.wt_shift]
  have h2 : fixAvg B (fun ν => ∑ ω, L.wt ω * F (L.shift ν ω)) = ∑ ω, L.wt ω * F ω :=
    (fixAvg_congr fun ν _ => h1 ν).trans (fixAvg_const B _)
  rw [← h2, fixAvg_sum B fun ω ν => L.wt ω * F (L.shift ν ω)]
  exact Finset.sum_congr rfl fun ω _ => fixAvg_const_mul B _ _

theorem backOp_shift (hq : 1 ≤ q) (L : SiteLaw n) (ω : L.Idx) {B : Finset (Fin n)} {E : Fin n → SecOp n q p p' Unit}
    (hE : ∀ i ∈ B, SiteTester n q p p' i (E i)) {ν : Equiv.Perm (Fin n)} (hν : ∀ i ∈ B, ν i = i) :
    backOp L (L.shift ν ω) B E = siteShift ν (backOp L ω B E) := by
  have hEB : ActsOn p p' Unit B (siteProd B E) :=
    actsOn_siteProd hq fun j hj => actsOn_mono hq (Finset.singleton_subset_iff.2 hj) (hE j hj).acts
  unfold backOp
  rw [siteShift_chanList, siteShift_of_fixed hEB hν, L.gates_shift, List.map_reverse]

/-- **The testers are small in a smooth state.** -/
theorem ConeLaw.tester_le (hq : 1 ≤ q) {L : SiteLaw n} {B : Finset (Fin n)} {b M : ℕ} {κ x c g₀ : ℝ} (hκ : 0 < κ)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hκx : Real.exp 1 * κ ≤ x / 2)
    (h : ConeLaw L q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * x)⁻¹) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : (Real.log (c * Fintype.card (PReg n q p p' × Unit)) + B.card * Real.log (1 / x)) / M ≤ x / 2)
    (hn : b * M + B.card + b * B.card ≤ n) {E : Fin n → SecOp n q p p' Unit}
    (hE : ∀ i ∈ B, SiteTester n q p p' i (E i)) {y : SecOp n q p p' Unit} (hy : y.PosSemidef) (hy1 : y.trace.re ≤ g₀)
    (hyc : ((c * g₀) • (1 : SecOp n q p p' Unit) - y).PosSemidef) :
    ∑ ω, L.wt ω * (backOp L ω B E * (backOp L ω B E)ᴴ * y).trace.re ≤
      3 * (2 * ((q : ℝ) ^ (2 * (p + p')) * x)) ^ B.card * g₀ := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (PReg n q p p' × Unit) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact Nat.cast_pos.2 Fintype.card_pos
  have hg₀ : 0 ≤ g₀ := (re_tr_nonneg hy).trans hy1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * (p + p')) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact pow_pos hq0 _
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = Q * x := ⟨_, rfl⟩
  have hX₀0 : 0 < X₀ := by
    rw [hX₀]
    exact mul_pos hQ0 hx0
  rw [← hQ, ← hX₀] at h ⊢
  rw [← hD] at hcM
  rcases hg₀.eq_or_lt with hg | hg
  · -- the operator vanishes
    have hy0 : y = 0 := by
      have h1 : y.trace = 0 := by
        have h2 : y.trace.re = 0 := le_antisymm (by rw [hg]; exact hy1) (re_tr_nonneg hy)
        rw [trace_eq_ofReal_re hy, h2, Complex.ofReal_zero]
      exact hy.trace_eq_zero_iff.1 h1
    rw [← hg, mul_zero, hy0]
    refine le_of_eq (Finset.sum_eq_zero fun ω _ => ?_)
    rw [Matrix.mul_zero, trace_zero, Complex.zero_re, mul_zero]
  obtain ⟨bad, hbad, hmean, hcone⟩ := h
  rw [sum_wt_eq_fixAvg L B fun ω => (backOp L ω B E * (backOp L ω B E)ᴴ * y).trace.re]
  -- one outcome
  have key : ∀ ω, (fixAvg B fun ν => (backOp L (L.shift ν ω) B E * (backOp L (L.shift ν ω) B E)ᴴ * y).trace.re) ≤
      3 * X₀ ^ B.card * g₀ * X₀⁻¹ ^ (bad ω).card := by
    intro ω
    obtain ⟨g, W, hg1, hW, hdom⟩ := hcone ω E hE
    obtain ⟨R, hR⟩ : ∃ R, R = siteProd (B \ bad ω) g := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ O, O = backOp L ω B E := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (B \ bad ω).card := ⟨_, rfl⟩
    have hmB : m + (bad ω).card = B.card := by
      rw [hm]
      exact Finset.card_sdiff_add_card_eq_card (hbad ω)
    rw [← hR, ← hO, ← hm, pow_mul, ← hQ] at hdom
    have hQm : 0 < Q ^ m := pow_pos hQ0 m
    have h1 : (fixAvg B fun ν => (backOp L (L.shift ν ω) B E * (backOp L (L.shift ν ω) B E)ᴴ * y).trace.re) ≤
        fixAvg B fun ν => Q ^ m * (siteShift ν R * y).trace.re := by
      refine fixAvg_mono fun ν hν => ?_
      rw [backOp_shift hq L ω hE hν, ← hO]
      have e2 : siteShift ν O * (siteShift ν O)ᴴ = siteShift ν (O * Oᴴ) := by
        rw [siteShift_mul, siteShift_conjTranspose]
      have e3 : siteShift ν (Q ^ m • R - O * Oᴴ) = Q ^ m • siteShift ν R - siteShift ν (O * Oᴴ) := rfl
      have h2 := Rqc.re_trace_mul_nonneg (posSemidef_siteShift ν hdom) hy
      rw [e3, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
        Complex.re_ofReal_mul] at h2
      rw [e2]
      linarith only [h2]
    refine h1.trans ?_
    rw [fixAvg_const_mul]
    -- the good sites in a list
    obtain ⟨e, he⟩ := exists_ofFn (B \ bad ω).toList
    have hlen : (B \ bad ω).toList.length = m := by rw [Finset.length_toList, hm]
    have hinj : Function.Injective e := List.nodup_ofFn.1 (by rw [he]; exact Finset.nodup_toList _)
    have hmem : ∀ l, e l ∈ B \ bad ω := fun l => Finset.mem_toList.1 (by rw [← he]; exact List.mem_ofFn.mpr ⟨l, rfl⟩)
    have h3 : ∀ ν : Equiv.Perm (Fin n), siteShift ν R = (List.ofFn fun l => siteShift ν (g (e l))).prod := by
      intro ν
      have e1 : R = (List.ofFn fun l => g (e l)).prod := by
        have e2 : List.ofFn (fun l => g (e l)) = (B \ bad ω).toList.map g := by
          have e3 : (List.ofFn e).map g = List.ofFn (g ∘ e) := by rw [List.map_ofFn]
          rw [he] at e3
          exact e3.symm
        rw [hR, e2]
        rfl
      have e4 : (fun l => siteShift ν (g (e l))) = siteShift ν ∘ fun l => g (e l) := rfl
      rw [e1, siteShift_list_prod, List.map_ofFn, e4]
    have hxB : 0 < x ^ B.card := pow_pos hx0 _
    have hθ : 0 < x ^ B.card * g₀ := mul_pos hxB hg
    have hlog : Real.log (c * g₀ * Fintype.card (PReg n q p p' × Unit) / (x ^ B.card * g₀)) / M ≤ x / 2 := by
      rw [← hD]
      have e1 : c * g₀ * D / (x ^ B.card * g₀) = c * D * (1 / x) ^ B.card := by
        rw [one_div, inv_pow]
        field_simp
      rw [e1, Real.log_mul (mul_pos hc hD0).ne' (pow_pos (one_div_pos.2 hx0) _).ne', Real.log_pow]
      exact hcM
    have h4 := fixAvg_prod_le_of_smooth hq hκ (mul_pos hc hg) hx0 hx1 hθ hM hκx hlog (B \ bad ω).toList.length B
      (fun l => W (e l)) (fun l => g (e l)) y (fun l => (hg1 _ (hmem l)).1) (fun l => (hg1 _ (hmem l)).2.1)
      (fun l => (hg1 _ (hmem l)).2.2.1) (fun l => (hg1 _ (hmem l)).2.2.2.1) (fun l => (hg1 _ (hmem l)).2.2.2.2.1)
      (fun l l' hl => hW _ (hmem l) _ (hmem l') fun h => hl (hinj h)) (fun l => (hg1 _ (hmem l)).2.2.2.2.2)
      (by
        rw [hlen]
        have : b * m ≤ b * B.card := Nat.mul_le_mul_left b (by omega)
        omega) hy hyc
    have h6 : fixAvg B (fun ν => (siteShift ν R * y).trace.re) =
        fixAvg B fun ν => ((List.ofFn fun l => siteShift ν (g (e l))).prod * y).trace.re :=
      fixAvg_congr fun ν _ => by rw [h3 ν]
    have h9 : x ^ (B \ bad ω).toList.length = x ^ m := by rw [hlen]
    rw [h6]
    rw [h9] at h4
    have hxm : 0 < x ^ m := pow_pos hx0 m
    have h7 : x ^ B.card ≤ x ^ m := pow_le_pow_of_le_one hx0.le (by linarith only [hx1]) (by omega)
    have h8 : x ^ m * y.trace.re + 2 * (x ^ B.card * g₀) * (1 - x ^ m) ≤ 3 * x ^ m * g₀ := by
      have a1 := mul_le_mul_of_nonneg_left hy1 hxm.le
      have a2 := mul_le_mul_of_nonneg_right h7 hg.le
      have a3 : 0 ≤ x ^ B.card * g₀ * x ^ m := mul_nonneg hθ.le hxm.le
      linarith only [a1, a2, a3]
    refine (mul_le_mul_of_nonneg_left (h4.trans h8) hQm.le).trans (le_of_eq ?_)
    rw [← hmB, pow_add, inv_pow, hX₀, mul_pow, mul_pow]
    have hb0 : Q ^ (bad ω).card * x ^ (bad ω).card ≠ 0 := (mul_pos (pow_pos hQ0 _) (pow_pos hx0 _)).ne'
    field_simp
  calc ∑ ω, L.wt ω * fixAvg B (fun ν => (backOp L (L.shift ν ω) B E * (backOp L (L.shift ν ω) B E)ᴴ * y).trace.re)
      ≤ ∑ ω, L.wt ω * (3 * X₀ ^ B.card * g₀ * X₀⁻¹ ^ (bad ω).card) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (key ω) (L.wt_nonneg ω)
    _ = 3 * X₀ ^ B.card * g₀ * ∑ ω, L.wt ω * X₀⁻¹ ^ (bad ω).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ 3 * X₀ ^ B.card * g₀ * 2 ^ B.card :=
        mul_le_mul_of_nonneg_left hmean (mul_nonneg (mul_nonneg (by norm_num) (pow_pos hX₀0 _).le) hg.le)
    _ = 3 * (2 * X₀) ^ B.card * g₀ := by
        rw [mul_pow]
        ring

/-- **The components of the output of a smooth operator.** -/
theorem compNorm_ch_le (hq : 1 ≤ q) {L : SiteLaw n} {B : Finset (Fin n)} {b M : ℕ} {κ x z Λ : ℝ} (hκ : 0 < κ)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hκx : Real.exp 1 * κ ≤ x / 2)
    (h : ConeLaw L q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * x)⁻¹) (hΛ : 0 < Λ) (hM : 1 ≤ M)
    (hcM : (Real.log Λ + B.card * Real.log (1 / x)) / M ≤ x / 2) (hn : b * M + B.card + b * B.card ≤ n)
    (hz : (q : ℝ) ^ (2 * (p + p')) * √(2 * x) ≤ z) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) {π : Equiv.Perm (Fin (p + p'))} (hπ : IsThrough p p' π) :
    compNorm π B (pT (L.ch q p p' α Y)) ≤ 2 * z ^ B.card * refNorm (pT (mixRef n q p p' G)) := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hD0 : (0 : ℝ) < Fintype.card (PReg n q p p' × Unit) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (p + p') := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact pow_pos hq0 _
  have hQ2 : (q : ℝ) ^ (2 * (p + p')) = Q ^ 2 := by rw [hQ, ← pow_mul, mul_comm]
  have hX0 : 0 ≤ 3 * (2 * ((q : ℝ) ^ (2 * (p + p')) * x)) ^ B.card := by positivity
  obtain ⟨R, hR, hRe, h1⟩ := exists_through (n := n) hq hπ
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 * (2 * ((q : ℝ) ^ (2 * (p + p')) * x)) ^ B.card := ⟨_, rfl⟩
  rw [← hC] at hX0
  have h2 := h1 α B (L.ch q p p' α Y) (mixRef n q p p' G) (√C) (Real.sqrt_nonneg C) fun E hE _ => by
    rw [Real.sq_sqrt hX0, traceOut_mixRef hq, traceOut_mul_ch]
    obtain ⟨A, hA⟩ : ∃ A : L.Idx → SecOp n q p p' Unit, ∀ ω, A ω =
      chanList p p' Unit (L.gates ω).reverse (siteProd B E * R) := ⟨_, fun _ => rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : SecOp n q p p' Unit, N = ∑ ω, L.wt ω • A ω := ⟨_, rfl⟩
    have e0 : ∑ ω, L.wt ω • chanList p p' Unit (L.gates ω).reverse (siteProd B E * R) = N := by
      rw [hN]
      exact Finset.sum_congr rfl fun ω _ => by rw [hA]
    rw [e0]
    have e2 : ∀ ω, A ω * (A ω)ᴴ = backOp L ω B E * (backOp L ω B E)ᴴ := by
      intro ω
      rw [hA, chanList_mul_fixed hRe, conjTranspose_mul]
      unfold backOp
      obtain ⟨F, hF⟩ : ∃ F : SecOp n q p p' Unit, F = chanList p p' Unit (L.gates ω).reverse (siteProd B E) := ⟨_, rfl⟩
      rw [← hF]
      calc F * R * (Rᴴ * Fᴴ) = F * (R * Rᴴ) * Fᴴ := by simp only [Matrix.mul_assoc]
        _ = F * Fᴴ := by rw [hR, Matrix.mul_one]
    have h3 : hsN (traceOut (((Ops.dropU N * (Ops.dropU N)ᴴ) ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ≤ C ^ 2 * hsN G := by
      refine hsN_traceOut_le_of_refQuad (posSemidef_self_mul_conjTranspose _) hY.pos hY.ref_pos hX0 fun v => ?_
      obtain ⟨a1, a2, a3⟩ := hY.quad v
      have hcM' : (Real.log (Λ / Fintype.card (PReg n q p p' × Unit) * Fintype.card (PReg n q p p' × Unit)) +
          B.card * Real.log (1 / x)) / M ≤ x / 2 := by
        rw [div_mul_cancel₀ _ hD0.ne']
        exact hcM
      have h4 := h.tester_le hq hκ hx0 hx1 hκx (div_pos hΛ hD0) hM hcM' hn hE a1 a2 a3
      have h5 := (re_trace_wavg_sq_le L.wt_nonneg L.wt_sum A a1).trans_eq
        (Finset.sum_congr rfl fun ω _ => by rw [e2 ω])
      have h6 := h5.trans h4
      rw [← hN, ← hC, ← trace_dropU, Ops.dropU_mul, Ops.dropU_mul, Ops.dropU_kronOne, ← Ops.dropU_conjTranspose] at h6
      exact h6
    have h0 := hsN_nonneg G
    have hYG : hsN (traceOut Y) ≤ hsN G := by
      have h7 := hsN_le_of_posSemidef_sub (c := 1) (posSemidef_traceOut hY.pos) hY.ref_pos zero_le_one
        (by rw [one_smul]; exact hY.traceOut_le)
      rwa [one_pow, one_mul] at h7
    have h8 : hsN (traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ^ 2 ≤ (C * hsN G) ^ 2 := by
      refine (hsN_traceOut_mul_sq_le_left (Ops.dropU N) hY.pos).trans ?_
      refine (mul_le_mul h3 hYG (hsN_nonneg _) (mul_nonneg (sq_nonneg C) h0)).trans (le_of_eq ?_)
      ring
    exact (abs_le_of_sq_le_sq' h8 (mul_nonneg hX0 h0)).2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg _))
  have e1 : √C = √3 * (√(2 * x) * Q) ^ B.card := by
    rw [hC, hQ2, Real.sqrt_mul (by norm_num)]
    congr 1
    have e3 : (2 * (Q ^ 2 * x)) ^ B.card = ((√(2 * x) * Q) ^ B.card) ^ 2 := by
      have e4 : (√(2 * x) * Q) ^ 2 = 2 * (Q ^ 2 * x) := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [hx0])]
        ring
      rw [← pow_mul, mul_comm B.card 2, pow_mul, e4]
    rw [e3, Real.sqrt_sq (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hQ0.le) _)]
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h4 : (Q ^ 2 * √(2 * x)) ^ B.card ≤ z ^ B.card :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg Q) (Real.sqrt_nonneg _)) (by rw [← hQ2]; exact hz) _
  have h5 : (q : ℝ) ^ ((p + p') * B.card) * (√3 * (√(2 * x) * Q) ^ B.card) = √3 * (Q ^ 2 * √(2 * x)) ^ B.card := by
    rw [pow_mul, ← hQ]
    have e2 : Q ^ 2 * √(2 * x) = Q * (√(2 * x) * Q) := by ring
    rw [e2, mul_pow Q]
    ring
  rw [e1, h5]
  exact mul_le_mul h3 h4 (pow_nonneg (mul_nonneg (sq_nonneg Q) (Real.sqrt_nonneg _)) _) zero_le_two

end StrongKDesign.UnifAdd

end
