import Misc.Designs.Sharpenings.MatchingStrongAdditive.PartialTranspose
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Pattern
import Misc.Designs.Sharpenings.MatchingsHoles.Tail

/-!
# Bell weights of a typical state after a constant number of layers

Let `P_s` be the weight of the maximally entangled state of a pair on `s` sites. For a typical state that is invariant under
relabelling, `P_s ≤ (1 - δ)^s` up to `O(s²/n)`. One layer replaces a bound `y^s` by `((1 + q² y²)/(q² + 1))^s`, up to `s²/n`.
This map has the fixed points `1/q²` and `1`, and it moves every `y < 1` to `1/q²`. So after a constant number of layers `P_s`
is close to the value `q^(-2s)` of the maximally mixed state. Further gates keep this, because `q^(-2|S|)` is a martingale for
the backward evolution of `S`.

## Main result

* **`exists_bellCap`**: the hypothesis on the Bell weights in the entropy decay, with a number of layers that does not depend
  on `n`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-- The bound after one layer. -/
def capStep (q : ℕ) (y : ℝ) : ℝ := (1 + (q : ℝ) ^ 2 * y ^ 2) / ((q : ℝ) ^ 2 + 1)

theorem capStep_nonneg (q : ℕ) (y : ℝ) : 0 ≤ capStep q y := by
  unfold capStep
  positivity

theorem capStep_le_one (q : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : capStep q y ≤ 1 := by
  have h1 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have h2 : y ^ 2 ≤ 1 := pow_le_one₀ hy hy1
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (q : ℝ))
  unfold capStep
  rw [div_le_iff₀ h1]
  linarith only [h3]

theorem capStep_iterate_mem (q : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (a : ℕ) :
    0 ≤ (capStep q)^[a] y ∧ (capStep q)^[a] y ≤ 1 := by
  induction a with
  | zero => exact ⟨hy, hy1⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨capStep_nonneg q _, capStep_le_one q ih.1 ih.2⟩

theorem tendsto_capStep {q : ℕ} (hq : 2 ≤ q) {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    Filter.Tendsto (fun a : ℕ => (capStep q)^[a] y) Filter.atTop (nhds (1 / (q : ℝ) ^ 2)) := by
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [h]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hf : ∀ z, capStep q z = (1 + Q * z ^ 2) / (Q + 1) := fun z => by
    rw [hQ]
    rfl
  rw [← hQ] at hq2 ⊢
  have hQ0 : 0 < Q := by linarith only [hq2]
  have hQ1 : 0 < Q + 1 := by linarith only [hq2]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max y (1 / Q) := ⟨_, rfl⟩
  have hu1 : 1 / Q < 1 := by
    rw [div_lt_one hQ0]
    linarith only [hq2]
  have hM1 : M < 1 := by
    rw [hM]
    exact max_lt hy1 hu1
  have hMy : y ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hMu : 1 / Q ≤ M := by
    rw [hM]
    exact le_max_right _ _
  have hM0 : 0 ≤ M := hy.trans hMy
  rw [div_le_iff₀ hQ0] at hMu
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (Q * M + 1) / (Q + 1) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (add_nonneg (mul_nonneg hQ0.le hM0) zero_le_one) hQ1.le
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hQ1]
    have h := mul_lt_mul_of_pos_left hM1 hQ0
    linarith only [h]
  have hsub : ∀ z, capStep q z - 1 / Q = (Q * z + 1) / (Q + 1) * (z - 1 / Q) := by
    intro z
    have h1 : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ0.ne'
    have h2 : (Q + 1)⁻¹ * (Q + 1) = 1 := inv_mul_cancel₀ hQ1.ne'
    rw [hf, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination ((Q + 1)⁻¹ * z - (Q + 1)⁻¹) * h1 + Q⁻¹ * h2
  have step : ∀ z, 0 ≤ z → z ≤ M → 0 ≤ capStep q z ∧ capStep q z ≤ M ∧
      |capStep q z - 1 / Q| ≤ ρ * |z - 1 / Q| := by
    intro z h1 h2
    have h7 : 0 ≤ (Q * z + 1) / (Q + 1) := div_nonneg (add_nonneg (mul_nonneg hQ0.le h1) zero_le_one) hQ1.le
    refine ⟨capStep_nonneg q z, ?_, ?_⟩
    · rw [hf, div_le_iff₀ hQ1]
      have h4 : z ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h1 h2 2
      have h5 := mul_le_mul_of_nonneg_left h4 hQ0.le
      have h6 : 0 ≤ (M * Q - 1) * (1 - M) := mul_nonneg (by linarith only [hMu]) (by linarith only [hM1])
      nlinarith only [h5, h6]
    · rw [hsub, abs_mul, abs_of_nonneg h7]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [hρ]
      refine div_le_div_of_nonneg_right ?_ hQ1.le
      have h := mul_le_mul_of_nonneg_left h2 hQ0.le
      linarith only [h]
  have key : ∀ a : ℕ, 0 ≤ (capStep q)^[a] y ∧ (capStep q)^[a] y ≤ M ∧
      |(capStep q)^[a] y - 1 / Q| ≤ ρ ^ a * |y - 1 / Q| := by
    intro a
    induction a with
    | zero =>
      have h : |y - 1 / Q| ≤ ρ ^ 0 * |y - 1 / Q| := le_of_eq (by rw [pow_zero, one_mul])
      exact ⟨hy, hMy, h⟩
    | succ a ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨g1, g2, g3⟩ := step _ h1 h2
      rw [Function.iterate_succ_apply']
      refine ⟨g1, g2, g3.trans ((mul_le_mul_of_nonneg_left h3 hρ0).trans (le_of_eq ?_))⟩
      rw [pow_succ]
      ring
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |y - 1 / Q|
  rw [zero_mul] at h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h)
  rw [Real.dist_eq]
  exact (key a).2.2

/-- Powers of two nearby numbers in `[0, 1]`. -/
theorem pow_le_pow_add_mul {y u d : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hd : 0 ≤ d)
    (h : y ≤ u + d) (k : ℕ) : y ^ k ≤ u ^ k + k * d := by
  induction k with
  | zero => exact le_of_eq (by simp)
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg hu k)
    have h3 := mul_le_mul_of_nonneg_left hy1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd)
    have h4 := mul_le_mul_of_nonneg_right (pow_le_one₀ hu hu1 : u ^ k ≤ 1) hd
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [h1, h2, h3, h4]

/-- A ratio of binomial coefficients, without division. -/
theorem choose_mul_pow_le_choose {m n : ℕ} (h : m ≤ n) (s : ℕ) : m.choose s * n ^ s ≤ n.choose s * m ^ s := by
  induction s with
  | zero => exact le_of_eq (by simp)
  | succ s ih =>
    have h1 := Nat.choose_succ_right_eq m s
    have h2 := Nat.choose_succ_right_eq n s
    have h3 : (m - s) * n ≤ (n - s) * m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s h) _
    refine le_of_mul_le_mul_right ?_ (Nat.succ_pos s)
    calc m.choose (s + 1) * n ^ (s + 1) * (s + 1) = m.choose (s + 1) * (s + 1) * (n ^ s * n) := by ring
      _ = m.choose s * n ^ s * ((m - s) * n) := by
        rw [h1]
        ring
      _ ≤ n.choose s * m ^ s * ((n - s) * m) := Nat.mul_le_mul ih h3
      _ = n.choose (s + 1) * (s + 1) * (m ^ s * m) := by
        rw [h2]
        ring
      _ = n.choose (s + 1) * m ^ (s + 1) * (s + 1) := by ring

variable {n q r r' : ℕ}

/-! ## The start -/

/-- A set of more than `δ n` sites rarely misses the image of `S` under a random permutation. -/
theorem sum_disjoint_map_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {V : Finset (Fin n)} (hV : δ * n < (V.card : ℝ))
    (S : Finset (Fin n)) : ∑ ν : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ *
      (if Disjoint V (S.map ν.toEmbedding) then (1 : ℝ) else 0) ≤ (1 - δ) ^ S.card := by
  have h1 : ∑ ν : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ *
      (if Disjoint V (S.map ν.toEmbedding) then (1 : ℝ) else 0) =
        ((Vᶜ).card.choose S.card : ℝ) / (n.choose S.card : ℝ) := by
    rw [← SharpLower.permAvg_subset S (Vᶜ)]
    unfold permAvg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => congrArg (fun w : ℝ => (n.factorial : ℝ)⁻¹ * w) (if_congr ?_ rfl rfl)
    rw [Finset.disjoint_right]
    constructor
    · intro h x hx
      exact Finset.mem_compl.2 (h (Finset.mem_map_of_mem ν.toEmbedding hx))
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      exact Finset.mem_compl.1 (h x hx)
  have hc := cast_card_compl V
  have hm : (Vᶜ).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hVn : (V.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ V).trans_eq (Fintype.card_fin n)
  have hn : (0 : ℝ) < n := by
    have h := mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h, hV, hVn]
  have h3 : ((Vᶜ).card.choose S.card : ℝ) * (n : ℝ) ^ S.card ≤ (n.choose S.card : ℝ) * ((Vᶜ).card : ℝ) ^ S.card := by
    exact_mod_cast choose_mul_pow_le_choose hm S.card
  have h4 : ((Vᶜ).card : ℝ) ^ S.card ≤ ((1 - δ) * n) ^ S.card :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [hc]; linarith only [hV]) S.card
  rw [h1]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hδ1) _) ?_
  refine le_of_mul_le_mul_right ?_ (pow_pos hn S.card)
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (le_of_eq ?_))
  rw [mul_pow]
  ring

/-- The weights of an invariant operator do not depend on the positions of the sites. -/
theorem re_trace_latPair_map {y : SecOp n q (r + 1) (r' + 1) Unit} (hinv : SiteInv y) (ν : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair Unit (S.map ν.toEmbedding) i j * y).trace.re = (latPair Unit S i j * y).trace.re := by
  have h := trace_siteShift ν (latPair (q := q) Unit S i j * y)
  rw [siteShift_mul, siteShift_latPair, hinv ν] at h
  exact congrArg Complex.re h

/-- The start: for an invariant typical state the pattern has more than `δ n` sites at random positions. -/
theorem re_trace_latPair_le_pow (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {y : SecOp n q (r + 1) (r' + 1) Unit}
    (hy : y.PosSemidef) (hinv : SiteInv y) (hT : Typ (δ * n) y) (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair Unit S i j * y).trace.re ≤ (1 - δ) ^ S.card * y.trace.re := by
  have h2 : patOp (q := q) Unit i j (fun V => ∑ ν ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (n.factorial : ℝ)⁻¹ *
      (if Disjoint V (S.map ν.toEmbedding) then (1 : ℝ) else 0)) =
        ∑ ν : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ • latPair Unit (S.map ν.toEmbedding) i j :=
    (patOp_sum_mul i j (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun _ => (n.factorial : ℝ)⁻¹)
      fun ν V => if Disjoint V (S.map ν.toEmbedding) then (1 : ℝ) else 0).trans
      (Finset.sum_congr rfl fun ν _ => congrArg
        (fun M : SecOp n q (r + 1) (r' + 1) Unit => (n.factorial : ℝ)⁻¹ • M) (patOp_disjoint i j (S.map ν.toEmbedding)))
  have h3 : ((∑ ν : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ • latPair (q := q) Unit (S.map ν.toEmbedding) i j) *
      y).trace.re = (latPair Unit S i j * y).trace.re := by
    have h4 : ∀ ν ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ((((n.factorial : ℝ)⁻¹ • latPair (q := q) Unit (S.map ν.toEmbedding) i j) * y).trace).re =
          (n.factorial : ℝ)⁻¹ * (latPair Unit S i j * y).trace.re := by
      intro ν _
      rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, re_trace_latPair_map hinv ν]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  rw [← h3, ← h2]
  exact re_trace_patOp_mul_le i j hq (fun V hV => sum_disjoint_map_le hδ hδ1 hV S) hy hT

/-! ## One gate -/

theorem re_trace_latPair_mul_gateCE (e : Edge n) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (Z : SecOp n q (r + 1) (r' + 1) Unit) : (latPair Unit A i j * gateCE (r + 1) (r' + 1) Unit e Z).trace.re =
      (gateCE (q := q) (r + 1) (r' + 1) Unit e (latPair Unit A i j) * Z).trace.re :=
  congrArg Complex.re ((isCondExp_gateCE (r + 1) (r' + 1) Unit e).trace_mul _ _).symm

/-- A gate that does not separate `A` keeps the weight of `A`. -/
theorem re_trace_latPair_gate_same (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (h : e.1.1 ∈ A ↔ e.1.2 ∈ A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (Z : SecOp n q (r + 1) (r' + 1) Unit) :
    (latPair Unit A i j * gateCE (r + 1) (r' + 1) Unit e Z).trace.re = (latPair Unit A i j * Z).trace.re := by
  rw [re_trace_latPair_mul_gateCE]
  by_cases hx : e.1.1 ∈ A
  · rw [gateCE_latPair_of_subset Unit hq e hx (h.1 hx) i j]
  · rw [gateCE_latPair_of_not_mem Unit (by omega : 1 ≤ q) e hx (fun hy => hx (h.2 hy)) i j]

/-- A gate that separates `A` mixes the weight of a set with one site less and the weight of a set with one site more. -/
theorem re_trace_latPair_gate_cross (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (h : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A))
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (Z : SecOp n q (r + 1) (r' + 1) Unit) :
    ∃ Am Ap : Finset (Fin n), Am.card + 1 = A.card ∧ Ap.card = A.card + 1 ∧
      (∀ z, z ≠ e.1.1 → z ≠ e.1.2 → ((z ∈ Am ↔ z ∈ A) ∧ (z ∈ Ap ↔ z ∈ A))) ∧
      (latPair Unit A i j * gateCE (r + 1) (r' + 1) Unit e Z).trace.re =
        ((q : ℝ) ^ 2 + 1)⁻¹ * (latPair Unit Am i j * Z).trace.re +
          (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (latPair Unit Ap i j * Z).trace.re := by
  have key : ∀ Am Ap : Finset (Fin n), gateCE (q := q) (r + 1) (r' + 1) Unit e (latPair Unit A i j) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • latPair Unit Am i j + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • latPair Unit Ap i j →
      (latPair Unit A i j * gateCE (r + 1) (r' + 1) Unit e Z).trace.re =
        ((q : ℝ) ^ 2 + 1)⁻¹ * (latPair Unit Am i j * Z).trace.re +
          (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (latPair Unit Ap i j * Z).trace.re := by
    intro Am Ap he
    have c1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have c2 : (q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [re_trace_latPair_mul_gateCE, he, c1, c2]
    exact win_re_trace_combo _ _ _ _ _
  by_cases hx : e.1.1 ∈ A
  · have hy : e.1.2 ∉ A := fun hy => h ⟨fun _ => hy, fun _ => hx⟩
    refine ⟨A.erase e.1.1, insert e.1.2 A, Finset.card_erase_add_one hx, Finset.card_insert_of_notMem hy,
      fun z h1 h2 => ⟨?_, ?_⟩, key _ _ (gateCE_latPair_cross Unit hq e hx hy i j)⟩
    · rw [Finset.mem_erase]
      exact ⟨fun hz => hz.2, fun hz => ⟨h1, hz⟩⟩
    · rw [Finset.mem_insert]
      exact ⟨fun hz => hz.resolve_left h2, fun hz => Or.inr hz⟩
  · have hy : e.1.2 ∈ A := by
      by_contra hy
      exact h ⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩
    refine ⟨A.erase e.1.2, insert e.1.1 A, Finset.card_erase_add_one hy, Finset.card_insert_of_notMem hx,
      fun z h1 h2 => ⟨?_, ?_⟩, key _ _ (gateCE_latPair_cross' Unit hq e hy hx i j)⟩
    · rw [Finset.mem_erase]
      exact ⟨fun hz => hz.2, fun hz => ⟨h2, hz⟩⟩
    · rw [Finset.mem_insert]
      exact ⟨fun hz => hz.resolve_left h1, fun hz => Or.inr hz⟩

/-! ## One layer -/

/-- Gates that do not touch `e` do not see a change of the set at the sites of `e`. -/
theorem meetCount_congr_off {e : Edge n} {l : List (Edge n)} (hl : ∀ f ∈ l, ¬ Touches e f) {A A' : Finset (Fin n)}
    (h : ∀ z, z ≠ e.1.1 → z ≠ e.1.2 → (z ∈ A' ↔ z ∈ A)) : meetCount A' l = meetCount A l := by
  unfold meetCount
  refine List.countP_congr fun f hf => ?_
  obtain ⟨h1, h2, h3, h4⟩ := not_touches_iff.1 (hl f hf)
  simp only [h f.1.1 h1.symm h3.symm, h f.1.2 h2.symm h4.symm]

/-- A list of disjoint gates. No gate has both sites in `S`; `c` gates have one site in `S`, and `m` sites of `S` are not
touched. -/
theorem re_trace_latPair_disjoint_gates_le (hq : 2 ≤ q) {y : SecOp n q (r + 1) (r' + 1) Unit} (i : Fin (r + 1))
    (j : Fin (r' + 1)) {x e T : ℝ} {N : ℕ}
    (h : ∀ S : Finset (Fin n), S.card ≤ N → (latPair Unit S i j * y).trace.re ≤ (x ^ S.card + e) * T)
    (l : List (Edge n)) : l.Pairwise (fun e f => ¬ Touches e f) → ∀ (S : Finset (Fin n)) (m : ℕ),
      S.card = m + meetCount S l → (∀ f ∈ l, ¬ (f.1.1 ∈ S ∧ f.1.2 ∈ S)) → S.card + meetCount S l ≤ N →
      (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l y).trace.re ≤
        (capStep q x ^ meetCount S l * x ^ m + e) * T := by
  induction l with
  | nil =>
    intro _ S m hS _ hN
    have h0 : meetCount S ([] : List (Edge n)) = 0 := by
      unfold meetCount
      exact List.countP_nil
    rw [h0, add_zero] at hS hN
    rw [h0, pow_zero, one_mul, ← hS]
    exact h S hN
  | cons f l ih =>
    intro hl S m hS hin hN
    obtain ⟨hf, hl'⟩ := List.pairwise_cons.1 hl
    have hc : chanList (r + 1) (r' + 1) Unit (f :: l) y =
        gateCE (r + 1) (r' + 1) Unit f (chanList (r + 1) (r' + 1) Unit l y) := by
      rw [chanList_cons]
      exact gateCE_comm_chanList (r + 1) (r' + 1) Unit hf y
    have hin' : ∀ g ∈ l, ¬ (g.1.1 ∈ S ∧ g.1.2 ∈ S) := fun g hg => hin g (List.mem_cons_of_mem _ hg)
    rw [hc]
    by_cases hm : f.1.1 ∈ S ↔ f.1.2 ∈ S
    · have hx' : f.1.1 ∉ S := fun h' => hin f List.mem_cons_self ⟨h', hm.1 h'⟩
      have hy' : f.1.2 ∉ S := fun h' => hx' (hm.2 h')
      have hk : meetCount S (f :: l) = meetCount S l := by
        unfold meetCount
        exact List.countP_cons_of_neg (by simp [hx', hy'])
      rw [hk] at hS hN
      rw [re_trace_latPair_gate_same hq f hm, hk]
      exact ih hl' S m hS hin' hN
    · obtain ⟨Am, Ap, ham, hap, hmem, hv⟩ :=
        re_trace_latPair_gate_cross hq f hm i j (chanList (r + 1) (r' + 1) Unit l y)
      have hor : f.1.1 ∈ S ∨ f.1.2 ∈ S := by
        by_contra h'
        rw [not_or] at h'
        exact hm ⟨fun h1 => absurd h1 h'.1, fun h1 => absurd h1 h'.2⟩
      have hk : meetCount S (f :: l) = meetCount S l + 1 := by
        unfold meetCount
        exact List.countP_cons_of_pos (by simpa using hor)
      have h1 : meetCount Am l = meetCount S l := meetCount_congr_off hf fun z a b => (hmem z a b).1
      have h2 : meetCount Ap l = meetCount S l := meetCount_congr_off hf fun z a b => (hmem z a b).2
      have hoff : ∀ g ∈ l, (g.1.1 ≠ f.1.1 ∧ g.1.1 ≠ f.1.2) ∧ (g.1.2 ≠ f.1.1 ∧ g.1.2 ≠ f.1.2) := by
        intro g hg
        obtain ⟨g1, g2, g3, g4⟩ := not_touches_iff.1 (hf g hg)
        exact ⟨⟨g1.symm, g3.symm⟩, ⟨g2.symm, g4.symm⟩⟩
      have hinm : ∀ g ∈ l, ¬ (g.1.1 ∈ Am ∧ g.1.2 ∈ Am) := by
        intro g hg hh
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hoff g hg
        exact hin' g hg ⟨(hmem _ a1 a2).1.1 hh.1, (hmem _ b1 b2).1.1 hh.2⟩
      have hinp : ∀ g ∈ l, ¬ (g.1.1 ∈ Ap ∧ g.1.2 ∈ Ap) := by
        intro g hg hh
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hoff g hg
        exact hin' g hg ⟨(hmem _ a1 a2).2.1 hh.1, (hmem _ b1 b2).2.1 hh.2⟩
      rw [hk] at hS hN
      have b1 := ih hl' Am m (by rw [h1]; omega) hinm (by rw [h1]; omega)
      have b2 := ih hl' Ap (m + 2) (by rw [h2]; omega) hinp (by rw [h2]; omega)
      rw [h1] at b1
      rw [h2] at b2
      have q0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
      have c1 := mul_le_mul_of_nonneg_left b1 (inv_nonneg.2 q0.le)
      have c2 := mul_le_mul_of_nonneg_left b2 (div_nonneg (sq_nonneg (q : ℝ)) q0.le)
      have ht : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ q0.ne'
      have hK : capStep q x = (1 + (q : ℝ) ^ 2 * x ^ 2) * ((q : ℝ) ^ 2 + 1)⁻¹ := by
        unfold capStep
        rw [div_eq_mul_inv]
      rw [hv, hk]
      refine (add_le_add c1 c2).trans (le_of_eq ?_)
      rw [div_eq_mul_inv, pow_succ (capStep q x), pow_add x m 2]
      linear_combination (-(capStep q x ^ meetCount S l * x ^ m * T)) * hK + e * T * ht

/-- **One layer.** -/
theorem re_trace_latPair_layerAvg_le (hq : 2 ≤ q) (h2 : 2 ≤ n) (hn : Even n) {y : SecOp n q (r + 1) (r' + 1) Unit}
    (hy : y.PosSemidef) (i : Fin (r + 1)) (j : Fin (r' + 1)) {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    {s : ℕ} (h : ∀ S : Finset (Fin n), S.card ≤ 2 * s → (latPair Unit S i j * y).trace.re ≤ (x ^ S.card + e) * y.trace.re)
    (S : Finset (Fin n)) (hS : S.card = s) :
    (latPair Unit S i j * layerAvg (r + 1) (r' + 1) Unit y).trace.re ≤
      (capStep q x ^ s + e + (s : ℝ) ^ 2 / n) * y.trace.re := by
  have _ := hx
  have hq1 : 1 ≤ q := by omega
  have hT0 : 0 ≤ y.trace.re := (Complex.le_def.1 hy.trace_nonneg).1
  have hK0 : 0 ≤ capStep q x ^ s := pow_nonneg (capStep_nonneg q x) s
  have hlin : (latPair Unit S i j * layerAvg (r + 1) (r' + 1) Unit y).trace.re =
      permAvg n fun σ => (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit (matchLayer σ) y).trace.re := by
    have h1 := matchOut_succ (n := n) (r + 1) (r' + 1) Unit 0 y
    rw [matchOut_zero] at h1
    rw [← h1]
    exact (re_trace_mul_matchOut (r + 1) (r' + 1) Unit (0 + 1) (latPair Unit S i j) y).trans
      (matchAvg_one fun l => (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l y).trace.re)
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit (matchLayer σ) y).trace.re ≤
        (capStep q x ^ s + e) * y.trace.re + y.trace.re * (insideCount S σ : ℝ) := by
    intro σ
    by_cases h0 : insideCount S σ = 0
    · have h0' := h0
      unfold insideCount at h0'
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0'
      have hin : ∀ f ∈ matchLayer σ, ¬ (f.1.1 ∈ S ∧ f.1.2 ∈ S) := by
        intro f hf
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
        exact h0' (Finset.mem_univ a)
      have hmc : meetCount S (matchLayer σ) = s := by
        have h1 := SharpLower.meetCount_eq hn σ S
        rw [← insideCount_cast, h0, Nat.cast_zero, sub_zero, hS] at h1
        exact_mod_cast h1
      have b := re_trace_latPair_disjoint_gates_le hq i j h (matchLayer σ) (pairwise_matchLayer σ) S 0
        (by rw [hmc, hS, zero_add]) hin (by rw [hmc, hS]; omega)
      rw [hmc, pow_zero, mul_one] at b
      rw [h0, Nat.cast_zero, mul_zero, add_zero]
      exact b
    · have h1 : (1 : ℝ) ≤ (insideCount S σ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have h2 := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair Unit hq1 S i j)
        (posSemidef_chanList (r + 1) (r' + 1) Unit (matchLayer σ) hy)
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, trace_chanList] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hT0
      have h4 := mul_nonneg (add_nonneg hK0 he) hT0
      linarith only [h2, h3, h4]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hr : (s : ℝ) * (s - 1) / (2 * ((n : ℝ) - 1)) ≤ (s : ℝ) ^ 2 / n := by
    rw [div_le_div_iff₀ (by linarith only [hn2]) hn0]
    have h1 := mul_nonneg (sq_nonneg (s : ℝ)) (sub_nonneg.2 hn2)
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hn0.le
    nlinarith only [h1, h3]
  have hav : permAvg n (fun σ => (capStep q x ^ s + e) * y.trace.re + y.trace.re * (insideCount S σ : ℝ)) =
      (capStep q x ^ s + e) * y.trace.re + y.trace.re * ((s : ℝ) * (s - 1) / (2 * ((n : ℝ) - 1))) :=
    (permAvg_add (fun _ => (capStep q x ^ s + e) * y.trace.re) fun σ => y.trace.re * (insideCount S σ : ℝ)).trans
      (by rw [permAvg_const, permAvg_const_mul, permAvg_insideCount hn h2, hS])
  rw [hlin]
  refine (permAvg_mono hσ).trans ?_
  rw [hav]
  have h5 := mul_le_mul_of_nonneg_left hr hT0
  calc (capStep q x ^ s + e) * y.trace.re + y.trace.re * ((s : ℝ) * (s - 1) / (2 * ((n : ℝ) - 1)))
      ≤ (capStep q x ^ s + e) * y.trace.re + y.trace.re * ((s : ℝ) ^ 2 / n) := add_le_add le_rfl h5
    _ = (capStep q x ^ s + e + (s : ℝ) ^ 2 / n) * y.trace.re := by ring

/-! ## Later gates -/

/-- `q^(-2|A|)` is preserved on average by a gate that separates `A`. -/
theorem bellU_eq_of_card (hq : 1 ≤ q) {Am Ap A : Finset (Fin n)} (ham : Am.card + 1 = A.card) (hap : Ap.card = A.card + 1) :
    ((q : ℝ) ^ 2 + 1)⁻¹ * bellU q Am + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellU q Ap = bellU q A := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have q0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hv : (q : ℝ)⁻¹ * q = 1 := inv_mul_cancel₀ hq0
  have ht : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ q0
  have key : ∀ a : ℝ, ((q : ℝ) ^ 2 + 1)⁻¹ * (a ^ 2)⁻¹ + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * ((a * q * q) ^ 2)⁻¹ =
      ((a * q) ^ 2)⁻¹ := by
    intro a
    have e1 : (a ^ 2)⁻¹ = a⁻¹ ^ 2 := (inv_pow a 2).symm
    have e2 : ((a * q * q) ^ 2)⁻¹ = (a⁻¹ * (q : ℝ)⁻¹ * (q : ℝ)⁻¹) ^ 2 := by rw [← inv_pow, mul_inv, mul_inv]
    have e3 : ((a * q) ^ 2)⁻¹ = (a⁻¹ * (q : ℝ)⁻¹) ^ 2 := by rw [← inv_pow, mul_inv]
    rw [e1, e2, e3, div_eq_mul_inv]
    generalize (q : ℝ)⁻¹ = v at hv ⊢
    generalize ((q : ℝ) ^ 2 + 1)⁻¹ = t at ht ⊢
    generalize a⁻¹ = w
    linear_combination (-(t * w ^ 2 * (1 - v ^ 2) * (v * q + 1))) * hv + w ^ 2 * v ^ 2 * ht
  unfold bellU
  rw [hap, ← ham, pow_succ (q : ℝ) (Am.card + 1), pow_succ (q : ℝ) Am.card]
  exact key _

/-- **Later gates keep the bound.** -/
theorem re_trace_latPair_chanList_le (hq : 2 ≤ q) {y : SecOp n q (r + 1) (r' + 1) Unit} (i : Fin (r + 1))
    (j : Fin (r' + 1)) {e : ℝ} (h : ∀ S : Finset (Fin n), (latPair Unit S i j * y).trace.re ≤ (bellU q S + e) * y.trace.re)
    (l : List (Edge n)) (S : Finset (Fin n)) :
    (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l y).trace.re ≤ (bellU q S + e) * y.trace.re := by
  induction l generalizing y with
  | nil => exact h S
  | cons f l ih =>
    have ht : (gateCE (r + 1) (r' + 1) Unit f y).trace = y.trace :=
      (isCondExp_gateCE (r + 1) (r' + 1) Unit f).trace y
    have h' : ∀ A : Finset (Fin n), (latPair Unit A i j * gateCE (r + 1) (r' + 1) Unit f y).trace.re ≤
        (bellU q A + e) * (gateCE (r + 1) (r' + 1) Unit f y).trace.re := by
      intro A
      rw [ht]
      by_cases hm : f.1.1 ∈ A ↔ f.1.2 ∈ A
      · rw [re_trace_latPair_gate_same hq f hm]
        exact h A
      · obtain ⟨Am, Ap, ham, hap, -, hv⟩ := re_trace_latPair_gate_cross hq f hm i j y
        have q0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
        have c1 := mul_le_mul_of_nonneg_left (h Am) (inv_nonneg.2 q0.le)
        have c2 := mul_le_mul_of_nonneg_left (h Ap) (div_nonneg (sq_nonneg (q : ℝ)) q0.le)
        have ht' : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ q0.ne'
        have hu := bellU_eq_of_card (by omega : 1 ≤ q) ham hap
        rw [hv]
        refine (add_le_add c1 c2).trans (le_of_eq ?_)
        rw [div_eq_mul_inv] at hu ⊢
        linear_combination y.trace.re * hu + e * y.trace.re * ht'
    have h2 := ih h'
    rw [ht] at h2
    exact h2

/-! ## Several layers -/

/-- The weights after `b` layers, from the start value `x ^ |S|`. -/
theorem re_trace_latPair_matchOut_le (hq : 2 ≤ q) (h2 : 2 ≤ n) (hn : Even n) {ρ : SecOp n q (r + 1) (r' + 1) Unit}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit)) (i : Fin (r + 1)) (j : Fin (r' + 1)) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (h0 : ∀ S : Finset (Fin n), (latPair Unit S i j * ρ).trace.re ≤ x ^ S.card) {N : ℕ} (b : ℕ) :
    ∀ M : ℕ, 2 ^ b * M ≤ N → ∀ S : Finset (Fin n), S.card ≤ M →
      (latPair Unit S i j * matchOut (r + 1) (r' + 1) Unit n b ρ).trace.re ≤
        (capStep q)^[b] x ^ S.card + b * ((N : ℝ) ^ 2 / n) := by
  induction b with
  | zero =>
    intro M _ S _
    rw [matchOut_zero, Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
    exact h0 S
  | succ b ih =>
    intro M hM S hS
    have hst := matchOut_mem_stateSet (r + 1) (r' + 1) Unit b hρ
    have hM2 : 2 ^ b * (2 * M) ≤ N := by
      have e : 2 ^ b * (2 * M) = 2 ^ (b + 1) * M := by ring
      rw [e]
      exact hM
    have he : (0 : ℝ) ≤ b * ((N : ℝ) ^ 2 / n) := by positivity
    have h := re_trace_latPair_layerAvg_le hq h2 hn hst.1 i j (capStep_iterate_mem q hx hx1 b).1 he (s := S.card)
      (fun A hA => by
        rw [hst.2, mul_one]
        exact ih (2 * M) hM2 A (hA.trans (Nat.mul_le_mul_left 2 hS))) S rfl
    rw [hst.2, mul_one] at h
    have h3 : (S.card : ℝ) ≤ N := by
      exact_mod_cast hS.trans ((Nat.le_mul_of_pos_left M (pow_pos two_pos (b + 1))).trans hM)
    have h4 : (S.card : ℝ) ^ 2 / n ≤ (N : ℝ) ^ 2 / n :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2) (Nat.cast_nonneg n)
    rw [matchOut_succ, Function.iterate_succ_apply', Nat.cast_succ]
    refine h.trans ?_
    linarith only [h4]

/-- The average over the first `a` layers of a weight after further gates. -/
theorem matchAvg_re_trace_append (a : ℕ) (l : List (Edge n)) (K X : SecOp n q (r + 1) (r' + 1) Unit) :
    matchAvg n a (fun W => (K * chanList (r + 1) (r' + 1) Unit (W ++ l) X).trace.re) =
      (K * chanList (r + 1) (r' + 1) Unit l (matchOut (r + 1) (r' + 1) Unit n a X)).trace.re := by
  simp only [chanList_append]
  rw [matchOut_apply, map_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
  unfold matchAvg
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.map_smul_of_tower, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem mixId_eq_mix {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) (ρ : Matrix ι ι ℂ) :
    Rqc.mixId s ρ = (1 - s) • ρ + s • Rqc.mixId 1 ρ := by
  unfold Rqc.mixId
  rw [sub_self, zero_smul, zero_add, smul_smul, mul_one_div]

/-- **The cap on the Bell weights** after a constant number `a` of layers. -/
theorem exists_bellCap {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {δ : ℝ} (hδ : 0 < δ) (L : ℕ) : ∃ (a n₀ : ℕ) (s₁ : ℝ), 0 < s₁ ∧
    ∀ (n : ℕ) (ρ : SecOp n q (r + 1) (r' + 1) Unit) (s : ℝ), n₀ ≤ n → Even n →
      ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) → SiteInv ρ → Typ (δ * n) ρ → 0 ≤ s → s ≤ s₁ →
      ∀ (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ L →
        matchAvg n a (fun W => (bellK Unit S * chanList (r + 1) (r' + 1) Unit (W ++ l) (Rqc.mixId s ρ)).trace.re) ≤
          3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [h]
  -- the constants
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact one_div_pos.2 (by linarith only [hq2])
  have hu4 : u ≤ 1 / 4 := by
    rw [hu]
    exact one_div_le_one_div_of_le (by norm_num) hq2
  have hu1 : u ≤ 1 := by linarith only [hu4]
  have hbu : ∀ {n : ℕ} (S : Finset (Fin n)), bellU q S = u ^ S.card := by
    intro n S
    unfold bellU
    rw [hu, one_div, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min δ 1 := ⟨_, rfl⟩
  have hd0 : 0 < δ' := by
    rw [hδ']
    exact lt_min hδ one_pos
  have hd1 : δ' ≤ 1 := by
    rw [hδ']
    exact min_le_right _ _
  have hdδ : δ' ≤ δ := by
    rw [hδ']
    exact min_le_left _ _
  have hy0 : 0 ≤ 1 - δ' := sub_nonneg.2 hd1
  have hy1 : 1 - δ' < 1 := by linarith only [hd0]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = u ^ L / 2 := ⟨_, rfl⟩
  have huL : 0 < u ^ L := pow_pos hu0 L
  have huL1 : u ^ L ≤ 1 := pow_le_one₀ hu0.le hu1
  have hξ0 : 0 < ξ := by linarith only [hξ, huL]
  have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ξ / 4 * ((L : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hdpos : 0 < d := by
    rw [hd]
    exact mul_pos (by linarith only [hξ0]) (inv_pos.2 hL0)
  have hLd : ((L : ℝ) + 1) * d = ξ / 4 := by
    rw [hd, mul_comm, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have hlim : 1 / (q : ℝ) ^ 2 < u + d := by
    rw [← hu]
    linarith only [hdpos]
  obtain ⟨a, ha⟩ := ((tendsto_capStep hq hy0 hy1).eventually_lt_const hlim).exists
  have hya := capStep_iterate_mem q hy0 hy1.le a
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ a * (L + 1) := ⟨_, rfl⟩
  refine ⟨a, max 2 ⌈4 * (a : ℝ) * (N : ℝ) ^ 2 / ξ⌉₊, ξ, hξ0, ?_⟩
  intro n ρ s hn0 hnE hρ hinv hT hs0 hs1 l S hS
  have h2 : 2 ≤ n := (le_max_left _ _).trans hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT' : Typ (δ' * n) ρ := hT.mono (mul_le_mul_of_nonneg_right hdδ (Nat.cast_nonneg n))
  have hstart : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)) (A : Finset (Fin n)),
      (latPair Unit A i j * ρ).trace.re ≤ (1 - δ') ^ A.card := by
    intro i j A
    have h := re_trace_latPair_le_pow hq1 hd0.le hd1 hρ.1 hinv hT' A i j
    rwa [hρ.2, mul_one] at h
  have herr : (a : ℝ) * ((N : ℝ) ^ 2 / n) ≤ ξ / 4 := by
    have h : 4 * (a : ℝ) * (N : ℝ) ^ 2 / ξ ≤ n :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn0))
    rw [div_le_iff₀ hξ0] at h
    rw [← mul_div_assoc, div_le_iff₀ hnR]
    linarith only [h]
  have hst := matchOut_mem_stateSet (r + 1) (r' + 1) Unit a hρ
  have hsmall : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)) (A : Finset (Fin n)), A.card ≤ L + 1 →
      (latPair Unit A i j * matchOut (r + 1) (r' + 1) Unit n a ρ).trace.re ≤ u ^ A.card + ξ / 2 := by
    intro i j A hA
    have h3 := re_trace_latPair_matchOut_le hq h2 hnE hρ i j hy0 hy1.le (hstart i j) (N := N) a (L + 1) hN.ge A hA
    have h4 := pow_le_pow_add_mul hya.1 hya.2 hu0.le hu1 hdpos.le ha.le A.card
    have h5 : (A.card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hA
    have h6 := mul_le_mul_of_nonneg_right h5 hdpos.le
    linarith only [h3, h4, h6, hLd, herr]
  -- the weights of all sets
  have hall : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)) (A : Finset (Fin n)),
      (latPair Unit A i j * matchOut (r + 1) (r' + 1) Unit n a ρ).trace.re ≤
        (bellU q A + ξ) * (matchOut (r + 1) (r' + 1) Unit n a ρ).trace.re := by
    intro i j A
    rw [hst.2, mul_one, hbu]
    by_cases hA : A.card ≤ L + 1
    · have h3 := hsmall i j A hA
      linarith only [h3, hξ0]
    · obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show L + 1 ≤ A.card by omega)
      have h3 := SweepColour.re_trace_latPair_mono hq1 A B i j hst.1
      rw [Finset.inter_eq_right.2 hBA] at h3
      have h4 := hsmall i j B hB.le
      rw [hB, pow_succ] at h4
      have h5 := mul_le_mul_of_nonneg_left hu4 huL.le
      have h6 : 0 ≤ u ^ A.card := pow_nonneg hu0.le _
      linarith only [h3, h4, h5, h6, hξ]
  have hτ : Rqc.mixId 1 ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) :=
    Rqc.mixId_mem_stateSet hρ one_pos le_rfl
  rw [matchAvg_re_trace_append]
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have hA1 := re_trace_latPair_chanList_le hq i j (hall i j) l S
  rw [hst.2, mul_one, hbu] at hA1
  have hA2 := re_trace_latPair_le_one hq1
    (mem_stateSet_chanList (r + 1) (r' + 1) Unit l (matchOut_mem_stateSet (r + 1) (r' + 1) Unit a hτ)) S i j
  have hlin : (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
      (matchOut (r + 1) (r' + 1) Unit n a (Rqc.mixId s ρ))).trace.re =
        (1 - s) * (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
          (matchOut (r + 1) (r' + 1) Unit n a ρ)).trace.re +
        s * (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
          (matchOut (r + 1) (r' + 1) Unit n a (Rqc.mixId 1 ρ))).trace.re := by
    rw [mixId_eq_mix s ρ, map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rw [hlin, hbu]
  have hs2 : 0 ≤ 1 - s := by linarith only [hs1, hξ, huL1]
  have huS : u ^ L ≤ u ^ S.card := pow_le_pow_of_le_one hu0.le hu1 hS
  have h7 := mul_le_mul_of_nonneg_left hA1 hs2
  have h8 := mul_le_mul_of_nonneg_left hA2 hs0
  have h9 := mul_nonneg hs0 (add_nonneg (pow_nonneg hu0.le S.card) hξ0.le)
  linarith only [h7, h8, h9, hs1, hξ, huS, huL]

end StrongKDesign.MatchAdd

end
