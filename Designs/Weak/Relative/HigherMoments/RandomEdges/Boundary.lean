import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Random gates: `C ((k + log n) / h + log (1/ε) / c)` gates

The proof of `RelRandomEdgeBoundary` (`Results/Weak/Relative/HigherMomentsBoundary.lean`).

## Main results

* `annK_succ_le_exp`: one random gate improves an exponential bound by the factor `exp (-a / 2000 · G)`, where `G` is
  the average number of blocks in conflict with the gate.
* `capGain_annChanW`: so it has the gain `h / (2 · 10⁹)`, if `h · cutCap k A ≤ cutW w A` for every nonempty proper set.
* `dropChan_annChanW`: the average over `s` random gates commutes with the removal of copies.
* `exists_hsN_annChanW_le`: the norm bound with the factor `1 + ε` for `n ≥ 4` sites.
* **`relRandomEdgeBoundary`**.

**Proof idea.** The average number of blocks of `P` in conflict with a gate is the sum of the cut weights of the blocks
(`sum_conflictBlocks_eq`), and by the hypothesis this is at least `h / 5` times `restCap m B P` (`mul_restCap_le_sum`).
So the recursion in the number of copies (`exists_start_of_gain`) applies with the potential `potPhi / 200000`. Then
`hsN_partCE_singlesP_le_of_start` gives the partition into single sites, and `hsN_annChanW_le_singles` treats the sites
that no gate has touched. For fewer than four sites `relRandomEdge` is used.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The gain of one gate -/

/-- One random gate improves an exponential bound in the potential by the factor `exp (-a / 2000 · G)`, where `G` is the
average number of blocks of the partition in conflict with the gate. -/
theorem annK_succ_le_exp (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ)
    {x y a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000)
    (hf : ∀ P, ValidP P → x * annK t α w Y s P + y ≤ Real.exp (b + a * potPhi P)) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    x * annK t α w Y (s + 1) P + y ≤
      Real.exp (b + a * potPhi P - a / 2000 * ∑ e, w e * (conflictBlocks P e).card) := by
  set V := annChanW t 0 α w s Y with hV
  have hK := (mergeRec_procK t α hq V).affine hx y
  have hg : ∀ e, x * procK t α V [e] P + y ≤ Real.exp (b + a * potPhi P - a / 1000 * (conflictBlocks P e).card) :=
    fun e => by
    refine window_claim hK ha ha' [] (fun P hP => hf P hP) [e] P hP _ fun A hA => ?_
    obtain ⟨hA, hc⟩ := Finset.mem_filter.1 hA
    obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    exact ⟨List.mem_toFinset.1 hA, Finset.nonempty_iff_ne_empty.2 hne, e, List.mem_singleton_self e, hc⟩
  have hs0 : 0 ≤ a / 1000 := by positivity
  have hs1 : a / 1000 ≤ 1 / 4 := by linarith only [ha']
  have hz : a / 2000 = a / 1000 / 2 := by ring
  rw [hz]
  generalize a / 1000 = z at *
  generalize b + a * potPhi P = X at *
  have hg' : ∀ e, x * procK t α V [e] P + y ≤ Real.exp X * (1 - z / 2 * (conflictBlocks P e).card) := fun e => by
    have h2 : ((conflictBlocks P e).card : ℝ) ≤ 2 := by exact_mod_cast card_conflictBlocks_le hP e
    have h0 : (0 : ℝ) ≤ (conflictBlocks P e).card := Nat.cast_nonneg _
    refine (hg e).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ((Rqc.exp_neg_le_one_sub_half (mul_nonneg hs0 h0) ?_).trans_eq (by ring))
      (Real.exp_pos X).le
    linarith [mul_le_mul hs1 h2 h0 (by norm_num)]
  calc x * annK t α w Y (s + 1) P + y ≤ x * ∑ e, w e * procK t α V [e] P + y :=
        add_le_add_left (mul_le_mul_of_nonneg_left (annK_succ_le t α hw0 hw1 Y s P) hx) y
    _ = ∑ e, w e * (x * procK t α V [e] P + y) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ e, w e * (Real.exp X * (1 - z / 2 * (conflictBlocks P e).card)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hg' e) (hw0 e)
    _ = Real.exp X * (∑ e, w e - z / 2 * ∑ e, w e * (conflictBlocks P e).card) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ Real.exp X * Real.exp (-(z / 2 * ∑ e, w e * (conflictBlocks P e).card)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos X).le
        rw [hw1]
        exact le_of_eq (by ring)
    _ = _ := by rw [← Real.exp_add, ← sub_eq_add_neg]

/-- The weight of the pairs with exactly one end in `A`, in the form of `IsCutBoundE`. -/
theorem cutW_eq_sum_ite (w : Edge n → ℝ) (A : Finset (Fin n)) :
    cutW w A = ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  unfold cutW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]

/-- **The gain of one random gate**: `h / (2 · 10⁹)` for the potential `potPhi / 200000`, if `h · cutCap k A` is at most
the weight of the pairs across `A` for every nonempty proper set `A`. -/
theorem capGain_annChanW (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) (s : ℕ) :
    CapGain (q := q) (capLen q k) (h / (2 * 10 ^ 9)) (fun P => 1 / 200000 * potPhi P)
      (fun t α _ _ => annChanW t 0 α w s) fun t α _ _ => annChanW t 0 α w (s + 1) := by
  intro t α _ _ Y _ b N hN hb P hP B hB hmax
  have h1 := annK_succ_le_exp t α hq hw0 hw1 Y s (x := N⁻¹) (y := 0) (a := 1 / 200000) (b := b)
    (inv_nonneg.2 hN.le) (by norm_num) le_rfl (fun P hP => by
      rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N]
      exact hb P hP) hP
  rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have h2 := mul_restCap_le_sum (f := cutW w) hq hk hh (fun A => Finset.sum_nonneg fun e _ => hw0 e) hcut hP hB hmax
  rw [sum_conflictBlocks_eq, ← Finset.sum_congr rfl fun A _ => cutW_eq_sum_ite w A]
  beta_reduce
  linarith only [h2]

/-! ## Removing copies -/

/-- Removing `h` copies commutes with the average over `s` random gates. -/
theorem dropCopies_annChanW (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (s : ℕ)
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (annChanW (h + t) 0 α w s Y) =
      annChanW t 0 ((Fin h → Reg n q) × α) w s (dropCopies h t α Y) := by
  induction s with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ s ih =>
    rw [annChanW_succ, annChanW_succ, ← ih, avgGateCEw_apply, avgGateCEw_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.map_smul, dropCopies_gateCE]

/-- The average over `s` random gates acts in the same way on every number of copies. -/
theorem dropChan_annChanW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (s : ℕ) :
    DropChan (n := n) (q := q) fun t α _ _ => annChanW t 0 α w s where
  pos := fun t α _ _ _ hY => posSemidef_annChanW t 0 α w hw0 s hY
  haar := fun t α _ _ Y => haarCE_annChanW t 0 α w hw1 s Y
  drop := fun h t α _ _ Y => dropCopies_annChanW h t α w s Y

/-! ## The number of gates -/

/-- If `T ≥ (A + B + 2) W` with `W ≥ 1 / 2`, then `T = a + b` with `a ≥ A W` and `b ≥ B W`. -/
theorem exists_split_half {A B W : ℝ} {T : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 1 / 2 ≤ W)
    (hT : (A + B + 2) * W ≤ T) : ∃ a b : ℕ, T = a + b ∧ A * W ≤ a ∧ B * W ≤ b := by
  have hW0 : 0 ≤ W := by linarith only [hW]
  have h1 : 0 ≤ A * W := mul_nonneg hA hW0
  have h5 : 0 ≤ B * W := mul_nonneg hB hW0
  have h2 := Nat.ceil_lt_add_one h1
  have h3 : B * W ≤ T - ⌈A * W⌉₊ := by linarith only [hT, h2, hW]
  have h4 : ⌈A * W⌉₊ ≤ T := by
    exact_mod_cast (by linarith only [h3, h5] : (⌈A * W⌉₊ : ℝ) ≤ T)
  exact ⟨⌈A * W⌉₊, T - ⌈A * W⌉₊, by omega, Nat.le_ceil _, by rwa [Nat.cast_sub h4]⟩

/-- The larger one of `c` and `h / 2` is a bound for the cuts. -/
theorem IsCutBoundE.max_half {k : ℕ} (hk : 1 ≤ k) {w : Edge n → ℝ} {c h : ℝ} (hw : IsCutBoundE w c) (hh : 0 ≤ h)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) :
    IsCutBoundE w (max c (h / 2)) := by
  refine ⟨hw.1, hw.2.1, hw.2.2.1.trans (le_max_left _ _), fun A hA hA' => max_le (hw.2.2.2 A hA hA') ?_⟩
  rw [← cutW_eq_sum_ite]
  have h1 := mul_le_mul_of_nonneg_left (half_le_cutCap hk hA hA') hh
  linarith only [h1, hcut A hA hA']

/-- `(u + v) / r ≤ 4 u / h + 2 v / c` for the rate `r = max c (h / 2) / 2`. -/
theorem div_max_half_le {c h u v : ℝ} (hc : 0 < c) (hh : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) / (max c (h / 2) / 2) ≤ 4 * (u / h) + 2 * (v / c) := by
  have h1 : u / (max c (h / 2) / 2) ≤ u / (h / 2 / 2) :=
    div_le_div_of_nonneg_left hu (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) two_pos.le)
  have h2 : v / (max c (h / 2) / 2) ≤ v / (c / 2) :=
    div_le_div_of_nonneg_left hv (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) two_pos.le)
  have h3 : u / (h / 2 / 2) = 4 * (u / h) := by
    field_simp
    norm_num
  have h4 : v / (c / 2) = 2 * (v / c) := by
    field_simp
  rw [add_div]
  linarith only [h1, h2, h3, h4]

/-- **The norm bound for random gates, in terms of the boundaries of small sets**: for `n ≥ 4` and `k⁸ ≤ qⁿ`,
`T ≥ C ((k + log n) / h + log(1/ε) / c)` random gates bring the squared norm of every PSD matrix on `t ≤ k` copies
within the factor `1 + ε` of its value after the global Haar twirl. `C` depends on `q` only. -/
theorem exists_hsN_annChanW_le (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k T : ℕ) (w : Edge n → ℝ) (c h ε : ℝ),
    4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c → 0 < h →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) →
    C * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ T →
    ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (annChanW t 0 α w T Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  obtain ⟨C₀, hC₀, hstart⟩ := exists_start_of_gain hq
  have hlq := Real.log_natCast_nonneg q
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = C₀ * (2 * 10 ^ 9) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 1100000 * (4 * (C₀ + 4)) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = 4 * (2 * Real.log q + 3) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by linarith only [hA₁, hC₀]
  have hA₂0 : 0 ≤ A₂ := by linarith only [hA₂, hC₀]
  have hA₃0 : 0 ≤ A₃ := by linarith only [hA₃, hlq]
  refine ⟨A₁ + (A₂ + A₃ + 2) + 2, by linarith only [hA₁0, hA₂0, hA₃0], ?_⟩
  intro n k T w c h ε hn hk hkn hε hε1 hc hw hh hcut hT t ht α _ _ Y hY
  have hn2 : 2 ≤ n := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hw' := hw.max_half hk hh.le hcut
  have hh2 : h ≤ 2 := by linarith only [hw'.le_one hn2, le_max_right c (h / 2)]
  -- the two quantities in the number of gates
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (k + Real.log n) / h := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Real.log (1 / ε) / c := ⟨_, rfl⟩
  have hU1 : 1 / 2 ≤ U := by
    rw [hU, le_div_iff₀ hh]
    linarith only [hh2, hk1, hln]
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact div_nonneg hlε hc.le
  rw [← hU, ← hV] at hT
  have hW : 1 / 2 ≤ U + V := by linarith only [hU1, hV0]
  obtain ⟨a, b', rfl, ha, hb'⟩ := exists_split_half hA₁0 (by linarith only [hA₂0, hA₃0]) hW hT
  obtain ⟨b, d, rfl, hb, hd⟩ := exists_split_half hA₂0 hA₃0 hW hb'
  -- a bound for multiples of the first quantity
  have hrate : ∀ K u : ℝ, 0 ≤ u → u ≤ K * (k + Real.log n) →
      (u + Real.log (1 / ε)) / (max c (h / 2) / 2) ≤ 4 * K * U + 2 * V := by
    intro K u hu huK
    have h1 := div_max_half_le hc hh hu hlε
    have h2 := div_le_div_of_nonneg_right huK hh.le
    rw [mul_div_assoc, ← hU] at h2
    rw [← hV] at h1
    linarith only [h1, h2]
  have hr : 0 < max c (h / 2) / 2 := by
    have h1 : 0 < max c (h / 2) := lt_max_iff.2 (Or.inl hc)
    linarith only [h1]
  have hr1 : max c (h / 2) / 2 ≤ 1 := by linarith only [hw'.le_one hn2]
  have hH := hsN_nonneg (haarCE t 0 α Y)
  -- the start
  have h0 : ∀ P, ValidP P → hsN (partCE t α P (annChanW t 0 α w (a + 0) Y)) ≤
      Real.exp (C₀ * k + 1 / 200000 * potPhi P) * hsN (haarCE t 0 α Y) := by
    refine hstart n k (capLen q k) a (h / (2 * 10 ^ 9)) (fun P => 1 / 200000 * potPhi P)
      (fun j t α _ _ => annChanW t 0 α w j) hn hk hkn (le_pow_capLen hq k) (by positivity) ?_
      (fun P _ => mul_nonneg (by norm_num) (iter_potPhi_nonneg P)) (fun j => dropChan_annChanW hw.1 hw.2.1 j)
      (fun j _ => capGain_annChanW hq hk hw.1 hw.2.1 hh.le hcut j) ?_ t ht α Y hY
    · rw [div_le_one (by norm_num)]
      linarith only [hh2]
    · refine le_trans ?_ ha
      have h1 : C₀ * ((k + Real.log n) / (h / (2 * 10 ^ 9))) = A₁ * U := by
        rw [hA₁, hU]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith only [hV0]) hA₁0
  -- the partition into single sites
  have h1 : hsN (partCE t α (singlesP n) (annChanW t 0 α w (a + b) Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
    refine hsN_partCE_singlesP_le_of_start (N := b) (X := fun j => annChanW t 0 α w (a + j) Y) hq (by omega)
      (fun j => posSemidef_annChanW t 0 α w hw.1 _ hY) (fun j => haarCE_annChanW t 0 α w hw.2.1 _ Y)
      (mul_nonneg hC₀.le (Nat.cast_nonneg k)) hr hr1 (by positivity) (by linarith only [hε1]) h0
      (fun j _ => stepGain_annK t α hq hw.1 hw.2.1 (fun P hP h₂ => mul_nBlocks_le_sum_conflictBlocks hw' hP h₂) Y
        (a + j)) (le_trans ?_ hb)
    have h3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (three_pos : (0 : ℝ) < 3)
      linarith only [h]
    have h30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h5 : Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
      rw [one_div_div, div_eq_mul_one_div 3 ε, Real.log_mul three_ne_zero (one_div_pos.2 hε).ne']
    have hCk : 0 ≤ C₀ * k := mul_nonneg hC₀.le (Nat.cast_nonneg k)
    have hCn : 0 ≤ C₀ * Real.log n := mul_nonneg hC₀.le hln
    have h6 := hrate (C₀ + 4) (C₀ * k + 1 + Real.log n + Real.log 3) (by linarith only [hCk, hln, h30])
      (by linarith only [hCn, hln, h3, hk1])
    rw [h5, ← add_assoc]
    have h7 := mul_nonneg (by linarith only [hC₀] : 0 ≤ 4 * (C₀ + 4)) hV0
    have h8 := mul_nonneg hC₀.le hV0
    rw [hA₂]
    linarith only [h6, h7, h8, hV0]
  -- the sites that no gate has touched
  have h2 := hsN_annChanW_le_singles α hq ht hw.1 hw.2.1 (d := fun _ => max c (h / 2)) (fun _ => hw'.2.2.1)
    (fun _ => hw'.le_one hn2) (hw'.le_site hn2) (posSemidef_annChanW t 0 α w hw.1 (a + b) hY) d
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ (2 * k) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have h3 := (hw'.lawScales hn2 (by linarith only [hr])).prod_le (s := d) hB hε hε1 (by
    refine le_trans ?_ hd
    have h4 : Real.log (4 * (q : ℝ) ^ (2 * k)) = 2 * Real.log 2 + 2 * k * Real.log q := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have hkq : 0 ≤ k * Real.log q := mul_nonneg (Nat.cast_nonneg k) hlq
    have hnq : 0 ≤ Real.log q * Real.log n := mul_nonneg hlq hln
    have h5 := Real.log_two_lt_d9
    have h6 := Real.log_two_gt_d9
    have h7 := hrate (2 * Real.log q + 3) (Real.log (4 * (q : ℝ) ^ (2 * k)) + (1 + Real.log n))
      (by rw [h4]; linarith only [hkq, hln, h6]) (by rw [h4]; linarith only [hkq, hnq, hln, h5, hk1])
    have h8 := mul_nonneg hlq hV0
    rw [hA₃, Nat.cast_zero, zero_add, one_mul, ← add_div, ← add_div]
    linarith only [h7, h8, hV0])
  rw [← add_assoc, annChanW_add]
  calc _ ≤ _ := h2
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * hsN (haarCE t 0 α Y)) := mul_le_mul h3 h1 (hsN_nonneg _) (by positivity)
    _ ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hε, hε1]) hH

/-- The count of `relRandomEdge` for at most three sites. -/
theorem relCount_le_of_le_three {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hn3 : n ≤ 3) (ε : ℝ) :
    relCount k n ε ≤ 5 * k + Real.log (1 / ε) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn3' : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have h1 : k * min (Real.log (2 * k)) n ≤ k * 3 :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn3') hk0
  have h2 : Real.log n ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)
    linarith only [h, hn3']
  have h3 := mul_le_mul (log_two_mul_le_natCast hk) h2 (Real.log_natCast_nonneg n) hk0
  unfold relCount
  linarith only [h1, h3]

/-- **Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets**: the proof of
`RelRandomEdgeBoundary`. -/
theorem relRandomEdgeBoundary : RelRandomEdgeBoundary := by
  intro q hq
  obtain ⟨C, hC, hmain⟩ := exists_hsN_annChanW_le hq
  have hlq := Real.log_natCast_nonneg q
  refine ⟨C + C + 2 + 2 * 10 ^ 12 * Real.log q * 10, by positivity, ?_⟩
  intro n k T w c h ε hn hk hkn hε hε1 hc hw hh hcut hT
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hw' := hw.max_half hk hh.le hcut
  have hh2 : h ≤ 2 := by linarith only [hw'.le_one hn, le_max_right c (h / 2)]
  have hU1 : 1 / 2 ≤ (k + Real.log n) / h := by
    rw [le_div_iff₀ hh]
    linarith only [hh2, hk1, hln]
  have hV0 : 0 ≤ Real.log (1 / ε) / c := div_nonneg hlε hc.le
  have hW : 1 / 2 ≤ (k + Real.log n) / h + Real.log (1 / ε) / c := by linarith only [hU1, hV0]
  have hW0 : 0 ≤ (k + Real.log n) / h + Real.log (1 / ε) / c := by linarith only [hW]
  rcases le_or_gt 4 n with hn4 | hn4
  · -- two parts of the circuit
    have hT' : (C + C + 2) * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hW0) hT
      have h1 : 0 ≤ 2 * 10 ^ 12 * Real.log q * 10 := by positivity
      linarith only [h1]
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_half hC.le hC.le hW hT'
    refine (isRelativeDesign_randomEdgeLaw_iff (by omega) hw.1 hw.2.1 (a + b) k ε).2
      ((forall_relIidDesignLe_iff_weakRelLe (q := q) w (a + b) k ε).1 fun t ht => ?_)
    refine relIidDesignLe_of_hsN hw.1 hw.2.1 hε.le fun s hs Y hY => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hmain n k _ w c h ε hn4 hk hkn hε hε1 hc hw hh hcut ha t ht _ Y hY
    · exact hmain n k _ w c h ε hn4 hk hkn hε hε1 hc hw hh hcut hb t ht _ Y hY
  · -- at most three sites
    have hm : 0 < max c (h / 2) := lt_max_iff.2 (Or.inl hc)
    refine relRandomEdge q k n w (max c (h / 2)) T ε hq hk hn hε hε1 hm hw' (le_trans ?_ hT)
    have h1 := div_le_div_of_nonneg_right
      (relCount_le_of_le_three hk (by omega) (by omega : n ≤ 3) ε) (half_pos hm).le
    have h2 := div_max_half_le hc hh (by positivity : (0 : ℝ) ≤ 5 * k) hlε
    have h3 : 5 * (k : ℝ) / h ≤ 5 * ((k + Real.log n) / h) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hln]) hh.le) (by norm_num)
    have h4 : relCount k n ε / (max c (h / 2) / 2) = 2 * (relCount k n ε / max c (h / 2)) := by
      field_simp
    have h5 : relCount k n ε / max c (h / 2) ≤ 10 * ((k + Real.log n) / h + Real.log (1 / ε) / c) := by
      linarith only [h1, h2, h3, h4, hV0]
    have h6 : 0 ≤ (C + C + 2) * ((k + Real.log n) / h + Real.log (1 / ε) / c) :=
      mul_nonneg (by linarith only [hC]) hW0
    calc 2 * 10 ^ 12 * Real.log q / max c (h / 2) * relCount k n ε =
          2 * 10 ^ 12 * Real.log q * (relCount k n ε / max c (h / 2)) := by ring
      _ ≤ 2 * 10 ^ 12 * Real.log q * (10 * ((k + Real.log n) / h + Real.log (1 / ε) / c)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := by linarith only [h6]

end StrongKDesign

end
