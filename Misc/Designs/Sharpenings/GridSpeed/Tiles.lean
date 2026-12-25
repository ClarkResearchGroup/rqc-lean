import Designs.TwoCopies.SupportCoupling.Coupling
import Misc.Designs.Sharpenings.Grid2D

/-!
# The support coupling from the hitting probability of tiles

A site `u` and all sites start the support chain with the same gate outcomes. If the two sets differ at the end, some
site `w` is in the second one only. Follow the set of ancestors of `w` (the voter model) backwards through the circuit.
At the end of each period either it contains a whole tile, and then the chain from `u` missed this tile, or it does not,
and then every tile that it meets has a conflict, so that the expectation of `1/|V|` decreases by a constant factor
during the next period.

## Main results

* `lag_append`: duality between the support chain and the voter model.
* `ex_inv_le_of_tiles`: one period decreases the expectation of `1/|V|` if `V` contains no tile.
* `siteLag_le_of_tiles`: `siteLag ≤ n (δ + n exp(-R/(16 b)))` for tiles of at most `b` sites, `R` periods, and `δ` the
  largest probability that the chain from `u` misses a tile.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSpeed

open Coins Graphical

variable {n q : ℕ}

/-! ## Duality -/

/-- The probability that the support chain from all sites meets `V` at the end and the one from `u` does not. -/
def lag (q : ℕ) (S : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) : ℝ :=
  open Classical in suppEx q S fun φ => if Meets (φ univ) V ∧ ¬ Meets (φ {u}) V then 1 else 0

/-- The probability that the support chain from `T` does not meet `V` at the end. -/
def miss (q : ℕ) (S : List (Edge n)) (T V : Finset (Fin n)) : ℝ :=
  open Classical in suppEx q S fun φ => if Meets (φ T) V then 0 else 1

theorem suppEx_mono {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) {F G : (Finset (Fin n) → Finset (Fin n)) → ℝ}
    (h : ∀ φ, F φ ≤ G φ) : suppEx q S F ≤ suppEx q S G := markEx_mono hq fun _ => h _

theorem lag_cons (e : Edge n) (S : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) :
    lag q (e :: S) u V = coefP q * lag q S u (step V e true) + (1 - coefP q) * lag q S u (step V e false) := by
  classical
  rw [← Coins.voterGate_sum q e V (lag q S u), Graphical.voterGate_sum]
  unfold lag
  rw [suppEx_cons]
  simp only [Function.comp_apply, gate_duality]

/-- **Duality.** The gates of `S`, which act last, move the set `V` by the voter model. -/
theorem lag_append (S S' : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) :
    lag q (S ++ S') u V = ex q S V (lag q S' u) := by
  induction S generalizing V with
  | nil => rfl
  | cons e S ih => rw [List.cons_append, lag_cons, ih, ih, ex_cons]

theorem lag_le_one (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) : lag q S u V ≤ 1 := by
  rw [← suppEx_const q S 1]
  exact suppEx_mono hq S fun φ => by split_ifs <;> norm_num

theorem lag_absorbed (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) {V : Finset (Fin n)} (hV : Absorbed V) :
    lag q S u V ≤ 0 := by
  rw [← suppEx_const q S 0]
  refine suppEx_mono_nested hq S fun φ _ hφ => ?_
  rw [ite_eq_right]
  rintro ⟨⟨x, -, hx⟩, h2⟩
  rcases hV with rfl | rfl
  · exact absurd hx (notMem_empty x)
  · obtain ⟨y, hy⟩ := hφ {u} (singleton_nonempty u)
    exact h2 ⟨y, hy, mem_univ y⟩

/-- If `V` contains `Q`, then `V` is missed only if `Q` is. -/
theorem lag_le_miss (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) {V Q : Finset (Fin n)} (h : Q ⊆ V) :
    lag q S u V ≤ miss q S {u} Q := by
  refine suppEx_mono hq S fun φ => ?_
  by_cases h1 : Meets (φ {u}) Q
  · obtain ⟨x, hx, hx'⟩ := h1
    rw [ite_eq_right (fun h2 => h2.2 ⟨x, hx, h hx'⟩)]
    split_ifs <;> norm_num
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

theorem siteLag_le_sum (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) : siteLag q S u ≤ ∑ w, lag q S u {w} := by
  classical
  have e : ∑ w, lag q S u {w} =
      suppEx q S fun φ => ∑ w, if Meets (φ univ) {w} ∧ ¬ Meets (φ {u}) {w} then (1 : ℝ) else 0 := by
    unfold lag suppEx markEx
    rw [sum_comm]
    simp only [mul_sum]
  rw [e]
  refine suppEx_mono_nested hq S fun φ hφ _ => ?_
  have h0 : ∀ w ∈ (univ : Finset (Fin n)), (0 : ℝ) ≤ if Meets (φ univ) {w} ∧ ¬ Meets (φ {u}) {w} then (1 : ℝ) else 0 :=
    fun w _ => by split_ifs <;> norm_num
  split_ifs with h
  · exact sum_nonneg h0
  · obtain ⟨w, hw, hw'⟩ := exists_of_ssubset ((hφ (subset_univ {u})).ssubset_of_ne h)
    refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_univ w))
    rw [ite_eq_left ⟨(meets_singleton _ w).2 hw, fun h' => hw' ((meets_singleton _ w).1 h')⟩]

/-! ## The potential `1/|V|` -/

theorem gate_inv_le {p : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    p * ((k + 1 : ℕ) : ℝ)⁻¹ + (1 - p) * ((k - 1 : ℕ) : ℝ)⁻¹ ≤ (1 - 1 / (8 * k)) * (k : ℝ)⁻¹ := by
  obtain rfl | hk2 := Nat.eq_or_lt_of_le hk
  · norm_num
    linarith only [hp1]
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
  have hm : (0 : ℝ) < k - 1 := by linarith only [h2]
  have hinv : ((k : ℝ) + 1)⁻¹ ≤ ((k : ℝ) - 1)⁻¹ := inv_anti₀ hm (by linarith only)
  have h1 : p * ((k : ℝ) + 1)⁻¹ + (1 - p) * ((k : ℝ) - 1)⁻¹ ≤
      4 / 5 * ((k : ℝ) + 1)⁻¹ + 1 / 5 * ((k : ℝ) - 1)⁻¹ := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hinv)]
  refine h1.trans ?_
  rw [← sub_nonneg]
  have e : (1 - 1 / (8 * (k : ℝ))) * (k : ℝ)⁻¹ - (4 / 5 * ((k : ℝ) + 1)⁻¹ + 1 / 5 * ((k : ℝ) - 1)⁻¹) =
      (19 / 5 * (k : ℝ) ^ 2 - 8 * k + 1) / (8 * (k : ℝ) ^ 2 * (k + 1) * (k - 1)) := by
    have := hm.ne'
    field_simp
    ring
  rw [e]
  exact div_nonneg (by nlinarith only [h2]) (by positivity)

theorem four_fifths_le_coefP (hq : 2 ≤ q) : 4 / 5 ≤ coefP q := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefP
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [h2]

theorem conflict_inv_le (hq : 2 ≤ q) {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    coefP q * ((step V e true).card : ℝ)⁻¹ + (1 - coefP q) * ((step V e false).card : ℝ)⁻¹ ≤
      (1 - 1 / (8 * V.card)) * (V.card : ℝ)⁻¹ := by
  obtain ⟨c1, c2, c3, -⟩ := Grid2D.conflict_cards h
  rw [c1, show (step V e false).card = V.card - 1 by omega]
  exact gate_inv_le (four_fifths_le_coefP hq) (coefP_le_one q) c3

theorem ex_inv_le (hq : 2 ≤ q) (S : List (Edge n)) (V : Finset (Fin n)) :
    ex q S V (fun W => (W.card : ℝ)⁻¹) ≤ (V.card : ℝ)⁻¹ := by
  induction S generalizing V with
  | nil => exact le_rfl
  | cons e S ih =>
    rw [ex_cons]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih _) (one_sub_coefP_nonneg q))).trans ?_
    by_cases h : IsConflict V e
    · refine (conflict_inv_le hq h).trans (mul_le_of_le_one_left (by positivity) ?_)
      have : (0 : ℝ) ≤ 1 / (8 * V.card) := by positivity
      linarith only [this]
    · rw [step_of_not_conflict h, step_of_not_conflict h]
      exact le_of_eq (by ring)

/-- `m` disjoint conflicts decrease the expectation of `1/|V|` by `(1 - 1/(8 J))^m` if `|V| + m ≤ J`: each outcome of
a conflict spoils at most one of the others. -/
theorem ex_inv_le_pow (hq : 2 ≤ q) {J : ℕ} (hJ1 : 1 ≤ J) (S : List (Edge n)) (V : Finset (Fin n)) (M : Finset (Edge n))
    (m : ℕ) (hS : ∀ e ∈ M, e ∈ S) (hc : ∀ e ∈ M, IsConflict V e)
    (hd : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n)))
    (hm : m ≤ M.card) (hJ : V.card + m ≤ J) :
    ex q S V (fun W => (W.card : ℝ)⁻¹) ≤ (1 - 1 / (8 * J)) ^ m * (V.card : ℝ)⁻¹ := by
  induction S generalizing V M m with
  | nil =>
    have : M = ∅ := eq_empty_of_forall_notMem fun e he => List.not_mem_nil (hS e he)
    subst this
    obtain rfl : m = 0 := by simpa using hm
    simp
  | cons e S ih =>
    by_cases he : IsConflict V e
    swap
    · rw [ex_cons, step_of_not_conflict he, step_of_not_conflict he, ← add_mul, add_sub_cancel, one_mul]
      refine ih V M m (fun f hf => ?_) hc hd hm hJ
      rcases List.mem_cons.1 (hS f hf) with h | h
      · exact absurd (h ▸ hc f hf) he
      · exact h
    obtain rfl | ⟨N, rfl⟩ : m = 0 ∨ ∃ N, m = N + 1 := by
      cases m with
      | zero => exact Or.inl rfl
      | succ N => exact Or.inr ⟨N, rfl⟩
    · rw [pow_zero, one_mul]
      exact ex_inv_le hq _ V
    obtain ⟨c1, c2, c3, -⟩ := Grid2D.conflict_cards he
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hr0 : (0 : ℝ) ≤ 1 - 1 / (8 * J) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith only [hJ']
    have key : ∀ β : Bool, ex q S (step V e β) (fun W => (W.card : ℝ)⁻¹) ≤
        (1 - 1 / (8 * J)) ^ N * ((step V e β).card : ℝ)⁻¹ := by
      intro β
      obtain ⟨z, hz, hmem⟩ := Grid2D.exists_changed he β
      set M' := M.filter fun f => z ≠ f.1.1 ∧ z ≠ f.1.2 with hM'
      have hcard : N ≤ M'.card := by
        have hbad : (M.filter fun f => ¬ (z ≠ f.1.1 ∧ z ≠ f.1.2)).card ≤ 1 := by
          refine card_le_one.2 fun a ha b hb => ?_
          by_contra hab
          have hza : ∀ f ∈ M.filter (fun f => ¬ (z ≠ f.1.1 ∧ z ≠ f.1.2)), z ∈ ({f.1.1, f.1.2} : Finset (Fin n)) := by
            intro f hf
            have := (mem_filter.1 hf).2
            rw [mem_insert, mem_singleton]
            tauto
          exact disjoint_left.1 (hd a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab) (hza a ha) (hza b hb)
        have := card_filter_add_card_filter_not (s := M) fun f => z ≠ f.1.1 ∧ z ≠ f.1.2
        rw [← hM'] at this
        omega
      have hsub : ∀ f ∈ M', f ∈ M := fun f hf => (mem_filter.1 hf).1
      refine ih (step V e β) M' N (fun f hf => ?_) (fun f hf => ?_)
        (fun a ha b hb => hd a (hsub a ha) b (hsub b hb)) hcard (by cases β <;> omega)
      · rcases List.mem_cons.1 (hS f (hsub f hf)) with h | h
        · have := (mem_filter.1 hf).2
          rcases hz with rfl | rfl
          · exact absurd (by rw [h]) this.1
          · exact absurd (by rw [h]) this.2
        · exact h
      · have hz' := (mem_filter.1 hf).2
        have h1 := hmem f.1.1 (Ne.symm hz'.1)
        have h2 := hmem f.1.2 (Ne.symm hz'.2)
        unfold IsConflict
        rw [h1, h2]
        exact hc f (hsub f hf)
    rw [ex_cons]
    refine (add_le_add (mul_le_mul_of_nonneg_left (key true) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (key false) (one_sub_coefP_nonneg q))).trans ?_
    have h1 : (1 : ℝ) - 1 / (8 * V.card) ≤ 1 - 1 / (8 * J) := by
      have hV : (0 : ℝ) < V.card := by exact_mod_cast c3
      have : (V.card : ℝ) ≤ J := by exact_mod_cast (by omega : V.card ≤ J)
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith only [this])) 1
    have h2 := (conflict_inv_le hq he).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    calc _ = (1 - 1 / (8 * (J : ℝ))) ^ N * (coefP q * ((step V e true).card : ℝ)⁻¹ +
          (1 - coefP q) * ((step V e false).card : ℝ)⁻¹) := by ring
      _ ≤ (1 - 1 / (8 * (J : ℝ))) ^ N * ((1 - 1 / (8 * J)) * (V.card : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 N)
      _ = _ := by ring

/-! ## One period -/

/-- The gates of `B` connect every tile, a fibre of `τ`: a set that contains one of two sites of a tile has a conflict
inside the tile. -/
def Connects {ι : Type*} (τ : Fin n → ι) (B : List (Edge n)) : Prop :=
  ∀ V : Finset (Fin n), ∀ x ∈ V, ∀ y ∉ V, τ y = τ x → ∃ e ∈ B, IsConflict V e ∧ τ e.1.1 = τ x ∧ τ e.1.2 = τ x

/-- **One period.** If `V` contains no tile, the gates of a period decrease the expectation of `1/|V|` by the factor
`exp(-1/(16 b))`, `b` the largest size of a tile. -/
theorem ex_inv_le_of_tiles {ι : Type*} [DecidableEq ι] (hq : 2 ≤ q) {τ : Fin n → ι} {b : ℕ}
    (hb : ∀ x, (univ.filter fun y => τ y = τ x).card ≤ b) {B : List (Edge n)} (hB : Connects τ B)
    {V : Finset (Fin n)} (hV : V.Nonempty) (hT : ∀ x, ∃ y, τ y = τ x ∧ y ∉ V) :
    ex q B V (fun W => (W.card : ℝ)⁻¹) ≤ Real.exp (-(1 / (16 * b))) * (V.card : ℝ)⁻¹ := by
  have hex : ∀ t ∈ V.image τ, ∃ e ∈ B, IsConflict V e ∧ τ e.1.1 = t ∧ τ e.1.2 = t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    obtain ⟨y, hy, hyV⟩ := hT x
    exact hB V x hx y hyV hy
  have : Nonempty (Edge n) := by
    obtain ⟨x, hx⟩ := hV
    obtain ⟨e, -⟩ := hex _ (mem_image_of_mem τ hx)
    exact ⟨e⟩
  choose! g hgB hgC hg1 hg2 using hex
  have hinj : Set.InjOn g (V.image τ) := fun s hs t ht h => by rw [← hg1 s hs, ← hg1 t ht, h]
  have hcard : ((V.image τ).image g).card = (V.image τ).card := card_image_of_injOn hinj
  set m := (V.image τ).card with hm
  have hV1 : 1 ≤ V.card := hV.card_pos
  have hmV : m ≤ V.card := card_image_le
  have hVm : V.card ≤ b * m := by
    refine card_le_mul_card_image V b fun t ht => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 ht
    exact (card_le_card (filter_subset_filter _ (subset_univ V))).trans (hb x)
  have h := ex_inv_le_pow hq (J := 2 * V.card) (by omega) B V ((V.image τ).image g) m
    (fun e he => by obtain ⟨t, ht, rfl⟩ := mem_image.1 he; exact hgB t ht)
    (fun e he => by obtain ⟨t, ht, rfl⟩ := mem_image.1 he; exact hgC t ht)
    (fun e he e' he' hne => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      obtain ⟨t', ht', rfl⟩ := mem_image.1 he'
      rw [disjoint_left]
      intro z hz hz'
      have a : τ z = t := by
        rcases mem_insert.1 hz with rfl | hz
        · exact hg1 t ht
        · rw [mem_singleton.1 hz]; exact hg2 t ht
      have a' : τ z = t' := by
        rcases mem_insert.1 hz' with rfl | hz'
        · exact hg1 t' ht'
        · rw [mem_singleton.1 hz']; exact hg2 t' ht'
      exact hne (by rw [← a, ← a']))
    hcard.ge (by omega)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hV0 : (0 : ℝ) < V.card := by exact_mod_cast hV1
  have hb0 : (0 : ℝ) < b := by
    have : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hVm; omega
    exact_mod_cast this
  have hVm' : (V.card : ℝ) ≤ b * m := by exact_mod_cast hVm
  push_cast
  have h1 : (1 : ℝ) - 1 / (8 * (2 * V.card)) ≤ Real.exp (-(1 / (8 * (2 * V.card)))) := by
    linarith only [Real.add_one_le_exp (-(1 / (8 * (2 * (V.card : ℝ)))))]
  have h0 : (0 : ℝ) ≤ 1 - 1 / (8 * (2 * V.card)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ V.card := by exact_mod_cast hV1
    linarith only [this]
  refine (pow_le_pow_left₀ h0 h1 m).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [mul_neg, neg_le_neg_iff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hVm']

/-! ## All periods -/

/-- **Support coupling from tiles.** The circuit `F 0` begins with `R` blocks `B 0, …, B (R - 1)`, each of which
connects every tile; `F j` is what remains after the first `j` blocks. If the support chain of `F j` from `u` misses a
given tile with probability at most `δ` (`j ≤ R`), then `siteLag ≤ n (δ + n exp(-R/(16 b)))`. -/
theorem siteLag_le_of_tiles {ι : Type*} [DecidableEq ι] (hq : 2 ≤ q) {τ : Fin n → ι} {b : ℕ}
    (hb : ∀ x, (univ.filter fun y => τ y = τ x).card ≤ b) {R : ℕ} {B F : ℕ → List (Edge n)}
    (hF : ∀ j < R, F j = B j ++ F (j + 1)) (hB : ∀ j < R, Connects τ (B j)) {u : Fin n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : ∀ j ≤ R, ∀ x, (∃ y, τ y ≠ τ x) → miss q (F j) {u} (univ.filter fun y => τ y = τ x) ≤ δ) :
    siteLag q (F 0) u ≤ n * (δ + n * Real.exp (-(1 / (16 * b))) ^ R) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  set κ := Real.exp (-(1 / (16 * (b : ℝ)))) with hκ
  have hκ0 : 0 ≤ κ := (Real.exp_pos _).le
  have key : ∀ r ≤ R, ∀ V : Finset (Fin n), lag q (F (R - r)) u V ≤ δ + n * κ ^ r * (V.card : ℝ)⁻¹ := by
    intro r
    induction r with
    | zero =>
      intro _ V
      rcases V.eq_empty_or_nonempty with rfl | hV
      · exact (lag_absorbed hq1 _ u (Or.inl rfl)).trans (by simpa using hδ)
      · refine (lag_le_one hq1 _ u V).trans ?_
        have h1 : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
        have h2 : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
        have h3 : 1 ≤ (n : ℝ) * (V.card : ℝ)⁻¹ := by rwa [← div_eq_mul_inv, one_le_div h1]
        rw [pow_zero, mul_one]
        linarith only [h3, hδ]
    | succ r ih =>
      intro hr V
      have hnn : 0 ≤ (n : ℝ) * κ ^ (r + 1) * (V.card : ℝ)⁻¹ := by positivity
      by_cases hA : Absorbed V
      · exact (lag_absorbed hq1 _ u hA).trans (add_nonneg hδ hnn)
      by_cases hT : ∃ x, ∀ y, τ y = τ x → y ∈ V
      · obtain ⟨x, hx⟩ := hT
        have hne : ∃ y, τ y ≠ τ x := by
          by_contra h
          push Not at h
          exact hA (Or.inr (eq_univ_of_forall fun y => hx y (h y)))
        refine (lag_le_miss hq1 _ u (Q := univ.filter fun y => τ y = τ x) fun y hy =>
          hx y (mem_filter.1 hy).2).trans ((hH _ (Nat.sub_le _ _) x hne).trans ?_)
        linarith only [hnn]
      · push Not at hT
        have hj : R - (r + 1) + 1 = R - r := by omega
        rw [hF _ (by omega), hj, lag_append]
        refine (ex_mono q _ V fun W => ih (by omega) W).trans ?_
        rw [ex_add, ex_const, ex_smul]
        have h1 := ex_inv_le_of_tiles hq hb (hB (R - (r + 1)) (by omega))
          (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)) hT
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) * κ ^ r by positivity)
        rw [pow_succ]
        linarith only [h2]
  refine (siteLag_le_sum hq1 _ u).trans ?_
  have h0 := key R le_rfl
  rw [Nat.sub_self] at h0
  refine (sum_le_sum fun w _ => h0 {w}).trans_eq ?_
  simp only [card_singleton, Nat.cast_one, inv_one, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end StrongDesign.GridSpeed

end
