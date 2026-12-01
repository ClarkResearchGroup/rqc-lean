import StrongDesign.GridDIso
import StrongDesign.GridProof
import StrongDesign.ProofMeasurable
import StrongDesign.LightconeProof

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: proof

Proofs of the statements of `GridDStatement.lean`.

## Main results

* `StrongDesign.GridD.exists_disjoint_subset_k`: a finite set of pairs in which each pair meets at most `k` others
  contains pairwise vertex-disjoint pairs numbering at least `1/(k+1)` of the set.
* `StrongDesign.GridD.card_nbr_le`: a site of the `D`-grid has at most `2 D` neighbours, so a boundary pair meets at
  most `4 D − 2` others and `|∂A| ≤ (4 D − 1) |M|` for a matching `M ⊆ ∂A` (`exists_matching_bdGD`).
* `StrongDesign.GridD.matchingBound_gridD`: every `D`-grid window satisfies `MatchingBound (L ^ D) (fD D)`,
  `fD D s = max 1 (s^((D−1)/D) / (8 D²))`, from the isoperimetry `iso_gridD` (`GridDIso.lean`).
* `StrongDesign.GridD.sigma_le`: `Σ_f ≤ 8 D³ L` for `f = fD D` and `n = L ^ D`, from
  `∑_{s ≤ N} s^(−(D−1)/D) ≤ D N^(1/D)` (telescoping).
* `StrongDesign.GridD.isWindow_of_gridD`: a `D`-grid window is a window (its graph is connected).
* `StrongDesign.gridDBrickwork : GridDBrickwork`, `StrongDesign.gridDBrickworkMeas : GridDBrickworkMeas`: through
  `tau_le_3b` and `strongDesignTheoremMeas` with `f = fD D`.
* `StrongDesign.gridDLightcone : GridDLightcone`: the digit sum changes by at most `1` along a grid edge and is `0`
  at one corner and `D (L − 1)` at the opposite one (`tau_ge_of_potential`, `LightconeProof.lean`).
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.GridD

variable {D L : ℕ}

/-! ## Greedy matching -/

/-- Greedy matching: pairs of a finite family, each meeting at most `k` others, contain `≥ |P|/(k+1)` disjoint
pairs. -/
theorem exists_disjoint_subset_k {α : Type*} [DecidableEq α] (k : ℕ) :
    ∀ (n : ℕ) (P : Finset (α × α)), P.card = n →
      (∀ p ∈ P, (P.filter fun p' => p' ≠ p ∧
        ¬ Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}).card ≤ k) →
      ∃ M ⊆ P, (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
          Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}) ∧ P.card ≤ (k + 1) * M.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn h
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    set P' := P.filter fun p' => Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2} with hP'
    have hpP' : p ∉ P' := by
      simp only [hP', mem_filter, not_and]
      intro _
      rw [Finset.disjoint_left]
      push Not
      exact ⟨p.1, by simp, by simp⟩
    have hlt : P'.card < n := by
      rw [← hn]
      exact card_lt_card ⟨filter_subset _ _, fun hs => hpP' (hs hp)⟩
    have hsub : P \ P' ⊆ insert p (P.filter fun p' => p' ≠ p ∧
        ¬ Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}) := by
      intro p' hp'
      rw [mem_sdiff] at hp'
      simp only [hP', mem_filter, not_and] at hp'
      simp only [mem_insert, mem_filter]
      by_cases he : p' = p
      · exact Or.inl he
      · exact Or.inr ⟨hp'.1, he, hp'.2 hp'.1⟩
    have hcardP : P.card ≤ P'.card + (k + 1) := by
      have h1 : (P \ P').card ≤ k + 1 := by
        refine (card_le_card hsub).trans ?_
        exact (card_insert_le _ _).trans (by have := h p hp; omega)
      have h2 : P.card ≤ P'.card + (P \ P').card := by
        have h4 := card_sdiff_add_card_inter P P'
        have h3 : (P ∩ P') = P' := inter_eq_right.2 (filter_subset _ _)
        rw [h3] at h4
        omega
      omega
    have hP'h : ∀ p'' ∈ P', (P'.filter fun p' => p' ≠ p'' ∧
        ¬ Disjoint ({p''.1, p''.2} : Finset α) {p'.1, p'.2}).card ≤ k := by
      intro p'' hp''
      refine le_trans (card_le_card ?_) (h p'' (filter_subset _ _ hp''))
      exact filter_subset_filter _ (filter_subset _ _)
    obtain ⟨M', hM'P', hM'd, hM'c⟩ := ih _ hlt P' rfl hP'h
    have hpM' : p ∉ M' := fun hm => hpP' (hM'P' hm)
    refine ⟨insert p M', ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hp
      · exact filter_subset _ _ (hM'P' hx)
    · intro a ha b hb hab
      rcases mem_insert.1 ha with h1 | h1
      · rcases mem_insert.1 hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab
        · rw [h1]; exact (mem_filter.1 (hM'P' h2)).2
      · rcases mem_insert.1 hb with h2 | h2
        · rw [h2]; exact ((mem_filter.1 (hM'P' h1)).2).symm
        · exact hM'd a h1 b h2 hab
    · rw [card_insert_of_notMem hpM', Nat.mul_succ]
      omega

/-! ## Degrees and matchings in the boundary -/

/-- A point of `Fin D → Fin L` has at most `2 D` neighbours. -/
theorem card_nbrF_le (x : Fin D → Fin L) : (univ.filter fun y => adjF x y).card ≤ 2 * D := by
  let g : (Fin D → Fin L) → ℕ × Bool := fun y =>
    if h : adjF x y then ((Classical.choose h).1,
      decide ((x (Classical.choose h)).1 < (y (Classical.choose h)).1)) else (0, true)
  calc (univ.filter fun y => adjF x y).card ≤ ((range D) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn g ?_ ?_
        · intro y hy
          rw [mem_coe, mem_filter] at hy
          simp only [g, dite_eq_left hy.2, coe_product, Set.mem_prod, mem_coe, mem_range, mem_univ, and_true]
          exact (Classical.choose hy.2).2
        · intro y hy y' hy' he
          rw [mem_coe, mem_filter] at hy hy'
          simp only [g, dite_eq_left hy.2, dite_eq_left hy'.2, Prod.mk.injEq] at he
          obtain ⟨hi, hb⟩ := he
          have hii : Classical.choose hy.2 = Classical.choose hy'.2 := Fin.ext hi
          have s1 := Classical.choose_spec hy.2
          have s2 := Classical.choose_spec hy'.2
          rw [← hii] at s2 hb
          generalize Classical.choose hy.2 = i at s1 s2 hb
          funext j
          by_cases hj : j = i
          · subst hj
            apply Fin.ext
            simp only [decide_eq_decide] at hb
            rcases s1.2 with h1 | h1 <;> rcases s2.2 with h2 | h2 <;> omega
          · rw [← s1.1 j hj, s2.1 j hj]
    _ = 2 * D := by simp [card_product, mul_comm]

/-- A site of the `D`-grid has at most `2 D` neighbours. -/
theorem card_nbr_le (x : Fin (L ^ D)) : (univ.filter fun y => gridDAdj L D x y).card ≤ 2 * D := by
  refine le_trans ?_ (card_nbrF_le (finFunctionFinEquiv.symm x))
  refine card_le_card_of_injOn (fun y => finFunctionFinEquiv.symm y) ?_
    (fun a _ b _ h => finFunctionFinEquiv.symm.injective h)
  intro y hy
  rw [mem_coe, mem_filter] at hy ⊢
  exact ⟨mem_univ _, (gridDAdj_iff x y).1 hy.2⟩

theorem bdGD_deg (hD : 1 ≤ D) (A : Finset (Fin (L ^ D))) :
    ∀ p ∈ bdGD L D A, ((bdGD L D A).filter fun p' => p' ≠ p ∧
      ¬ Disjoint ({p.1, p.2} : Finset (Fin (L ^ D))) {p'.1, p'.2}).card ≤ 4 * D - 2 := by
  rintro ⟨x, y⟩ hp
  simp only [bdGD, mem_filter, mem_univ, true_and] at hp
  obtain ⟨hxA, hyA, hxy⟩ := hp
  set T1 := ((univ.filter fun z => gridDAdj L D x z).image fun z => (x, z)).erase (x, y) with hT1
  set T2 := ((univ.filter fun z => gridDAdj L D y z).image fun z => (z, y)).erase (x, y) with hT2
  have c1 : T1.card ≤ 2 * D - 1 := by
    have hm : (x, y) ∈ ((univ.filter fun z => gridDAdj L D x z).image fun z => (x, z)) :=
      mem_image.2 ⟨y, by simpa using hxy, rfl⟩
    rw [hT1, card_erase_of_mem hm]
    have := card_image_le (s := univ.filter fun z => gridDAdj L D x z) (f := fun z => (x, z))
    have := card_nbr_le (L := L) (D := D) x
    omega
  have c2 : T2.card ≤ 2 * D - 1 := by
    have hm : (x, y) ∈ ((univ.filter fun z => gridDAdj L D y z).image fun z => (z, y)) :=
      mem_image.2 ⟨x, by simpa using gridDAdj_symm hxy, rfl⟩
    rw [hT2, card_erase_of_mem hm]
    have := card_image_le (s := univ.filter fun z => gridDAdj L D y z) (f := fun z => (z, y))
    have := card_nbr_le (L := L) (D := D) y
    omega
  refine le_trans (card_le_card ?_) ((card_union_le T1 T2).trans (by omega))
  rintro ⟨x', y'⟩ hq
  simp only [mem_filter, bdGD, mem_univ, true_and] at hq
  obtain ⟨⟨hx'A, hy'A, hxy'⟩, hne, hnd⟩ := hq
  obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 hnd
  simp only [mem_insert, mem_singleton] at hv1 hv2
  simp only [mem_union, hT1, hT2, mem_erase, mem_image, mem_filter, mem_univ, true_and]
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
  · exact Or.inl ⟨hne, y', hxy', rfl⟩
  · exact absurd hxA hy'A
  · exact absurd hx'A hyA
  · exact Or.inr ⟨hne, x', gridDAdj_symm hxy', rfl⟩

theorem exists_matching_bdGD (hD : 1 ≤ D) (A : Finset (Fin (L ^ D))) :
    ∃ M ⊆ bdGD L D A, (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
        Disjoint ({p.1, p.2} : Finset (Fin (L ^ D))) {p'.1, p'.2}) ∧
      (bdGD L D A).card ≤ (4 * D - 2 + 1) * M.card :=
  exists_disjoint_subset_k (4 * D - 2) _ _ rfl (bdGD_deg hD A)

/-! ## The matching bound of a `D`-grid window -/

/-- The function `f(s) = max(1, s^((D−1)/D) / (8 D²))` used for `D`-grid windows. -/
def fD (D s : ℕ) : ℝ := max 1 ((((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) / (8 * (D : ℝ) ^ 2))

theorem admissible_fD (n D : ℕ) : AdmissibleF n (fD D) := by
  refine ⟨fun s _ _ => le_max_left _ _, fun s t _ hst _ => ?_⟩
  have h : (s : ℝ) ≤ t := by exact_mod_cast hst
  unfold fD
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)) _

theorem matchingBound_gridD (hD : 1 ≤ D) (hL : 2 ≤ L) (B : List (Edge (L ^ D))) (hB : IsGridDWindow L D B) :
    MatchingBound (L ^ D) (fD D) B := by
  intro A hA
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  have : Nonempty (Edge (L ^ D)) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  choose! g hgB hgS using hB.2
  have hA0 : A.card ≠ 0 := by
    intro h; exact hA (Or.inl (card_eq_zero.1 h))
  have hA1 : A.card < L ^ D := by
    have : A ≠ univ := fun h => hA (Or.inr h)
    have := card_lt_card (lt_of_le_of_ne (subset_univ A) this)
    simpa using this
  have hs : 1 ≤ min A.card (L ^ D - A.card) := by omega
  have hiso := iso_gridD hD (by omega) A hs
  obtain ⟨M, hMsub, hMd, hMc⟩ := exists_matching_bdGD hD A
  have hset : ∀ p ∈ bdGD L D A, ({(g p.1 p.2).1.1, (g p.1 p.2).1.2} : Finset (Fin (L ^ D))) =
      {p.1, p.2} := by
    intro p hp
    simp only [bdGD, mem_filter, mem_univ, true_and] at hp
    have h := hgS p.1 p.2 hp.2.2
    unfold edgeSym at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  have hgM : ∀ p ∈ M, g p.1 p.2 ∈ B := by
    intro p hp
    have := (mem_filter.1 (hMsub hp)).2
    exact hgB p.1 p.2 this.2.2
  have hinj : Set.InjOn (fun p : Fin (L ^ D) × Fin (L ^ D) => g p.1 p.2) M := by
    intro p hp p' hp' he
    by_contra hne
    have hd := hMd p hp p' hp' hne
    have h1 := hset p (hMsub hp)
    have h2 := hset p' (hMsub hp')
    simp only at he
    rw [← h1, ← h2, he] at hd
    simp at hd
  refine ⟨M.image fun p => g p.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact hgM p hp
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have hp' := (mem_filter.1 (hMsub hp)).2
    have h := hgS p.1 p.2 hp'.2.2
    unfold edgeSym at h
    unfold IsConflict
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨hp'.1, hp'.2.1⟩
    · right; rw [h1, h2]; exact ⟨hp'.2.1, hp'.1⟩
  · intro e he e' he' hee'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    have hpp : p ≠ p' := fun h => hee' (by rw [h])
    rw [hset p (hMsub hp), hset p' (hMsub hp')]
    exact hMd p hp p' hp' hpp
  · rw [card_image_of_injOn hinj]
    set r := ((((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) with hr
    have hr1 : 1 ≤ r := one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hs) (by positivity))
    have hbdM : (bdGD L D A).card ≤ 4 * D * M.card := hMc.trans (Nat.mul_le_mul_right _ (by omega))
    have hbdM' : ((bdGD L D A).card : ℝ) ≤ 4 * D * M.card := by exact_mod_cast hbdM
    have hbd0 : (0 : ℝ) ≤ (bdGD L D A).card := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    unfold fD
    refine max_le ?_ ?_
    · rcases Nat.eq_zero_or_pos M.card with h0 | h0
      · exfalso
        rw [h0, Nat.cast_zero, mul_zero] at hbdM'
        have : (2 : ℝ) * D * (bdGD L D A).card ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hbdM'
        linarith
      · exact_mod_cast h0
    · rw [div_le_iff₀ (by positivity)]
      calc r ≤ 2 * D * (bdGD L D A).card := hiso
        _ ≤ 2 * D * (4 * D * M.card) := mul_le_mul_of_nonneg_left hbdM' (by positivity)
        _ = M.card * (8 * (D : ℝ) ^ 2) := by ring

/-! ## `Σ_f ≤ 8 D³ L` -/

theorem pow_sub_pow_le (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ k : ℕ, a ^ (k + 1) - b ^ (k + 1) ≤ ((k : ℝ) + 1) * a ^ k * (a - b)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_le a b hb hab k
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    rw [e]
    have h2 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * (((k : ℝ) + 1) * a ^ k * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : b ^ (k + 1) * (a - b) ≤ a ^ (k + 1) * (a - b) := mul_le_mul_of_nonneg_right h1 (by linarith)
    calc _ ≤ a * (((k : ℝ) + 1) * a ^ k * (a - b)) + a ^ (k + 1) * (a - b) := add_le_add h2 h3
      _ = (((k + 1 : ℕ) : ℝ) + 1) * a ^ (k + 1) * (a - b) := by push_cast; ring

/-- `∑_{s=1}^N s^(−(D−1)/D) ≤ D N^(1/D)`. -/
theorem sum_inv_rt_le (hD : 1 ≤ D) : ∀ N : ℕ,
    ∑ s ∈ Icc 1 N, 1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ D * (N : ℝ) ^ ((D : ℝ)⁻¹)
  | 0 => by
    have : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show D ≠ 0 by omega))
    simp [Real.zero_rpow this]
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_inv_rt_le hD N
    have hD0 : (0 : ℝ) ≤ (D : ℝ)⁻¹ := by positivity
    set a := (((N + 1 : ℕ) : ℝ)) ^ ((D : ℝ)⁻¹) with ha
    set b := ((N : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) with hb
    have hb0 : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) hD0
    have ha1 : 1 ≤ a := Real.one_le_rpow (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hD0
    have haD : a ^ D = (N : ℝ) + 1 := by
      rw [ha, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)]; push_cast; ring
    have hbD : b ^ D = (N : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
    have key := pow_sub_pow_le a b hb0 hab (D - 1)
    rw [show D - 1 + 1 = D by omega, haD, hbD] at key
    have hD1 : ((D - 1 : ℕ) : ℝ) + 1 = D := by
      rw [Nat.cast_sub hD]; push_cast; ring
    rw [hD1] at key
    have hpos : 0 < a ^ (D - 1) := pow_pos (by linarith) _
    have h1 : 1 / a ^ (D - 1) ≤ D * (a - b) := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith

/-- `Σ_f ≤ 8 D³ L` for `f = fD D` and `n = L ^ D`. -/
theorem sigma_le (hD : 1 ≤ D) : sigmaF (L ^ D) (fD D) ≤ 8 * (D : ℝ) ^ 3 * L := by
  unfold sigmaF
  have step : ∀ s ∈ Icc 1 (L ^ D / 2),
      1 / fD D s ≤ 8 * (D : ℝ) ^ 2 * (1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
    have hpos : 0 < ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) :=
      pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hs1) _) _
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    unfold fD
    calc 1 / max 1 ((((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) / (8 * (D : ℝ) ^ 2))
        ≤ 1 / ((((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) / (8 * (D : ℝ) ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = 8 * (D : ℝ) ^ 2 * (1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) := by field_simp
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  have h1 := sum_inv_rt_le hD (L ^ D / 2)
  have h2 : ((L ^ D / 2 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) ≤ L := by
    have hle : ((L ^ D / 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ D := by
      have : L ^ D / 2 ≤ L ^ D := Nat.div_le_self _ _
      exact_mod_cast this
    calc ((L ^ D / 2 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) ≤ ((L : ℝ) ^ D) ^ ((D : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = L := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc 8 * (D : ℝ) ^ 2 * ∑ s ∈ Icc 1 (L ^ D / 2), 1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)
      ≤ 8 * (D : ℝ) ^ 2 * (D * ((L ^ D / 2 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 8 * (D : ℝ) ^ 2 * (D * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hD0) (by positivity)
    _ = 8 * (D : ℝ) ^ 3 * L := by ring

/-! ## `D`-grid windows are windows -/

theorem adj_gate {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) {x y : Fin (L ^ D)}
    (h : gridDAdj L D x y) : (gateGraph B).Adj x y := by
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, gridDAdj_ne h⟩
  obtain ⟨e, he, hs⟩ := hB.2 x y h
  exact ⟨e, he, hs.symm⟩

theorem reach_zero (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) :
    ∀ k : ℕ, ∀ f : Fin D → Fin L, ∑ i, (f i).1 = k →
      (gateGraph B).Reachable (finFunctionFinEquiv f) (finFunctionFinEquiv fun _ => ⟨0, hL⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    by_cases h0 : ∀ i, (f i).1 = 0
    · have : f = fun _ => ⟨0, hL⟩ := funext fun i => Fin.ext (h0 i)
      rw [this]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      set g := Function.update f i ⟨(f i).1 - 1, by omega⟩ with hg
      have hadj : adjF f g :=
        ⟨i, fun j hj => by simp [hg, Function.update_of_ne hj], Or.inr (by simp [hg]; omega)⟩
      have hsum : ∑ j, (g j).1 + 1 = ∑ j, (f j).1 := by
        rw [← Finset.add_sum_erase _ (fun j => (g j).1) (mem_univ i),
          ← Finset.add_sum_erase _ (fun j => (f j).1) (mem_univ i)]
        have : ∑ j ∈ univ.erase i, (g j).1 = ∑ j ∈ univ.erase i, (f j).1 :=
          sum_congr rfl fun j hj => by simp [hg, Function.update_of_ne (ne_of_mem_erase hj)]
        rw [this]
        simp only [hg, Function.update_self]
        omega
      have hadj' : gridDAdj L D (finFunctionFinEquiv f) (finFunctionFinEquiv g) := by
        rw [gridDAdj_iff]; simpa using hadj
      exact (adj_gate hB hadj').reachable.trans (ih _ (by omega) g rfl)

theorem isWindow_of_gridD (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) : IsWindow B :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨finFunctionFinEquiv fun _ => ⟨0, hL⟩, fun w => by
      have := reach_zero hL hB _ (finFunctionFinEquiv.symm w) rfl
      rw [Equiv.apply_symm_apply] at this
      exact this.symm⟩

/-! ## Assembly -/

theorem hasWindows_gridD (hD : 1 ≤ D) (hL : 2 ≤ L) {M R : ℕ} (S : Fin M → Edge (L ^ D))
    (h : HasWindows S R (IsGridDWindow L D)) :
    HasWindows S R (fun B => IsWindow B ∧ MatchingBound (L ^ D) (fD D) B) :=
  hasWindows_mono (fun B hB => ⟨isWindow_of_gridD (by omega) hB, matchingBound_gridD hD hL B hB⟩) h

theorem bound_gridD (hD : 1 ≤ D) {R : ℕ} {ε : ℝ}
    (hR : 432 * (D : ℝ) ^ 3 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R) :
    54 * sigmaF (L ^ D) (fD D) + 97 * Real.log (((L ^ D : ℕ) : ℝ) ^ 2 / ε) + 510 ≤ R := by
  have h1 := sigma_le (L := L) hD
  have e : ((L ^ D : ℕ) : ℝ) ^ 2 = (L : ℝ) ^ (2 * D) := by push_cast; ring
  rw [e]
  linarith

theorem two_le_pow (hD : 1 ≤ D) (hL : 2 ≤ L) : 2 ≤ L ^ D :=
  hL.trans (le_self_pow (by omega) (by omega))

/-- The digit sum changes by at most one along a grid edge. -/
theorem adjF_pot {f g : Fin D → Fin L} (h : adjF f g) :
    ∑ i, (f i).1 ≤ ∑ i, (g i).1 + 1 ∧ ∑ i, (g i).1 ≤ ∑ i, (f i).1 + 1 := by
  obtain ⟨i, h1, h2⟩ := h
  rw [← Finset.add_sum_erase _ (fun j => (f j).1) (mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (g j).1) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (f j).1 = ∑ j ∈ univ.erase i, (g j).1 :=
    sum_congr rfl fun j hj => by rw [h1 j (ne_of_mem_erase hj)]
  rw [this]
  omega

end StrongDesign.GridD

namespace StrongDesign

open GridD

/-- `D`-dimensional brickwork: `R ≥ 432 D³ L + 97 log(L^(2D)/ε) + 510` grid windows give `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridDBrickwork : GridDBrickwork := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  have hn := two_le_pow hD hL
  have hW' := hasWindows_gridD hD hL S hW
  have hR' := bound_gridD hD hR
  refine ⟨tau_le_3b S (fD D) ε hn hq hε hε1 (admissible_fD _ D) hW' hR',
    tau_le_3b (rev S) (fD D) ε hn hq hε hε1 (admissible_fD _ D) ?_ hR'⟩
  exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, matchingBound_reverse hB.2⟩) hW'

/-- `D`-dimensional brickwork in measurable error. -/
theorem gridDBrickworkMeas : GridDBrickworkMeas := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  exact strongDesignTheoremMeas (L ^ D) q M R S (fD D) ε (two_le_pow hD hL) hq hε hε1 (admissible_fD _ D)
    (hasWindows_gridD hD hL S hW) (bound_gridD hD hR)

/-- The `D`-dimensional grid: depth `R < D (L − 1)` gives `τ(S), τ(S^rev) ≥ 1 − q^{−2}`. -/
theorem gridDLightcone : GridDLightcone := by
  intro L D q M R _ S hq hG hS hR
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hR
    · exact h
  refine tau_ge_of_potential hq hS (fun x => ∑ i, (finFunctionFinEquiv.symm x i).1)
    (fun k => adjF_pot ((gridDAdj_iff _ _).1 (hG k)))
    (y := finFunctionFinEquiv fun _ => ⟨0, hL⟩) (x := finFunctionFinEquiv fun _ => ⟨L - 1, by omega⟩) ?_
  simpa using hR

end StrongDesign
