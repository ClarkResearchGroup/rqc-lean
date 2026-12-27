import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Tracked

/-!
# Small blocks split into single sites

The state of a list of signed blocks is a mixture of unit states in which every small block is replaced by single sites
with random signs, and the other blocks are kept (`dissolve`). The single sites `{i}` of the new partition are exactly
the sites that lie in small blocks.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## Sites in small blocks -/

theorem cell_congr {l : Fin n → Fin n} {i j : Fin n} (h : l i = l j) : cell l i = cell l j := by
  unfold cell
  rw [h]

theorem smallAt_congr (C : ℕ) {l : Fin n → Fin n} {i j : Fin n} (h : l i = l j) : SmallAt C l i ↔ SmallAt C l j := by
  unfold SmallAt
  rw [cell_congr h]

instance (C : ℕ) (l : Fin n → Fin n) (i : Fin n) : Decidable (SmallAt C l i) := by
  unfold SmallAt
  infer_instance

/-- The sites in small blocks. -/
def dust (C : ℕ) (l : Fin n → Fin n) : Finset (Fin n) := univ.filter fun i => SmallAt C l i

/-- The labels of the blocks that are not small. -/
def bigs (C : ℕ) (l : Fin n → Fin n) : Finset (Fin n) := (univ.filter fun i => ¬SmallAt C l i).image l

theorem mem_dust {C : ℕ} {l : Fin n → Fin n} {i : Fin n} : i ∈ dust C l ↔ SmallAt C l i :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem mem_bigs {C : ℕ} {l : Fin n → Fin n} {k : Fin n} : k ∈ bigs C l ↔ ∃ j, ¬SmallAt C l j ∧ l j = k := by
  constructor
  · intro h
    obtain ⟨j, hj, hk⟩ := Finset.mem_image.1 h
    exact ⟨j, (Finset.mem_filter.1 hj).2, hk⟩
  · rintro ⟨j, hj, hk⟩
    exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, hk⟩

theorem image_labels (C : ℕ) (l : Fin n → Fin n) : univ.image l = (dust C l).image l ∪ bigs C l := by
  ext k
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    by_cases hs : SmallAt C l j
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, mem_dust.2 hs, hj⟩)
    · exact Finset.mem_union_right _ (mem_bigs.2 ⟨j, hs, hj⟩)
  · intro h
    rcases Finset.mem_union.1 h with h1 | h1
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
    · obtain ⟨j, -, hj⟩ := mem_bigs.1 h1
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩

theorem disjoint_labels (C : ℕ) (l : Fin n → Fin n) : Disjoint ((dust C l).image l) (bigs C l) := by
  refine Finset.disjoint_left.2 fun k h1 h2 => ?_
  obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 h1
  obtain ⟨j, hj, hjk⟩ := mem_bigs.1 h2
  exact hj ((smallAt_congr C (hik.trans hjk.symm)).1 (mem_dust.1 hi))

/-! ## The factors of the small blocks -/

/-- The factor of the block `k`. -/
def blockPiece (q : ℝ) (X : SLab n) (k : Fin n) (x : Config n) : ℝ := piece q (X.t k, X.fib k) x

/-- The product of the factors of the small blocks. -/
def dustPart (q : ℝ) (C : ℕ) (X : SLab n) (x : Config n) : ℝ :=
  ∏ k ∈ (dust C X.l).image X.l, blockPiece q X k x

/-- The product of the factors of the other blocks. -/
def bigPart (q : ℝ) (C : ℕ) (X : SLab n) (x : Config n) : ℝ := ∏ k ∈ bigs C X.l, blockPiece q X k x

/-- The product of the factors of the single sites with the signs `τ`. -/
def singles (q : ℝ) (C : ℕ) (l : Fin n → Fin n) (τ x : Config n) : ℝ := ∏ i ∈ dust C l, piece q (τ i, {i}) x

theorem labelState_split (q : ℝ) (C : ℕ) (X : SLab n) (x : Config n) :
    labelState q X x = dustPart q C X x * bigPart q C X x := by
  have h1 : labelState q X x = ∏ k ∈ univ.image X.l, blockPiece q X k x := rfl
  have h2 : ∏ k ∈ (dust C X.l).image X.l ∪ bigs C X.l, blockPiece q X k x =
      (∏ k ∈ (dust C X.l).image X.l, blockPiece q X k x) * ∏ k ∈ bigs C X.l, blockPiece q X k x :=
    Finset.prod_union (disjoint_labels C X.l)
  rw [h1, image_labels C X.l]
  exact h2

theorem dustPart_nonneg (hq : 1 < q) (C : ℕ) (X : SLab n) (x : Config n) : 0 ≤ dustPart q C X x :=
  Finset.prod_nonneg fun k _ => piece_nonneg hq (X.t k, X.fib k) x

/-- The factors of the small blocks have mean one. -/
theorem sum_dustPart (hq : 1 < q) (C : ℕ) (X : SLab n) : ∑ y, piWeight q y * dustPart q C X y = 1 := by
  obtain ⟨K, hK⟩ : ∃ K, K = (dust C X.l).image X.l := ⟨_, rfl⟩
  have hcard : ∀ k ∈ K, 1 ≤ (X.fib k).card := by
    intro k hk
    rw [hK] at hk
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
    exact one_le_card_fib X (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩)
  have hB : ∏ k ∈ K, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) ≠ 0 :=
    (Finset.prod_pos fun k hk => one_add_pos hq (X.t k) (hcard k hk)).ne'
  have h := sum_charF_mul_prod q X K ∅ fun k _ => Finset.disjoint_empty_left _
  have h' : ∀ y, piWeight q y * dustPart q C X y =
      piWeight q y * (charF ∅ y * ∏ k ∈ K, (1 + spin (X.t k) * charF (X.fib k) y)) /
        ∏ k ∈ K, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) := by
    intro y
    have h1 : dustPart q C X y = ∏ k ∈ K, (1 + spin (X.t k) * charF (X.fib k) y) /
        (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) := by
      rw [hK]
      rfl
    rw [h1, Finset.prod_div_distrib, charF_empty, one_mul, mul_div_assoc]
  rw [Finset.sum_congr rfl fun y _ => h' y, ← Finset.sum_div, h, Finset.card_empty, pow_zero, one_mul, div_self hB]

/-- The factors of the small blocks depend only on the labels of the sites in small blocks. -/
theorem dustPart_congr (q : ℝ) (C : ℕ) (X : SLab n) {x y : Config n} (h : ∀ i ∈ dust C X.l, x i = y i) :
    dustPart q C X x = dustPart q C X y := by
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hk
  have h1 : charF (X.fib k) x = charF (X.fib k) y := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have h2 : X.l i = X.l j := (SLab.mem_fib.1 hi).trans hjk.symm
    have h3 : i ∈ dust C X.l := mem_dust.2 ((smallAt_congr C h2).2 (mem_dust.1 hj))
    exact congrArg spin (h i h3)
  show (1 + spin (X.t k) * charF (X.fib k) x) / pieceMass q (X.t k, X.fib k) =
    (1 + spin (X.t k) * charF (X.fib k) y) / pieceMass q (X.t k, X.fib k)
  rw [h1]

theorem eq_of_singles_ne_zero (hq : 1 < q) {C : ℕ} {l : Fin n → Fin n} {τ x : Config n}
    (h : singles q C l τ x ≠ 0) : ∀ i ∈ dust C l, x i = τ i := by
  intro i hi
  by_contra hne
  have h1 := siteW_mul_piece hq (τ i) i x
  rw [ite_eq_right hne] at h1
  have h2 : piece q (τ i, {i}) x = 0 := (mul_eq_zero.1 h1).resolve_left (siteW_pos hq (τ i)).ne'
  exact h (Finset.prod_eq_zero hi h2)

/-- The single sites have mean one over the signs. -/
theorem sum_singles (hq : 1 < q) (C : ℕ) (l : Fin n → Fin n) (x : Config n) :
    ∑ τ, piWeight q τ * singles q C l τ x = 1 := by
  have h1 : ∀ τ : Config n, piWeight q τ * singles q C l τ x =
      ∏ i, siteW q (τ i) * (if i ∈ dust C l then piece q (τ i, {i}) x else 1) := by
    intro τ
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => siteW q b * (if i ∈ dust C l then piece q (b, {i}) x else 1))
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ i, ∑ b, siteW q b * (if i ∈ dust C l then piece q (b, {i}) x else 1) = 1 := by
    intro i
    by_cases hi : i ∈ dust C l
    · have h4 : ∀ b, siteW q b * (if i ∈ dust C l then piece q (b, {i}) x else 1) = if x i = b then 1 else 0 := by
        intro b
        rw [ite_eq_left hi]
        exact siteW_mul_piece hq b i x
      rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_ite_eq univ (x i) fun _ => (1 : ℝ)]
      exact ite_eq_left (Finset.mem_univ _)
    · have h4 : ∀ b, siteW q b * (if i ∈ dust C l then piece q (b, {i}) x else 1) = siteW q b := by
        intro b
        rw [ite_eq_right hi, mul_one]
      rw [Finset.sum_congr rfl fun b _ => h4 b, Fintype.sum_bool]
      show (1 + 1 / q) / 2 + (1 + (-1) / q) / 2 = 1
      ring
  calc ∑ τ, piWeight q τ * singles q C l τ x
      = ∑ τ : Config n, ∏ i, siteW q (τ i) * (if i ∈ dust C l then piece q (τ i, {i}) x else 1) :=
        Finset.sum_congr rfl fun τ _ => h1 τ
    _ = ∏ i, ∑ b, siteW q b * (if i ∈ dust C l then piece q (b, {i}) x else 1) := h2.symm
    _ = 1 := Finset.prod_eq_one fun i _ => h3 i

/-- The state as a mixture over the signs of the single sites. -/
theorem labelState_eq_sum (hq : 1 < q) (C : ℕ) (X : SLab n) (x : Config n) :
    labelState q X x = ∑ τ, piWeight q τ * dustPart q C X τ * (singles q C X.l τ x * bigPart q C X x) := by
  have h1 : ∀ τ, piWeight q τ * dustPart q C X τ * (singles q C X.l τ x * bigPart q C X x) =
      dustPart q C X x * bigPart q C X x * (piWeight q τ * singles q C X.l τ x) := by
    intro τ
    by_cases h : singles q C X.l τ x = 0
    · rw [h]
      ring
    · rw [dustPart_congr q C X (eq_of_singles_ne_zero hq h)]
      ring
  rw [Finset.sum_congr rfl fun τ _ => h1 τ, ← Finset.mul_sum, sum_singles hq, mul_one]
  exact labelState_split q C X x

/-! ## The partition -/

theorem exists_finpartition (parts : Finset (Finset (Fin n)))
    (h : ∀ a, ∃ t ∈ parts, a ∈ t ∧ ∀ t' ∈ parts, a ∈ t' → t' = t) (h0 : ∅ ∉ parts) :
    ∃ P : Finpartition (univ : Finset (Fin n)), P.parts = parts := by
  have h1 : ∀ a ∈ (univ : Finset (Fin n)), ∃! t, t ∈ parts ∧ a ∈ t := by
    intro a _
    obtain ⟨t, ht, hat, hu⟩ := h a
    exact ⟨t, ⟨ht, hat⟩, fun t' ht' => hu t' ht'.1 ht'.2⟩
  exact ⟨Finpartition.ofExistsUnique parts (fun p _ => Finset.subset_univ p) h1 h0, rfl⟩

/-- The small blocks replaced by single sites. -/
def looseParts (C : ℕ) (X : SLab n) : Finset (Finset (Fin n)) :=
  (dust C X.l).image (fun i => ({i} : Finset (Fin n))) ∪ (bigs C X.l).image X.fib

theorem mem_looseParts {C : ℕ} {X : SLab n} {R : Finset (Fin n)} :
    R ∈ looseParts C X ↔ (∃ i, SmallAt C X.l i ∧ R = {i}) ∨ ∃ j, ¬SmallAt C X.l j ∧ R = X.fib (X.l j) := by
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h1 | h1
    · obtain ⟨i, hi, hR⟩ := Finset.mem_image.1 h1
      exact Or.inl ⟨i, mem_dust.1 hi, hR.symm⟩
    · obtain ⟨k, hk, hR⟩ := Finset.mem_image.1 h1
      obtain ⟨j, hj, hjk⟩ := mem_bigs.1 hk
      exact Or.inr ⟨j, hj, by rw [hjk]; exact hR.symm⟩
  · intro h
    rcases h with ⟨i, hi, hR⟩ | ⟨j, hj, hR⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, mem_dust.2 hi, hR.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨X.l j, mem_bigs.2 ⟨j, hj, rfl⟩, hR.symm⟩)

theorem fib_eq_cell (X : SLab n) (j : Fin n) : X.fib (X.l j) = cell X.l j := by
  ext s
  exact SLab.mem_fib.trans mem_cell.symm

theorem exists_looseParts (C : ℕ) (X : SLab n) :
    ∃ P : Finpartition (univ : Finset (Fin n)), P.parts = looseParts C X := by
  refine exists_finpartition _ (fun a => ?_) fun h => ?_
  · by_cases ha : SmallAt C X.l a
    · refine ⟨{a}, mem_looseParts.2 (Or.inl ⟨a, ha, rfl⟩), Finset.mem_singleton_self a, fun t' ht' hat => ?_⟩
      rcases mem_looseParts.1 ht' with ⟨i, -, hR⟩ | ⟨j, hj, hR⟩
      · rw [hR] at hat
        rw [hR, Finset.mem_singleton.1 hat]
      · rw [hR] at hat
        exact absurd ((smallAt_congr C (SLab.mem_fib.1 hat)).1 ha) hj
    · refine ⟨X.fib (X.l a), mem_looseParts.2 (Or.inr ⟨a, ha, rfl⟩), SLab.mem_fib.2 rfl, fun t' ht' hat => ?_⟩
      rcases mem_looseParts.1 ht' with ⟨i, hi, hR⟩ | ⟨j, -, hR⟩
      · rw [hR] at hat
        rw [← Finset.mem_singleton.1 hat] at hi
        exact absurd hi ha
      · rw [hR] at hat
        rw [hR, SLab.mem_fib.1 hat]
  · rcases mem_looseParts.1 h with ⟨i, -, hR⟩ | ⟨j, -, hR⟩
    · exact Finset.notMem_empty i (by rw [hR]; exact Finset.mem_singleton_self i)
    · exact Finset.notMem_empty j (by rw [hR]; exact SLab.mem_fib.2 rfl)

/-- Signs of the parts: `τ i` for a single site `i`, and the sign of the block for the others. -/
theorem exists_signs (C : ℕ) (X : SLab n) (τ : Config n) : ∃ ζ : Finset (Fin n) → Bool,
    (∀ i ∈ dust C X.l, ζ {i} = τ i) ∧ ∀ k ∈ bigs C X.l, ζ (X.fib k) = X.t k := by
  refine ⟨fun R => if h : R.Nonempty then (if R.min' h ∈ dust C X.l then τ (R.min' h) else X.t (X.l (R.min' h)))
    else true, fun i hi => ?_, fun k hk => ?_⟩
  · have h : ({i} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty i
    have hm : ({i} : Finset (Fin n)).min' h = i := Finset.mem_singleton.1 (Finset.min'_mem _ h)
    refine (dite_eq_left h).trans ?_
    show (if ({i} : Finset (Fin n)).min' h ∈ dust C X.l then τ (({i} : Finset (Fin n)).min' h) else
      X.t (X.l (({i} : Finset (Fin n)).min' h))) = τ i
    rw [hm]
    exact ite_eq_left hi
  · obtain ⟨j, hj, hjk⟩ := mem_bigs.1 hk
    have h : (X.fib k).Nonempty := ⟨j, SLab.mem_fib.2 hjk⟩
    have hm : X.l ((X.fib k).min' h) = k := SLab.mem_fib.1 (Finset.min'_mem _ h)
    have hnot : (X.fib k).min' h ∉ dust C X.l := fun h1 =>
      hj ((smallAt_congr C (hm.trans hjk.symm)).1 (mem_dust.1 h1))
    refine (dite_eq_left h).trans ?_
    show (if (X.fib k).min' h ∈ dust C X.l then τ ((X.fib k).min' h) else X.t (X.l ((X.fib k).min' h))) = X.t k
    rw [ite_eq_right hnot, hm]

theorem unitState_eq (q : ℝ) {C : ℕ} {X : SLab n} {P : Finpartition (univ : Finset (Fin n))}
    (hP : P.parts = looseParts C X) {τ : Config n} {ζ : Finset (Fin n) → Bool} (h1 : ∀ i ∈ dust C X.l, ζ {i} = τ i)
    (h2 : ∀ k ∈ bigs C X.l, ζ (X.fib k) = X.t k) (x : Config n) :
    unitState q P ζ x = singles q C X.l τ x * bigPart q C X x := by
  have hdisj : Disjoint ((dust C X.l).image fun i => ({i} : Finset (Fin n))) ((bigs C X.l).image X.fib) := by
    refine Finset.disjoint_left.2 fun R hR hR' => ?_
    obtain ⟨i, hi, hiR⟩ := Finset.mem_image.1 hR
    obtain ⟨k, hk, hkR⟩ := Finset.mem_image.1 hR'
    obtain ⟨j, hj, hjk⟩ := mem_bigs.1 hk
    have h3 : i ∈ X.fib k := by
      rw [hkR, ← hiR]
      exact Finset.mem_singleton_self i
    exact hj ((smallAt_congr C ((SLab.mem_fib.1 h3).trans hjk.symm)).1 (mem_dust.1 hi))
  have h3 : ∏ R ∈ (dust C X.l).image (fun i => ({i} : Finset (Fin n))), piece q (ζ R, R) x = singles q C X.l τ x := by
    have h5 : ∏ R ∈ (dust C X.l).image (fun i => ({i} : Finset (Fin n))), piece q (ζ R, R) x =
        ∏ i ∈ dust C X.l, piece q (ζ {i}, {i}) x := Finset.prod_image fun a _ b _ h => Finset.singleton_injective h
    rw [h5]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [h1 i hi]
  have h4 : ∏ R ∈ (bigs C X.l).image X.fib, piece q (ζ R, R) x = bigPart q C X x := by
    have hinj : ∀ a ∈ bigs C X.l, ∀ b ∈ bigs C X.l, X.fib a = X.fib b → a = b := by
      intro a ha b _ h
      obtain ⟨j, -, hj⟩ := mem_bigs.1 ha
      have h5 : j ∈ X.fib a := SLab.mem_fib.2 hj
      rw [h] at h5
      exact hj.symm.trans (SLab.mem_fib.1 h5)
    have h5 : ∏ R ∈ (bigs C X.l).image X.fib, piece q (ζ R, R) x =
        ∏ k ∈ bigs C X.l, piece q (ζ (X.fib k), X.fib k) x := Finset.prod_image fun a ha b hb h => hinj a ha b hb h
    rw [h5]
    refine Finset.prod_congr rfl fun k hk => ?_
    show piece q (ζ (X.fib k), X.fib k) x = piece q (X.t k, X.fib k) x
    rw [h2 k hk]
  have h5 : unitState q P ζ x = ∏ R ∈ P.parts, piece q (ζ R, R) x := rfl
  rw [h5, hP, looseParts, Finset.prod_union hdisj, h3, h4]

/-- **The state of signed blocks as a mixture of unit states whose small parts are single sites.** -/
theorem dissolve (hq : 1 < q) (hn : 2 ≤ n) {C : ℕ} (hC : 2 ≤ C) (X : SLab n) :
    ∃ (w : Config n → ℝ) (P : Finpartition (univ : Finset (Fin n))) (ζ : Config n → Finset (Fin n) → Bool),
      (∀ τ, 0 ≤ w τ) ∧ ∑ τ, w τ = 1 ∧ (∀ x, labelState q X x = ∑ τ, w τ * unitState q P (ζ τ) x) ∧
      (∀ R ∈ P.parts, R.card = 1 ∨ C ≤ R.card ∨ R = univ) ∧ ∀ i, {i} ∈ P.parts → SmallAt C X.l i := by
  obtain ⟨P, hP⟩ := exists_looseParts C X
  choose ζ hζ1 hζ2 using exists_signs C X
  refine ⟨fun τ => piWeight q τ * dustPart q C X τ, P, ζ,
    fun τ => mul_nonneg (piWeight_pos hq τ).le (dustPart_nonneg hq C X τ), sum_dustPart hq C X, fun x => ?_,
    fun R hR => ?_, fun i hi => ?_⟩
  · rw [labelState_eq_sum hq C X x]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [unitState_eq q hP (hζ1 τ) (hζ2 τ) x]
  · rw [hP] at hR
    rcases mem_looseParts.1 hR with ⟨i, -, h⟩ | ⟨j, hj, h⟩
    · rw [h]
      exact Or.inl (Finset.card_singleton i)
    · rw [h, fib_eq_cell]
      by_cases hu : cell X.l j = univ
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl (not_lt.1 fun h1 => hj ⟨h1, hu⟩))
  · rw [hP] at hi
    rcases mem_looseParts.1 hi with ⟨i', hi', h⟩ | ⟨j, hj, h⟩
    · rw [Finset.singleton_injective h]
      exact hi'
    · exfalso
      rw [fib_eq_cell] at h
      have h1 : (cell X.l j).card = 1 := by rw [← h, Finset.card_singleton]
      refine hj ⟨by rw [h1]; exact hC, fun hu => ?_⟩
      rw [hu, Finset.card_univ, Fintype.card_fin] at h1
      omega

end BlockEquilibration.Collision

end
