import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Dissolve

/-!
# Small blocks are rare

`looseRare_words`: for every `c`, `η > 0` there is a number `t` that depends on `q`, `c`, `η` only such that after `t`
connected words, from every start, the density is a mixture of unit states with parts of at least `c` sites and rare
single sites.

The words are divided into a first part, after which the labels have almost forgotten the start, and a second part. The
block chain is started from single sites with the labels after the first part.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## The first part of the words -/

/-- The value at `a` after the reversed words forgets `a`. -/
theorem good_reverse (hq : 1 < q) (a : Config n) {Ws : List (List (Gate n))} (hW : ∀ W ∈ Ws, ConnectedWord W) :
    Good q (signCost q * forgetRate q ^ Ws.length) (1 + signCost q)
      ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q Ws.flatten.reverse) := by
  have h1 : ∀ W ∈ (Ws.map List.reverse).reverse, ConnectedWord W := by
    intro W h
    obtain ⟨W', hW', hrev⟩ := List.mem_map.1 (List.mem_reverse.1 h)
    rw [← hrev]
    exact connectedWord_reverse (hW W' hW')
  have h2 := good_words hq a h1
  rw [List.length_reverse, List.length_map, ← List.reverse_flatten] at h2
  exact h2

/-- The probability of the labels `b` after the word `S`, from `a`. -/
def endLaw (q : ℝ) (S : List (Gate n)) (a b : Config n) : ℝ := piWeight q b * act q S (pointDensity q a) b

theorem endLaw_nonneg (hq : 1 < q) (S : List (Gate n)) (a b : Config n) : 0 ≤ endLaw q S a b :=
  mul_nonneg (piWeight_pos hq b).le (act_nonneg hq S (pointDensity_nonneg hq a) b)

theorem sum_endLaw_mul (hq : 1 < q) (S : List (Gate n)) (a : Config n) (f : Config n → ℝ) :
    ∑ b, endLaw q S a b * f b = ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q S.reverse) f := by
  have h1 : ∀ b, endLaw q S a b * f b = piWeight q b * (f b * act q S (pointDensity q a) b) := by
    intro b
    unfold endLaw
    ring
  have h2 : ∑ b, endLaw q S a b * f b = act q S.reverse f a := by
    rw [Finset.sum_congr rfl fun b _ => h1 b, sum_mul_act, sum_mul_pointDensity hq]
  exact h2

/-- The density after `S ++ T` is the mean over the labels after `S` of the densities after `T`. -/
theorem act_append_point (hq : 1 < q) (S T : List (Gate n)) (a x : Config n) :
    act q (S ++ T) (pointDensity q a) x = ∑ b, endLaw q S a b * act q T (pointDensity q b) x := by
  have h1 : act q S (pointDensity q a) = ∑ b, endLaw q S a b • pointDensity q b :=
    eq_sum_pointDensity hq (act q S (pointDensity q a))
  have h2 : act q T (act q S (pointDensity q a)) = ∑ b, endLaw q S a b • act q T (pointDensity q b) := by
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun b _ => map_smul (act q T) (endLaw q S a b) (pointDensity q b)
  have h3 : act q (S ++ T) (pointDensity q a) x = ∑ b, (endLaw q S a b • act q T (pointDensity q b)) x := by
    rw [act_append, h2, Finset.sum_apply]
  exact h3

/-! ## Many sites in small blocks -/

/-- One site from each block that meets `Z`. -/
theorem exists_reps {C : ℕ} {l : Fin n → Fin n} {Z : Finset (Fin n)} (h : ∀ z ∈ Z, SmallAt C l z) :
    ∃ Z' ⊆ Z, (∀ a ∈ Z', ∀ a' ∈ Z', a ≠ a' → l a ≠ l a') ∧ Z.card ≤ C * Z'.card := by
  refine ⟨Z.filter fun i => ∀ j ∈ Z, l j = l i → i ≤ j, Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha a' ha' hne hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha'
    exact hne (le_antisymm (h2 a' h3 hl.symm) (h4 a h1 hl))
  · have h1 : Z.card ≤ C * ((Z.filter fun i => ∀ j ∈ Z, l j = l i → i ≤ j).image l).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := l) (fun x hx => ?_) C fun b hb => ?_
      · have hne : (Z.filter fun j => l j = l x).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
        obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Z.filter fun j => l j = l x) (fun j => j) hne
        obtain ⟨hmZ, hml⟩ := Finset.mem_filter.1 hm
        refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hmZ, fun j hj hjm => ?_⟩, hml⟩
        exact hmin j (Finset.mem_filter.2 ⟨hj, hjm.trans hml⟩)
      · obtain ⟨i, hi, hib⟩ := Finset.mem_image.1 hb
        have hs := h i (Finset.mem_filter.1 hi).1
        refine le_trans (Finset.card_le_card fun s hs' => ?_) hs.1.le
        exact mem_cell.2 ((Finset.mem_filter.1 hs').2.trans hib.symm)
    exact h1.trans (Nat.mul_le_mul_left C Finset.card_image_le)

/-- If sites in different small blocks are rare, then many sites in small blocks are rare. The labels `l` are random
with the weights `v`. -/
theorem rare_of_apart {Ψ : Type*} [Fintype Ψ] {v : Ψ → ℝ} (hv : ∀ p, 0 ≤ v p) (l : Ψ → Fin n → Fin n) (C : ℕ)
    {X K δ : ℝ} (hK : 0 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X * δ ^ C)
    (h : ∀ Z' : Finset (Fin n), X ^ Z'.card *
      ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p ≤ K) (Z : Finset (Fin n)) :
    ∑ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * v p ≤ 2 ^ Z.card * (K * δ ^ Z.card) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = Z.powerset.filter fun Z' => Z.card ≤ C * Z'.card := ⟨_, rfl⟩
  have h1 : ∀ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * v p ≤
      ∑ Z' ∈ F, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p := by
    intro p
    have hnn : ∀ Z' ∈ F, 0 ≤ indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p :=
      fun Z' _ => mul_nonneg (indic_nonneg _) (hv p)
    by_cases hs : ∀ z ∈ Z, SmallAt C (l p) z
    · obtain ⟨Z', hZ', hinj, hcard⟩ := exists_reps hs
      have hmem : Z' ∈ F := by
        rw [hF]
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hZ', hcard⟩
      have hap : SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n)) :=
        ⟨fun a a' haa => hinj a a.2 a' a'.2 fun h2 => haa (Subtype.ext h2), fun a => hs a (hZ' a.2)⟩
      have h2 := Finset.single_le_sum (f := fun Z' : Finset (Fin n) =>
        indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p) hnn hmem
      refine le_trans (le_of_eq ?_) h2
      show indic (∀ z ∈ Z, SmallAt C (l p) z) * v p =
        indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p
      rw [indic_of hs, indic_of hap]
    · rw [indic_of_not hs, zero_mul]
      exact Finset.sum_nonneg hnn
  have h2 : ∀ Z' ∈ F, ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p ≤
      K * δ ^ Z.card := by
    intro Z' hZ'
    rw [hF] at hZ'
    have hcard := (Finset.mem_filter.1 hZ').2
    have h3 := h Z'
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p :=
      ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (indic_nonneg _) (hv p)
    rw [← hS] at h3 ⊢
    have h4 : 1 ≤ (X * δ ^ C) ^ Z'.card := one_le_pow₀ hX
    calc S ≤ S * (X * δ ^ C) ^ Z'.card := le_mul_of_one_le_right hS0 h4
      _ = X ^ Z'.card * S * δ ^ (C * Z'.card) := by
          rw [mul_pow X (δ ^ C), ← pow_mul δ]
          ring
      _ ≤ K * δ ^ (C * Z'.card) := mul_le_mul_of_nonneg_right h3 (pow_nonneg hδ0.le _)
      _ ≤ K * δ ^ Z.card := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1 hcard) hK
  have hFcard : F.card ≤ 2 ^ Z.card := by
    rw [hF]
    exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_powerset Z))
  have hFcard' : (F.card : ℝ) ≤ 2 ^ Z.card := by exact_mod_cast hFcard
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul F _ (K * δ ^ Z.card) h2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hFcard' (mul_nonneg hK (pow_nonneg hδ0.le _))

/-- The probability that all sites of `Z` lie in small blocks. -/
theorem rare_sum (hq : 1 < q) {ε b K δ : ℝ} (hε : 0 ≤ ε) (hb : 1 ≤ b) (hb1 : b * growRate q * (1 + ε) ^ 2 ≤ 1)
    (hK : 0 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (h : Good q ε K Λ) (C : ℕ)
    {Ws : List (List (Gate n))} (hW : ∀ W ∈ Ws, ConnectedWord W)
    (hδ : 1 ≤ b ^ Ws.length * shrink q ^ C * δ ^ C) (Z : Finset (Fin n)) :
    ∑ ω, indic (∀ z ∈ Z, SmallAt C (endLabels Ws.flatten ω id) z) * Λ (chance q Ws.flatten ω) ≤
      2 ^ Z.card * (K * δ ^ Z.card) := by
  have hΛ : ∀ ω, 0 ≤ Λ (chance q Ws.flatten ω) := fun ω =>
    h.nonneg (chance q Ws.flatten ω) (chance_nonneg hq Ws.flatten ω)
  refine rare_of_apart hΛ (fun ω => endLabels Ws.flatten ω id) C hK hδ0 hδ1 hδ (fun Z' => ?_) Z
  have h1 := tracked_prob hq hε hb hb1 hK h (fun i : {i // i ∈ Z'} => (i : Fin n)) C hW
  rw [Fintype.card_coe] at h1
  exact h1

/-! ## The number of words -/

/-- The lengths of the two parts depend on `q`, `C` and `δ` only. -/
theorem exists_lengths (hq : 1 < q) (C : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (t₀ t₁ : ℕ) (b : ℝ), 1 ≤ b ∧
    b * growRate q * (1 + signCost q * forgetRate q ^ t₀) ^ 2 ≤ 1 ∧ 1 ≤ b ^ t₁ * shrink q ^ C * δ ^ C := by
  have hr := signCost_pos hq
  have hg0 := growRate_pos hq
  have hg1 := growRate_lt_one hq
  obtain ⟨hρ0, hρ1⟩ := forgetRate_bounds hq
  have hpos : 0 < (1 - growRate q) / 4 / signCost q := div_pos (div_pos (by linarith) four_pos) hr
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one hpos hρ1
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = signCost q * forgetRate q ^ t₀ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hεdef]
    exact mul_nonneg hr.le (pow_nonneg hρ0.le _)
  have hε1 : ε < (1 - growRate q) / 4 := by
    have h1 := (lt_div_iff₀ hr).1 ht₀
    rw [hεdef, mul_comm]
    exact h1
  have hs0 : 0 < growRate q * (1 + ε) ^ 2 := mul_pos hg0 (pow_pos (by linarith) 2)
  have hs1 : growRate q * (1 + ε) ^ 2 < 1 := by
    have h1 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0
    have h2 : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by
      have h3 : (1 + ε) ^ 2 = 1 + 2 * ε + ε * ε := by ring
      linarith
    have h4 : growRate q * (1 + ε) ^ 2 ≤ growRate q * (1 + 3 * ε) := mul_le_mul_of_nonneg_left h2 hg0.le
    have h5 : growRate q * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hg1.le hε0
    have h6 : growRate q * (1 + 3 * ε) = growRate q + 3 * (growRate q * ε) := by ring
    linarith
  have hθ : 0 < shrink q ^ C * δ ^ C := mul_pos (pow_pos (shrink_pos hq) C) (pow_pos hδ C)
  obtain ⟨t₁, ht₁⟩ := exists_pow_lt_of_lt_one hθ hs1
  refine ⟨t₀, t₁, (growRate q * (1 + ε) ^ 2)⁻¹, (one_le_inv₀ hs0).2 hs1.le, ?_, ?_⟩
  · rw [← hεdef, mul_assoc]
    exact le_of_eq (inv_mul_cancel₀ hs0.ne')
  · have h1 : 0 < (growRate q * (1 + ε) ^ 2) ^ t₁ := pow_pos hs0 t₁
    rw [inv_pow, mul_assoc]
    calc (1 : ℝ) = ((growRate q * (1 + ε) ^ 2) ^ t₁)⁻¹ * (growRate q * (1 + ε) ^ 2) ^ t₁ :=
          (inv_mul_cancel₀ h1.ne').symm
      _ ≤ ((growRate q * (1 + ε) ^ 2) ^ t₁)⁻¹ * (shrink q ^ C * δ ^ C) :=
          mul_le_mul_of_nonneg_left ht₁.le (inv_nonneg.2 h1.le)

/-! ## The mixture -/

private theorem sum_triple {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (F : A → B → D → ℝ) :
    ∑ p : A × B × D, F p.1 p.2.1 p.2.2 = ∑ a, ∑ b, ∑ d, F a b d := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_prod_type fun p : B × D => F a p.1 p.2

/-- A mixture of label states, over start labels `b` with weights `E b` and events `p` with weights `u p b`, in which
the blocks depend on `p` only: if many sites in small blocks are rare, the small blocks can be split into rare single
sites. -/
theorem looseRare_of_mixture (hq : 1 < q) (hn : 2 ≤ n) {c C : ℕ} (hC : 2 ≤ C) (hcC : c ≤ C) {η : ℝ} {Ψ : Type}
    [Fintype Ψ] (l : Ψ → Fin n → Fin n) {E : Config n → ℝ} {u : Ψ → Config n → ℝ} {X : Ψ → Config n → SLab n}
    (hl : ∀ p b, (X p b).l = l p) (hE : ∀ b, 0 ≤ E b) (hu : ∀ p b, 0 ≤ u p b) {f : Config n → ℝ}
    (hone : ∑ b, E b * ∑ p, u p b = 1) (hf : ∀ x, f x = ∑ b, E b * ∑ p, u p b * labelState q (X p b) x)
    (H : ∀ Z : Finset (Fin n), ∑ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * ∑ b, E b * u p b ≤ η ^ Z.card) :
    LooseRare q c η f := by
  choose w P ζ hw0 hw1 hstate hparts hsmall using
    fun (b : Config n) (p : Ψ) => dissolve hq hn hC (X p b)
  refine ⟨Config n × Ψ × Config n, inferInstance, fun r => E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2),
    fun r => P r.1 r.2.1, fun r => ζ r.1 r.2.1 r.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact mul_nonneg (hE r.1) (mul_nonneg (hu r.2.1 r.1) (hw0 _ _ _))
  · -- total weight
    refine (sum_triple fun (b : Config n) (p : Ψ) (τ : Config n) => E b * (u p b * w b p τ)).trans ?_
    have h1 : ∀ b, ∑ p, ∑ τ, E b * (u p b * w b p τ) = E b * ∑ p, u p b := by
      intro b
      have h2 : ∀ p, ∑ τ, E b * (u p b * w b p τ) = E b * u p b := by
        intro p
        rw [← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ => h1 b]
    exact hone
  · -- the density
    intro x
    refine Eq.symm ((sum_triple fun (b : Config n) (p : Ψ) (τ : Config n) =>
      E b * (u p b * w b p τ) * unitState q (P b p) (ζ b p τ) x).trans ?_)
    rw [hf x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hstate b p x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  · intro r R hR
    rcases hparts r.1 r.2.1 R hR with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hcC.trans h))
    · exact Or.inr (Or.inr h)
  · -- single sites
    intro Z
    rw [Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum (g := fun r : Config n × Ψ × Config n =>
      indic (∀ z ∈ Z, SmallAt C (l r.2.1) z) * (E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2))) fun r _ => ?_) ?_
    · have h0 : 0 ≤ E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2) :=
        mul_nonneg (hE r.1) (mul_nonneg (hu r.2.1 r.1) (hw0 _ _ _))
      by_cases hz : ∀ z ∈ Z, {z} ∈ (P r.1 r.2.1).parts
      · have h2 : ∀ z ∈ Z, SmallAt C (l r.2.1) z := by
          intro z hzZ
          have h3 := hsmall r.1 r.2.1 z (hz z hzZ)
          rw [hl] at h3
          exact h3
        refine le_trans (le_of_eq (ite_eq_left hz)) (le_of_eq ?_)
        show E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2) =
          indic (∀ z ∈ Z, SmallAt C (l r.2.1) z) * (E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2))
        rw [indic_of h2, one_mul]
      · exact le_trans (le_of_eq (ite_eq_right hz)) (mul_nonneg (indic_nonneg _) h0)
    refine le_trans (le_of_eq ?_) (H Z)
    refine (sum_triple fun (b : Config n) (p : Ψ) (τ : Config n) =>
      indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * (u p b * w b p τ))).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h4 : ∀ b, ∑ τ, indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * (u p b * w b p τ)) =
        indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * u p b) := by
      intro b
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
    rw [Finset.sum_congr rfl fun b _ => h4 b, ← Finset.mul_sum]

/-- The density after `S ++ T` is a mixture of unit states with large parts, in which the sites of `Z` are single only
if all of them lie in small blocks. -/
theorem looseRare_append (hq : 1 < q) (hn : 2 ≤ n) {c C : ℕ} (hC : 2 ≤ C) (hcC : c ≤ C) {η : ℝ}
    (S T : List (Gate n)) (a : Config n)
    (H : ∀ Z : Finset (Fin n), ∑ ω, indic (∀ z ∈ Z, SmallAt C (endLabels T ω id) z) *
      ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q S.reverse) (chance q T ω) ≤ η ^ Z.card) :
    LooseRare q c η (act q (S ++ T) (pointDensity q a)) := by
  refine looseRare_of_mixture hq hn hC hcC (fun ω : Outs T => endLabels T ω id) (E := endLaw q S a)
    (u := fun ω b => chance q T ω b) (X := fun ω b => endLab T ω (SLab.init b))
    (fun ω b => endLab_l T ω (SLab.init b)) (endLaw_nonneg hq S a) (fun ω b => chance_nonneg hq T ω b) ?_
    (fun x => ?_) fun Z => ?_
  · -- total weight
    have h1 : ∀ b, endLaw q S a b * ∑ ω, chance q T ω b = endLaw q S a b * 1 := fun b =>
      congrArg (fun z : ℝ => endLaw q S a b * z) (sum_chance hq T b)
    have h2 : ∑ b, endLaw q S a b * 1 = act q S.reverse (fun _ => 1) a := sum_endLaw_mul hq S a fun _ => 1
    refine (Finset.sum_congr rfl fun b _ => h1 b).trans (h2.trans ?_)
    rw [act_one hq]
  · -- the density
    refine (act_append_point hq S T a x).trans ?_
    exact Finset.sum_congr rfl fun b _ => congrArg (fun z : ℝ => endLaw q S a b * z) (act_point hq T b x)
  · -- single sites
    have h1 : ∀ ω : Outs T, indic (∀ z ∈ Z, SmallAt C (endLabels T ω id) z) * ∑ b, endLaw q S a b * chance q T ω b =
        indic (∀ z ∈ Z, SmallAt C (endLabels T ω id) z) *
          ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q S.reverse) (chance q T ω) := fun ω =>
      congrArg (fun z : ℝ => indic (∀ z ∈ Z, SmallAt C (endLabels T ω id) z) * z)
        (sum_endLaw_mul hq S a (chance q T ω))
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => h1 ω)) (H Z)

/-- **Small blocks are rare.** -/
theorem looseRare_words {q : ℝ} (hq : 2 ≤ q) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, ∀ (n : ℕ) (Ws : List (List (Gate n))), 2 ≤ n → Ws.length = t → (∀ W ∈ Ws, ConnectedWord W) →
      ∀ a : Config n, LooseRare q c η (act q Ws.flatten (pointDensity q a)) := by
  have hq1 : 1 < q := by linarith
  have hr := signCost_pos hq1
  have hK0 : 0 < 2 * (1 + signCost q) := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (η / (2 * (1 + signCost q))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (div_pos hη hK0)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδη : δ * (2 * (1 + signCost q)) ≤ η := by
    have h1 : δ ≤ η / (2 * (1 + signCost q)) := by
      rw [hδdef]
      exact min_le_right _ _
    exact (le_div_iff₀ hK0).1 h1
  obtain ⟨t₀, t₁, b, hb, hb1, hb2⟩ := exists_lengths hq1 (c + 2) hδ0
  refine ⟨t₀ + t₁, fun n Ws hn hlen hW a => ?_⟩
  have hsplit : Ws.flatten = (Ws.take t₀).flatten ++ (Ws.drop t₀).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hW1 : ∀ W ∈ Ws.take t₀, ConnectedWord W := fun W h => hW W (List.mem_of_mem_take h)
  have hW2 : ∀ W ∈ Ws.drop t₀, ConnectedWord W := fun W h => hW W (List.mem_of_mem_drop h)
  have hl1 : (Ws.take t₀).length = t₀ := by
    rw [List.length_take, hlen]
    exact Nat.min_eq_left (Nat.le_add_right t₀ t₁)
  have hl2 : (Ws.drop t₀).length = t₁ := by
    rw [List.length_drop, hlen]
    exact Nat.add_sub_cancel_left t₀ t₁
  have hgood := good_reverse hq1 a hW1
  rw [hl1] at hgood
  have hε : 0 ≤ signCost q * forgetRate q ^ t₀ := mul_nonneg hr.le (pow_nonneg (forgetRate_bounds hq1).1.le _)
  rw [← hl2] at hb2
  rw [hsplit]
  refine looseRare_append hq1 hn (C := c + 2) (Nat.le_add_left 2 c) (Nat.le_add_right c 2) _ _ a fun Z => ?_
  rcases Finset.eq_empty_or_nonempty Z with hZ | hZ
  · -- no condition: the total probability
    have h1 : ∀ ω : Outs (Ws.drop t₀).flatten,
        indic (∀ z ∈ Z, SmallAt (c + 2) (endLabels (Ws.drop t₀).flatten ω id) z) *
          ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q (Ws.take t₀).flatten.reverse)
            (chance q (Ws.drop t₀).flatten ω) =
        ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q (Ws.take t₀).flatten.reverse)
            (chance q (Ws.drop t₀).flatten ω) := by
      intro ω
      have h2 : ∀ z ∈ Z, SmallAt (c + 2) (endLabels (Ws.drop t₀).flatten ω id) z := by
        intro z hz
        rw [hZ] at hz
        exact absurd hz (Finset.notMem_empty z)
      rw [indic_of h2, one_mul]
    have h3 : ∑ ω, chance q (Ws.drop t₀).flatten ω = fun _ : Config n => (1 : ℝ) := by
      funext b'
      rw [Finset.sum_apply]
      exact sum_chance hq1 _ b'
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, ← map_sum, h3, hZ, Finset.card_empty, pow_zero]
    refine le_of_eq ?_
    show act q (Ws.take t₀).flatten.reverse (fun _ => 1) a = 1
    rw [act_one hq1]
  · have hm : Z.card ≠ 0 := (Finset.card_pos.2 hZ).ne'
    refine (rare_sum hq1 hε hb hb1 (by linarith) hδ0 hδ1 hgood (c + 2) hW2 hb2 Z).trans ?_
    have h1 : 1 + signCost q ≤ (1 + signCost q) ^ Z.card := le_self_pow₀ (by linarith) hm
    calc 2 ^ Z.card * ((1 + signCost q) * δ ^ Z.card)
        ≤ 2 ^ Z.card * ((1 + signCost q) ^ Z.card * δ ^ Z.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (pow_nonneg hδ0.le _)) (pow_nonneg zero_le_two _)
      _ = (δ * (2 * (1 + signCost q))) ^ Z.card := by
          rw [mul_pow δ, mul_pow (2 : ℝ)]
          ring
      _ ≤ η ^ Z.card := pow_le_pow_left₀ (mul_nonneg hδ0.le hK0.le) hδη _

end BlockEquilibration.Collision

end
