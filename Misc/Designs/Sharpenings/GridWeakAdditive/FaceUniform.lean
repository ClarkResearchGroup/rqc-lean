import Misc.Designs.Sharpenings.GridWeakAdditive.FaceDefs
import Misc.Designs.Sharpenings.TorusWeakRel.Values

/-!
# One constant for all starting sets

* **`exists_uniform`**: a bound `C₂ q ^ |A| ρ ^ P` on the weight over `P` periods near sides gives a bound `C ρ ^ P`
  with one constant for all sets. Large sets lose the factor `ρ` in one period.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open StrongKDesign (layerStep)
open TorusWeak (run ne hop Paired cf mem_cf vals)

open private step_le vals_le run_vals_le from Misc.Designs.Sharpenings.TorusWeakRel.Values

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- At the largest coordinate the other parity pairs upwards, also at a side. -/
private theorem up_of_down (J : Finset (Fin D)) (j : Fin D) {p p' : Fin 2} (hp : p ≠ p') {y : Fin D → ℤ}
    (hy : j ∈ J → 0 ≤ y j) (h : facePartner J j p y j ≤ y j) : facePartner J j p' y j = y j + 1 := by
  have h6 : p.1 ≠ p'.1 := fun h => hp (Fin.ext h)
  have h7 : p.1 < 2 := p.2
  have h8 : p'.1 < 2 := p'.2
  rw [facePartner_self] at h ⊢
  by_cases hj : j ∈ J
  · have h0 := hy hj
    rw [ite_eq_left hj] at h ⊢
    simp only [halfStep, lineStep, Fin.ext_iff, Fin.val_one] at h ⊢
    split_ifs at h ⊢ <;> omega
  · rw [ite_eq_right hj] at h ⊢
    simp only [lineStep] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- One block in the direction `j ≠ i`: each value of the coordinate `i` has a conflict in one of the two layers. -/
private theorem vals_le_conf {J : Finset (Fin D)} {i j : Fin D} (hij : i ≠ j) {p p' : Fin 2} (hp : p ≠ p')
    {A S : Finset (Fin D → ℤ)} (hJ : InFace J A) (hS : S ⊆ cf (facePartner J j p) A) :
    vals i A - (cf (facePartner J j p) A).card ≤
      (cf (facePartner J j p') ((A \ cf (facePartner J j p) A) ∪ S ∪ S.image (facePartner J j p))).card := by
  obtain ⟨B, hB⟩ : ∃ B, B = (A \ cf (facePartner J j p) A) ∪ S ∪ S.image (facePartner J j p) := ⟨_, rfl⟩
  rw [← hB]
  have h1 : vals i A ≤ vals i (cf (facePartner J j p') B) + (cf (facePartner J j p) A).card := by
    refine vals_le fun x hx => ?_
    by_cases hno : ∃ y ∈ cf (facePartner J j p) A, y i = x i
    · obtain ⟨y, hy, hyx⟩ := hno
      exact ⟨y, Or.inr hy, hyx⟩
    have hA : ∀ y ∈ A, y i = x i → facePartner J j p y ∈ A := fun y hy hyx => by
      by_contra h
      exact hno ⟨y, mem_cf.2 ⟨hy, h⟩, hyx⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (A.filter fun y => y i = x i) (fun y => y j)
      ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    obtain ⟨hyA, hyx⟩ := Finset.mem_filter.1 hy
    have hle : ∀ z ∈ A, z i = x i → z j ≤ y j := fun z hz hzx => hmax z (Finset.mem_filter.2 ⟨hz, hzx⟩)
    -- the first layer does not pair `y` upwards, so the second one does
    have h2 : facePartner J j p y j ≤ y j :=
      hle _ (hA y hyA hyx) ((facePartner_of_ne J p y hij).trans hyx)
    have h3 : facePartner J j p' y j = y j + 1 := up_of_down J j hp (hJ y hyA j) h2
    have h4 : facePartner J j p' y i = x i := (facePartner_of_ne J p' y hij).trans hyx
    have h5 : facePartner J j p' y ∉ A := fun h => by
      have h6 := hle _ h h4
      omega
    refine ⟨y, Or.inl (mem_cf.2 ⟨?_, fun h => ?_⟩), hyx⟩
    · rw [hB]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.2 ⟨hyA, fun h => hno ⟨y, h, hyx⟩⟩))
    · rw [hB] at h
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact h5 (Finset.mem_sdiff.1 h).1
        · exact h5 (mem_cf.1 (hS h)).1
      · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h
        exact hno ⟨z, hS hz, ((facePartner_of_ne J p z hij).symm.trans (congrFun hzy i)).trans h4⟩
  have h2 : vals i (cf (facePartner J j p') B) ≤ (cf (facePartner J j p') B).card := Finset.card_image_le
  omega

private theorem block_le {J : Finset (Fin D)} {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) {a : ℕ}
    (h : (σ (a + 1)).1 = (σ a).1) (h' : (σ a).2 ≠ (σ (a + 1)).2) {i : Fin D} (hi : i ≠ (σ a).1)
    {A : Finset (Fin D → ℤ)} (hJ : InFace J A) :
    run c (faceDirs J σ a 2) (fun _ => 1) A ≤ (2 * c) ^ vals i A := by
  have e : faceDirs J σ a 2 =
      [facePartner J (σ a).1 (σ a).2, facePartner J (σ (a + 1)).1 (σ (a + 1)).2] := rfl
  rw [e, h]
  change layerStep c (facePartner J (σ a).1 (σ a).2)
    (layerStep c (facePartner J (σ a).1 (σ (a + 1)).2) fun _ => 1) A ≤ _
  refine step_le hc h2 _ _ fun S hS => ?_
  rw [TorusWeak.step_one]
  exact pow_le_pow_of_le_one (by linarith only [hc]) h2 (vals_le_conf hi h' hJ hS)

/-- Every value of a coordinate costs a conflict, also near sides. -/
private theorem mass_le (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (J : Finset (Fin D)) {T : ℕ} (hT : 4 ≤ T)
    (i : Fin D) {A : Finset (Fin D → ℤ)} (hJ : InFace J A) :
    run (hop q) (faceDirs J σ 0 T) (fun _ => 1) A ≤ (2 * hop q) ^ vals i A := by
  have hc : 0 ≤ hop q := (TorusWeak.hop_pos hq).le
  have h2 : 2 * hop q ≤ 1 := (TorusWeak.two_hop_le hq).trans (by norm_num)
  have e1 : (σ (0 + 1)).1 = (σ 0).1 := hσ.pair 0
  have e2 : (σ (0 + 2 + 1)).1 = (σ (0 + 2)).1 := hσ.pair 1
  have p1 : (σ 0).2 ≠ (σ (0 + 1)).2 := (GridWeak.order_block hD hσ.brick hσ.pair 0).1
  have p2 : (σ (0 + 2)).2 ≠ (σ (0 + 2 + 1)).2 := (GridWeak.order_block hD hσ.brick hσ.pair 1).1
  have hne : (σ 0).1 ≠ (σ (0 + 2)).1 := (GridWeak.order_block hD hσ.brick hσ.pair 0).2
  obtain ⟨S, rfl⟩ : ∃ S, T = 2 + (2 + S) := ⟨T - 4, by omega⟩
  rw [faceDirs_add J σ 0 2 (2 + S), TorusWeak.run_append]
  by_cases hi : i = (σ 0).1
  · -- the second block has another direction
    have h3 : ∀ B : Finset (Fin D → ℤ), InFace J B →
        run (hop q) (faceDirs J σ (0 + 2) (2 + S)) (fun _ => 1) B ≤ (2 * hop q) ^ vals i B := fun B hB => by
      rw [faceDirs_add J σ (0 + 2) 2 S, TorusWeak.run_append]
      refine le_trans (TorusWeak.run_mono hc _ (g := fun _ => 1) (TorusWeak.run_one_le hc h2 _) B) ?_
      exact block_le (a := 0 + 2) hc h2 e2 p2 (fun h => hne (hi.symm.trans h)) hB
    exact le_trans (run_mono_on hc _ (faceDirs_nonneg J σ 0 2) h3 A hJ) (run_vals_le hc h2 i _ A)
  · refine le_trans (TorusWeak.run_mono hc _ (g := fun _ => 1) (TorusWeak.run_one_le hc h2 _) A) ?_
    exact block_le (a := 0) hc h2 e1 p1 hi hJ

/-- A set with at most `V` values of every coordinate has at most `V ^ D` sites. -/
private theorem card_le_of_vals {A : Finset (Fin D → ℤ)} {V : ℕ} (h : ∀ i, vals i A ≤ V) : A.card ≤ V ^ D := by
  have h1 : A ⊆ Fintype.piFinset fun i => A.image fun x => x i := fun x hx =>
    Fintype.mem_piFinset.2 fun i => mem_image_of_mem (fun y : Fin D → ℤ => y i) hx
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  exact (prod_le_prod fun i _ => h i).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])

theorem exists_uniform (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (J : Finset (Fin D)) {ρ C₂ : ℝ} (hρ : 0 < ρ)
    (h : ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), 1 ≤ P → A.Nonempty → InFace J A →
      run (hop q) (faceDirs J σ 0 (2 * D * P)) ne A ≤ C₂ * (q : ℝ) ^ A.card * ρ ^ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), InFace J A →
      run (hop q) (faceDirs J σ 0 (2 * D * P)) ne A ≤ C * ρ ^ P := by
  have hc : 0 ≤ hop q := (TorusWeak.hop_pos hq).le
  have h0 : 0 ≤ 2 * hop q := by linarith only [hc]
  have h2 : 2 * hop q ≤ 1 := (TorusWeak.two_hop_le hq).trans (by norm_num)
  have hlt : 2 * hop q < 1 := (TorusWeak.two_hop_le hq).trans_lt (by norm_num)
  obtain ⟨V, hV⟩ := exists_pow_lt_of_lt_one hρ hlt
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (|C₂| * (q : ℝ) ^ (V ^ D)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC0, fun P => ?_⟩
  induction P with
  | zero =>
    intro A _
    rw [pow_zero, mul_one]
    exact (TorusWeak.ne_le_one A).trans hC1
  | succ P ih =>
    intro A hJ
    have hρP : 0 ≤ ρ ^ (P + 1) := pow_nonneg hρ.le _
    by_cases hv : ∀ i, vals i A ≤ V
    · by_cases hA : A = ∅
      · rw [hA, TorusWeak.run_empty]
        exact (ite_eq_left rfl).trans_le (mul_nonneg hC0.le hρP)
      refine (h (P + 1) A (by omega) (nonempty_iff_ne_empty.2 hA) hJ).trans (mul_le_mul_of_nonneg_right ?_ hρP)
      refine le_trans ?_ (hC ▸ le_max_right _ _)
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hq1 (card_le_of_vals hv))
        (pow_nonneg (zero_le_one.trans hq1) _) (abs_nonneg _)
    · obtain ⟨i, hi⟩ := not_forall.1 hv
      have hp : faceDirs J σ (2 * D) (2 * D * P) = faceDirs J σ 0 (2 * D * P) := by
        have h1 := faceDirs_period J hσ 1 (2 * D * P)
        rwa [mul_one] at h1
      have e : 2 * D * (P + 1) = 2 * D + 2 * D * P := by ring
      rw [e, faceDirs_add, Nat.zero_add, hp, TorusWeak.run_append]
      have hb : 0 ≤ C * ρ ^ P := mul_nonneg hC0.le (pow_nonneg hρ.le _)
      have h1 := run_mono_on hc _ (faceDirs_nonneg J σ 0 (2 * D))
        (g := fun _ => C * ρ ^ P * 1) (fun B hB => (ih B hB).trans_eq (mul_one _).symm) A hJ
      rw [TorusWeak.run_mul] at h1
      have h3 : run (hop q) (faceDirs J σ 0 (2 * D)) (fun _ => 1) A ≤ ρ :=
        (mass_le hq hD hσ J (by omega) i hJ).trans
          ((pow_le_pow_of_le_one h0 h2 (Nat.le_of_not_le hi)).trans hV.le)
      refine h1.trans ((mul_le_mul_of_nonneg_left h3 hb).trans_eq ?_)
      rw [pow_succ, mul_assoc]

end StrongDesign.GridAdditive.Side

end
