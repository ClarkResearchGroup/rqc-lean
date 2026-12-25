import Designs.TwoCopies.ConnectedBlocks.RandomCluster

/-!
# Comparison with independent percolation (Step 4 of the sketch)

Proved from the FKG inequality of Mathlib (`fkg`) for the product measure on `Fin m → Bool`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- Independent bond percolation of density `p`. -/
def percWeight {m : ℕ} (p : ℝ) (ω : Fin m → Bool) : ℝ := ∏ i, if ω i then p else 1 - p

theorem percWeight_sum {m : ℕ} (p : ℝ) : ∑ ω : Fin m → Bool, percWeight p ω = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun _ b => if b then p else 1 - p)
  rw [Fintype.piFinset_univ] at h
  simp only [percWeight]
  rw [← h]
  simp

private theorem percWeight_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ω : Fin m → Bool) :
    0 ≤ percWeight p ω :=
  Finset.prod_nonneg fun i _ => by
    split_ifs <;> linarith

private theorem percWeight_inf_sup {m : ℕ} (p : ℝ) (a b : Fin m → Bool) :
    percWeight p a * percWeight p b = percWeight p (a ⊓ b) * percWeight p (a ⊔ b) := by
  simp only [percWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  have aux : ∀ x y : Bool, ((if x then p else 1 - p) * if y then p else 1 - p) =
      (if min x y then p else 1 - p) * if max x y then p else 1 - p := by
    intro x y
    cases x <;> cases y <;> simp [mul_comm]
  exact aux _ _

/-- Splitting off coordinate `i` of a product over coordinates. -/
private theorem prod_update_mul {m : ℕ} (t : Bool → ℝ) (ω : Fin m → Bool) (i : Fin m) :
    (∏ j, t (Function.update ω i true j)) * t (ω i) = (∏ j, t (ω j)) * t true := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => t (ω j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, t (Function.update ω i true j) =
      ∏ j ∈ Finset.univ.erase i, t (ω j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

/-- A function nondecreasing under each single update `false → true` is monotone. -/
private theorem monotone_of_update {m : ℕ} (F : (Fin m → Bool) → ℝ)
    (hF : ∀ ω i, ω i = false → F ω ≤ F (Function.update ω i true)) : Monotone F := by
  intro ω ω' hle
  have key : ∀ s : Finset (Fin m), F ω ≤ F (fun j => if j ∈ s then ω' j else ω j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ?_
      by_cases heq : ω a = ω' a
      · apply le_of_eq
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha, heq]
        · simp [hj]
      · have aux : ∀ x y : Bool, x ≤ y → x ≠ y → x = false ∧ y = true := by decide
        obtain ⟨hωa, hω'a⟩ := aux _ _ (hle a) heq
        have := hF (fun j => if j ∈ s then ω' j else ω j) a (by simp [ha, hωa])
        convert this using 2
        funext j
        by_cases hj : j = a
        · subst hj
          simp [hω'a]
        · simp [hj]
  simpa using key Finset.univ

/-- If opening an edge never costs more than a factor `2`, then under the measure with density
`bondWeight η ω * W ω` an antitone function has expectation at most its expectation under density
`p' = (1 - η)/(1 + η)` percolation. Written without dividing by the normalization. -/
theorem domination {m : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (W c : (Fin m → Bool) → ℝ)
    (hW : ∀ ω, 0 ≤ W ω)
    (hstep : ∀ ω i, ω i = false → W ω ≤ 2 * W (Function.update ω i true))
    (hc : Antitone c) :
    ∑ ω, bondWeight η ω * W ω * c ω ≤
      (∑ ω, bondWeight η ω * W ω) * ∑ ω, percWeight ((1 - η) / (1 + η)) ω * c ω := by
  set p : ℝ := (1 - η) / (1 + η) with hp
  have hη : 0 < 1 + η := by linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hη.le
  have hp1 : p ≤ 1 := (div_le_one hη).2 (by linarith)
  let t : Bool → ℝ := fun b => if b then 1 + η else (1 + η) / 2
  let f : (Fin m → Bool) → ℝ := fun ω => W ω * ∏ j, t (ω j)
  let g : (Fin m → Bool) → ℝ := fun ω => c ⊥ - c ω
  have hpf : ∀ ω, percWeight p ω * f ω = bondWeight η ω * W ω := by
    intro ω
    have : bondWeight η ω = percWeight p ω * ∏ j, t (ω j) := by
      simp only [bondWeight, percWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ω i
      · simp only [t, hp, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      · simp only [t, hp, ↓reduceIte]
        field_simp
    rw [this]
    simp only [f]
    ring
  have ht : ∀ b, 0 ≤ t b := by
    intro b
    cases b <;> simp only [t, ↓reduceIte, Bool.false_eq_true] <;> linarith
  have hf₀ : 0 ≤ f := fun ω => mul_nonneg (hW ω) (Finset.prod_nonneg fun j _ => ht _)
  have hg₀ : 0 ≤ g := fun ω => sub_nonneg.2 (hc bot_le)
  have hg : Monotone g := fun a b hab => sub_le_sub_left (hc hab) _
  have hf : Monotone f := by
    refine monotone_of_update f fun ω i hi => ?_
    have hprod := prod_update_mul t ω i
    rw [hi] at hprod
    have ht2 : t true = 2 * t false := by
      simp only [t, ↓reduceIte, Bool.false_eq_true]
      ring
    have htf : 0 < t false := by
      simp only [t, ↓reduceIte, Bool.false_eq_true]
      linarith
    have hprod2 : ∏ j, t (Function.update ω i true j) = 2 * ∏ j, t (ω j) := by
      rw [ht2] at hprod
      apply mul_right_cancel₀ htf.ne'
      rw [hprod]
      ring
    have hR : 0 ≤ ∏ j, t (ω j) := Finset.prod_nonneg fun j _ => ht _
    simp only [f]
    rw [hprod2]
    nlinarith [mul_le_mul_of_nonneg_right (hstep ω i hi) hR]
  have key := fkg f g (percWeight p) (fun ω => percWeight_nonneg hp0 hp1 ω) hf₀ hg₀ hf hg
    (fun a b => (percWeight_inf_sup p a b).le)
  have e1 : ∑ ω, percWeight p ω * f ω = ∑ ω, bondWeight η ω * W ω :=
    Finset.sum_congr rfl fun ω _ => hpf ω
  have e2 : ∑ ω, percWeight p ω * g ω = c ⊥ - ∑ ω, percWeight p ω * c ω := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, percWeight_sum, one_mul]
  have e3 : ∑ ω, percWeight p ω * (f ω * g ω) =
      c ⊥ * (∑ ω, bondWeight η ω * W ω) - ∑ ω, bondWeight η ω * W ω * c ω := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, hpf ω]
    simp only [g]
    ring
  rw [e1, e2, e3, percWeight_sum, one_mul] at key
  linarith

end BlockEquilibration
