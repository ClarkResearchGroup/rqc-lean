import Designs.TwoCopies.ConnectedBlocks.RandomCluster

/-!
# Comparison with independent percolation (Step 4 of the sketch)

`domination`: if opening a bond lowers a weight `W` at most by a factor `2`, then a function `c` that decreases when
bonds open has a mean under the random-cluster measure of density `W` at most its mean under independent percolation of
density `(1 - η)/(1 + η)`. The proof is by induction on the number of bonds, splitting off the first one.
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

/-- Percolation of density `1 - η` is the bond weight of the random-cluster expansion. -/
theorem bondWeight_eq {m : ℕ} (η : ℝ) (ω : Fin m → Bool) : bondWeight η ω = percWeight (1 - η) ω := by
  simp only [bondWeight, percWeight, sub_sub_cancel]

/-- Split a sum over `Fin (m + 1) → Bool` by the head coordinate. -/
theorem sum_fin_cons {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ ω, f ω = ∑ ω' : Fin m → Bool, f (Fin.cons true ω') +
      ∑ ω' : Fin m → Bool, f (Fin.cons false ω') := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem percWeight_cons {m : ℕ} (p : ℝ) (b : Bool) (ω : Fin m → Bool) :
    percWeight p (Fin.cons b ω : Fin (m + 1) → Bool) =
      (if b then p else 1 - p) * percWeight p ω := by
  simp only [percWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The mean of `G` under percolation, split by the first bond. -/
private theorem sum_percWeight_mul {m : ℕ} (p : ℝ) (G : (Fin (m + 1) → Bool) → ℝ) :
    ∑ ω, percWeight p ω * G ω = p * ∑ ω : Fin m → Bool, percWeight p ω * G (Fin.cons true ω) +
      (1 - p) * ∑ ω : Fin m → Bool, percWeight p ω * G (Fin.cons false ω) := by
  rw [sum_fin_cons, Finset.mul_sum, Finset.mul_sum]
  simp only [percWeight_cons, ↓reduceIte, Bool.false_eq_true, mul_assoc]

/-- The induction step of `domination`: `Z`, `S`, `C` are the sums of `W`, `W c`, `c` with the first bond open (`1`) or
closed (`0`). -/
private theorem domination_step {η S₁ S₀ Z₁ Z₀ C₁ C₀ : ℝ} (h0 : 0 < η) (h1 : η < 1) (i₁ : S₁ ≤ Z₁ * C₁)
    (i₀ : S₀ ≤ Z₀ * C₀) (hZ : Z₀ ≤ 2 * Z₁) (hC : C₁ ≤ C₀) :
    (1 - η) * S₁ + (1 - (1 - η)) * S₀ ≤ ((1 - η) * Z₁ + (1 - (1 - η)) * Z₀) *
      ((1 - η) / (1 + η) * C₁ + (1 - (1 - η) / (1 + η)) * C₀) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - η) / (1 + η) := ⟨_, rfl⟩
  have hη : 0 < 1 + η := by linarith
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact div_nonneg (by linarith) hη.le
  have hpη : p * (1 + η) = 1 - η := by
    rw [hp]
    exact div_mul_cancel₀ _ hη.ne'
  rw [← hp]
  have hq : (1 - η) * (1 - p) = 2 * η * p := by linear_combination (-1 : ℝ) * hpη
  have key : 0 ≤ (C₀ - C₁) * (η * p * (2 * Z₁ - Z₀)) :=
    mul_nonneg (sub_nonneg.2 hC) (mul_nonneg (mul_nonneg h0.le hp0) (sub_nonneg.2 hZ))
  have m₁ := mul_le_mul_of_nonneg_left i₁ (by linarith : 0 ≤ 1 - η)
  have m₀ := mul_le_mul_of_nonneg_left i₀ h0.le
  have e : ((1 - η) * Z₁ + (1 - (1 - η)) * Z₀) * (p * C₁ + (1 - p) * C₀) =
      (1 - η) * (Z₁ * C₁) + η * (Z₀ * C₀) + (C₀ - C₁) * (η * p * (2 * Z₁ - Z₀)) := by
    linear_combination ((C₀ - C₁) * Z₁) * hq
  rw [e]
  linarith

/-- If opening an edge never costs more than a factor `2`, then under the measure with density
`bondWeight η ω * W ω` an antitone function has expectation at most its expectation under density
`p' = (1 - η)/(1 + η)` percolation. Written without dividing by the normalization. -/
theorem domination {m : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (W c : (Fin m → Bool) → ℝ)
    (hW : ∀ ω, 0 ≤ W ω)
    (hstep : ∀ ω i, ω i = false → W ω ≤ 2 * W (Function.update ω i true))
    (hc : Antitone c) :
    ∑ ω, bondWeight η ω * W ω * c ω ≤
      (∑ ω, bondWeight η ω * W ω) * ∑ ω, percWeight ((1 - η) / (1 + η)) ω * c ω := by
  simp only [bondWeight_eq, mul_assoc]
  induction m with
  | zero => simp [percWeight]
  | succ m ih =>
    have hη : 0 < 1 + η := by linarith
    have hp0 : 0 ≤ (1 - η) / (1 + η) := div_nonneg (by linarith) hη.le
    have hp1 : (1 - η) / (1 + η) ≤ 1 := (div_le_one hη).2 (by linarith)
    have hcons : ∀ (b : Bool) (ω ω' : Fin m → Bool), ω ≤ ω' →
        (Fin.cons b ω : Fin (m + 1) → Bool) ≤ Fin.cons b ω' := by
      intro b ω ω' h i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_rfl
      · exact h j
    have hopen : ∀ ω : Fin m → Bool, (Fin.cons false ω : Fin (m + 1) → Bool) ≤ Fin.cons true ω := by
      intro ω i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Bool.false_le true
      · exact le_rfl
    have hstep' : ∀ (b : Bool) (ω : Fin m → Bool) (i : Fin m), ω i = false →
        W (Fin.cons b ω) ≤ 2 * W (Fin.cons b (Function.update ω i true)) := by
      intro b ω i hi
      have h := hstep (Fin.cons b ω) i.succ (by rw [Fin.cons_succ]; exact hi)
      rwa [← Fin.cons_update] at h
    have hi : ∀ b : Bool, ∑ ω : Fin m → Bool, percWeight (1 - η) ω * (W (Fin.cons b ω) * c (Fin.cons b ω)) ≤
        (∑ ω : Fin m → Bool, percWeight (1 - η) ω * W (Fin.cons b ω)) *
          ∑ ω : Fin m → Bool, percWeight ((1 - η) / (1 + η)) ω * c (Fin.cons b ω) := fun b =>
      ih (fun ω => W (Fin.cons b ω)) (fun ω => c (Fin.cons b ω)) (fun ω => hW _) (hstep' b)
        fun ω ω' h => hc (hcons b ω ω' h)
    have hZ : ∑ ω : Fin m → Bool, percWeight (1 - η) ω * W (Fin.cons false ω) ≤
        2 * ∑ ω : Fin m → Bool, percWeight (1 - η) ω * W (Fin.cons true ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have h := hstep (Fin.cons false ω) 0 (Fin.cons_zero _ _)
      rw [Fin.update_cons_zero] at h
      have := mul_le_mul_of_nonneg_left h
        (percWeight_nonneg (by linarith : 0 ≤ 1 - η) (by linarith : 1 - η ≤ 1) ω)
      linarith
    have hC : ∑ ω : Fin m → Bool, percWeight ((1 - η) / (1 + η)) ω * c (Fin.cons true ω) ≤
        ∑ ω : Fin m → Bool, percWeight ((1 - η) / (1 + η)) ω * c (Fin.cons false ω) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hc (hopen ω)) (percWeight_nonneg hp0 hp1 ω)
    rw [sum_percWeight_mul (1 - η) (fun ω => W ω * c ω), sum_percWeight_mul (1 - η) W, sum_percWeight_mul _ c]
    exact domination_step h0 h1 (hi true) (hi false) hZ hC

end BlockEquilibration
