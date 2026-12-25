import Misc.Designs.BlockEquilibration.WallCost.PiGeom

/-!
# The projection `Π` onto `span{1, χ}` in `L²(π)`

Matrix identities for `Π = projPi q` used in the proof of Theorem 1 of the note
`BlockEquilibration/note/wall_cost.md` (section 0 and Lemma 1).

* `sectorZ`, `projPi_of_eq`, `projPi_of_ne`: the entries of `Π`.
* `wc_projPi_adj`: `Π` is `L²(π)`-self-adjoint; `wc_projPi_mul_self`: `Π Π = Π`.
* `wc_sched_mul_projPi`, `wc_projPi_mul_sched`: `P_S Π = Π = Π P_S`.
* `wc_trace_projPi`: `tr Π = 2` for `n ≥ 1`.
* `wc_sub_mul_sub`: `(P_A - Π)(P_B - Π) = P_{A B} - Π`;
  `wc_l2sq_sub_proj`: `‖(P_S - Π) f‖² = ⟨f, (P_{S^rev S} - Π) f⟩`;
  `wc_pow_sub_proj`: `(P_B - Π)^(N+1) = P_{B^{N+1}} - Π`.
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## The projection `Π` -/

/-- The normalizer of the sector of `τ`: `∑_{y : χ(y) = χ(τ)} π(y)`. -/
def sectorZ (q : ℝ) (τ : Config n) : ℝ :=
  ∑ y ∈ univ.filter (fun y : Config n => parity y = parity τ), piWeight q y

theorem wc_sectorWeight_eq (q : ℝ) (τ : Config n) : sectorWeight q τ = piWeight q τ / sectorZ q τ := rfl

theorem sectorZ_pos {q : ℝ} (hq : 1 < q) (τ : Config n) : 0 < sectorZ q τ :=
  Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩

theorem sectorZ_congr (q : ℝ) {σ τ : Config n} (h : parity σ = parity τ) :
    sectorZ q σ = sectorZ q τ := by
  simp only [sectorZ, h]

theorem projPi_apply (q : ℝ) (σ τ : Config n) :
    projPi q σ τ = if parity σ = parity τ then piWeight q τ / sectorZ q τ else 0 := rfl

theorem projPi_of_eq (q : ℝ) {σ τ : Config n} (h : parity σ = parity τ) :
    projPi q σ τ = piWeight q τ / sectorZ q τ := by
  simp only [projPi_apply, h, ite_true]

theorem projPi_of_ne (q : ℝ) {σ τ : Config n} (h : parity σ ≠ parity τ) : projPi q σ τ = 0 := by
  simp only [projPi_apply, h, ite_false]

theorem wc_projPi_adj (q : ℝ) : IsPiAdj q (projPi q : Matrix (Config n) (Config n) ℝ) (projPi q) := by
  intro x y
  by_cases h : parity x = parity y
  · rw [projPi_of_eq q h, projPi_of_eq q h.symm, sectorZ_congr q h]
    ring
  · rw [projPi_of_ne q h, projPi_of_ne q (Ne.symm h)]
    ring

theorem wc_sched_mul_projPi {q : ℝ} (hq : 1 < q) (S : List (Gate n)) :
    schedKernel q S * projPi q = projPi q := by
  ext σ τ
  rw [Matrix.mul_apply]
  by_cases h : parity σ = parity τ
  · have key : ∀ ρ, schedKernel q S σ ρ * projPi q ρ τ = schedKernel q S σ ρ * sectorWeight q τ := by
      intro ρ
      by_cases hρ : parity ρ = parity τ
      · simp [projPi, hρ]
      · have : schedKernel q S σ ρ = 0 :=
          sched_parity hq S (by rw [h]; exact fun h' => hρ h'.symm)
        simp [this]
    rw [Finset.sum_congr rfl fun ρ _ => key ρ, ← Finset.sum_mul, wc_sched_row_sum hq S σ, one_mul]
    simp [projPi, h]
  · have key : ∀ ρ, schedKernel q S σ ρ * projPi q ρ τ = 0 := by
      intro ρ
      by_cases hρ : parity ρ = parity τ
      · have : schedKernel q S σ ρ = 0 :=
          sched_parity hq S (fun h' => h (h'.trans hρ))
        simp [this]
      · simp [projPi, hρ]
    rw [Finset.sum_eq_zero fun ρ _ => key ρ]
    simp [projPi, h]

theorem wc_projPi_mul_sched {q : ℝ} (hq : 1 < q) (S : List (Gate n)) :
    projPi q * schedKernel q S = projPi q := by
  ext σ τ
  rw [Matrix.mul_apply]
  by_cases h : parity σ = parity τ
  · have key : ∀ ρ, projPi q σ ρ * schedKernel q S ρ τ =
        piWeight q ρ * schedKernel q S ρ τ / sectorZ q σ := by
      intro ρ
      by_cases hρ : parity σ = parity ρ
      · rw [projPi_of_eq q hρ, ← sectorZ_congr q hρ]
        ring
      · have : schedKernel q S ρ τ = 0 :=
          sched_parity hq S (fun h' => hρ (h.trans h'.symm))
        simp [this]
    rw [Finset.sum_congr rfl fun ρ _ => key ρ, ← Finset.sum_div, sched_stationary hq S τ,
      projPi_of_eq q h, sectorZ_congr q h]
  · have key : ∀ ρ, projPi q σ ρ * schedKernel q S ρ τ = 0 := by
      intro ρ
      by_cases hρ : parity σ = parity ρ
      · have : schedKernel q S ρ τ = 0 :=
          sched_parity hq S (fun h' => h (hρ.trans h'))
        simp [this]
      · simp [projPi, hρ]
    rw [Finset.sum_eq_zero fun ρ _ => key ρ]
    simp [projPi, h]

theorem wc_projPi_mul_self {q : ℝ} (hq : 1 < q) : projPi q * projPi q = (projPi q : Matrix (Config n) (Config n) ℝ) := by
  ext σ τ
  rw [Matrix.mul_apply]
  by_cases h : parity σ = parity τ
  · have key : ∀ ρ, projPi q σ ρ * projPi q ρ τ =
        (if parity ρ = parity σ then piWeight q ρ / sectorZ q σ else 0) * sectorWeight q τ := by
      intro ρ
      by_cases hρ : parity ρ = parity σ
      · rw [projPi_of_eq q hρ.symm, projPi_of_eq q (hρ.trans h), ← sectorZ_congr q hρ.symm,
          wc_sectorWeight_eq]
        simp only [hρ, ite_true]
      · rw [projPi_of_ne q (fun h' => hρ h'.symm)]
        simp only [hρ, ite_false, zero_mul]
    rw [Finset.sum_congr rfl fun ρ _ => key ρ, ← Finset.sum_mul, ← Finset.sum_filter,
      ← Finset.sum_div]
    have hZ : ∑ ρ ∈ univ.filter (fun ρ : Config n => parity ρ = parity σ), piWeight q ρ =
        sectorZ q σ := rfl
    rw [hZ, div_self (sectorZ_pos hq σ).ne', one_mul, projPi_of_eq q h]
    rfl
  · have key : ∀ ρ, projPi q σ ρ * projPi q ρ τ = 0 := by
      intro ρ
      by_cases hρ : parity σ = parity ρ
      · rw [projPi_of_ne q (fun h' => h (hρ.trans h')), mul_zero]
      · rw [projPi_of_ne q hρ, zero_mul]
    rw [Finset.sum_eq_zero fun ρ _ => key ρ]
    simp [projPi, h]


/-! ## The trace of `Π` -/

theorem wc_parity_eq_one_or_neg_one (x : Config n) : parity x = 1 ∨ parity x = -1 := by
  unfold parity
  refine Finset.prod_induction _ (fun r : ℝ => r = 1 ∨ r = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (ha | ha) (hb | hb) <;> simp [ha, hb]
  · intro i _
    cases x i <;> simp [spin]

theorem wc_exists_parity_eq_one (n : ℕ) : ∃ x : Config n, parity x = 1 :=
  ⟨fun _ => true, by simp [parity, spin]⟩

theorem wc_exists_parity_eq_neg_one {n : ℕ} (hn : 1 ≤ n) : ∃ x : Config n, parity x = -1 := by
  refine ⟨Function.update (fun _ => true) ⟨0, hn⟩ false, ?_⟩
  have key : ∀ j : Fin n, spin (Function.update (fun _ => true) (⟨0, hn⟩ : Fin n) false j) =
      if j = ⟨0, hn⟩ then -1 else 1 := by
    intro j
    by_cases h : j = ⟨0, hn⟩
    · subst h; simp [spin]
    · simp [h, spin]
  simp [parity, key]

private theorem sector_sum_one {q : ℝ} (hq : 1 < q) (v : ℝ) (σ₀ : Config n) (h0 : parity σ₀ = v) :
    ∑ σ ∈ univ.filter (fun σ : Config n => parity σ = v), piWeight q σ / sectorZ q σ = 1 := by
  have : ∀ σ ∈ univ.filter (fun σ : Config n => parity σ = v),
      piWeight q σ / sectorZ q σ = piWeight q σ / sectorZ q σ₀ := by
    intro σ hσ
    rw [sectorZ_congr q (σ := σ) (τ := σ₀) (by rw [h0]; exact (Finset.mem_filter.1 hσ).2)]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  have hZ : ∑ σ ∈ univ.filter (fun σ : Config n => parity σ = v), piWeight q σ = sectorZ q σ₀ := by
    simp only [sectorZ, h0]
  rw [hZ, div_self (sectorZ_pos hq σ₀).ne']

/-- `tr Π = 2` (`n ≥ 1`). -/
theorem wc_trace_projPi {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) : (projPi q : Matrix (Config n) (Config n) ℝ).trace = 2 := by
  have h1 : (projPi q : Matrix (Config n) (Config n) ℝ).trace = ∑ σ : Config n, piWeight q σ / sectorZ q σ := by
    simp only [Matrix.trace, Matrix.diag, projPi_of_eq q rfl]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Config n))) (t := ({1, -1} : Finset ℝ))
    (g := parity) (fun x _ => by
      rcases wc_parity_eq_one_or_neg_one x with h | h <;> simp [h])]
  obtain ⟨a, ha⟩ := wc_exists_parity_eq_one n
  obtain ⟨b, hb⟩ := wc_exists_parity_eq_neg_one hn
  rw [Finset.sum_pair (by norm_num), sector_sum_one hq 1 a ha, sector_sum_one hq (-1) b hb]
  norm_num

/-! ## Algebra of `P_S - Π` -/

theorem wc_sub_mul_sub {q : ℝ} (hq : 1 < q) (A B : List (Gate n)) :
    (schedKernel q A - projPi q) * (schedKernel q B - projPi q) = schedKernel q (A ++ B) - projPi q := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, wc_schedKernel_append, wc_sched_mul_projPi hq,
    wc_projPi_mul_sched hq, wc_projPi_mul_self hq]
  abel

/-- `‖(P_S - Π) f‖² = ⟨f, (P_{S^rev S} - Π) f⟩`. -/
theorem wc_l2sq_sub_proj {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (f : Config n → ℝ) :
    l2sq q ((schedKernel q S - projPi q).mulVec f) =
      piInner q f ((schedKernel q (S.reverse ++ S) - projPi q).mulVec f) := by
  have hadj : IsPiAdj q (schedKernel q S - projPi q) (schedKernel q S.reverse - projPi q) :=
    isPiAdj_sub (wc_sched_detailed hq S) (wc_projPi_adj q)
  rw [wc_l2sq_eq_piInner, piInner_mulVec hadj, Matrix.mulVec_mulVec, wc_sub_mul_sub hq]

/-- `(P_B - Π)^(N+1) = P_{B^{N+1}} - Π`, where `B^{N+1}` is `B` repeated. -/
theorem wc_pow_sub_proj {q : ℝ} (hq : 1 < q) (B : List (Gate n)) (N : ℕ) :
    (schedKernel q B - projPi q) ^ (N + 1) =
      schedKernel q (List.replicate (N + 1) B).flatten - projPi q := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : List.replicate (N + 1 + 1) B = B :: List.replicate (N + 1) B := List.replicate_succ
    rw [pow_succ', ih, wc_sub_mul_sub hq, h, List.flatten_cons]

/-- `(P_B - Π)` is self-adjoint when `B` is a palindrome. -/
theorem wc_sub_proj_adj {q : ℝ} (hq : 1 < q) {B : List (Gate n)} (hB : B.reverse = B) :
    IsPiAdj q (schedKernel q B - projPi q) (schedKernel q B - projPi q) := by
  have := isPiAdj_sub (wc_sched_detailed hq B) (wc_projPi_adj q)
  rwa [hB] at this

end BlockEquilibration
