import StrongDesign.PropR
import StrongDesign.Annealed

/-!
# K1: the complete graph with uniformly sampled ordered pairs

Note `StrongDesign/note/random_edges.md` (K1, mixed). With `q = 2` (`p = 4/5`, `drift = 3/5`) and `n ≥ 107`, the
function `F(s) = (n - s)(1/s + 2000 s 4^{-s})` of `s = |V|` contracts by `1 - 1/(n - 1)` in one annealed step.

## Main results (namespace `StrongDesign`)

* `completeK1 : CompleteK1`: `ᾱ_y(T) ≤ 501 (n - 1)² (1 - 1/(n - 1))^T`.
* `completeK1Tau : CompleteK1Tau`: `T ≥ (n - 1)(3 log n + log(1/ε) + 6.3)` gives mixed-type advantage `≤ ε`.

The one-step inequality is, for `2 ≤ s ≤ n - 1`, equivalent to `R(s, n) ≥ 0` with
`R = Λ(s) + 2000 s 4^{-s} [(drift - 1/2) - (2 drift s - 1)/n]`, `Λ(s) = (drift s - 1)/(s² - 1) - 1/(2 s)`
(`k1_identity`); `k1_R_small` treats `s ≤ 12` numerically at `n = 107` and `k1_R_large` treats `s ≥ 13`.
-/

open Finset

noncomputable section

namespace StrongDesign

/-- `F(s) = (n - s)(1/s + 2000 s x)` with `x = 4^{-s}` as a parameter. -/
def kg (n s X : ℝ) : ℝ := (n - s) * (1 / s + 2000 * s * X)

/-- Reduced one-step expression of K1. -/
def kR (n s X : ℝ) : ℝ :=
  (3 / 5 * s - 1) / (s ^ 2 - 1) - 1 / (2 * s) + 2000 * s * X * (1 / 10 - (6 / 5 * s - 1) / n)

theorem k1_identity (n s X : ℝ) (hs : 2 ≤ s) (hn : 107 ≤ n) :
    (1 - 1 / (n - 1)) * kg n s X - (kg n s X + 2 * (s * (n - s)) / (n * (n - 1)) *
      (4 / 5 * kg n (s + 1) (X / 4) + (1 - 4 / 5) * kg n (s - 1) (4 * X) - kg n s X)) =
      2 * (n - s) / (n - 1) * kR n s X := by
  have h1 : s ≠ 0 := by positivity
  have h2 : s + 1 ≠ 0 := by positivity
  have h3 : s - 1 ≠ 0 := by intro h; linarith
  have h4 : s ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : n ≠ 0 := by intro h; linarith
  have h6 : n - 1 ≠ 0 := by intro h; linarith
  unfold kg kR
  field_simp
  ring

/-- `s ≤ 12`: numerical check at `n = 107`. -/
theorem k1_R_small (n : ℝ) (hn : 107 ≤ n) (s : ℕ) (h2 : 2 ≤ s) (h12 : s ≤ 12) :
    0 ≤ kR n s ((1 / 4 : ℝ) ^ s) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast h2
  have hX : 0 ≤ (1 / 4 : ℝ) ^ s := by positivity
  have hmono : (6 / 5 * (s : ℝ) - 1) / n ≤ (6 / 5 * (s : ℝ) - 1) / 107 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hn
  have hc : 0 ≤ 2000 * (s : ℝ) * (1 / 4 : ℝ) ^ s := by positivity
  have h107 : 0 ≤ kR 107 s ((1 / 4 : ℝ) ^ s) := by
    interval_cases s <;> norm_num [kR]
  have : kR 107 s ((1 / 4 : ℝ) ^ s) ≤ kR n s ((1 / 4 : ℝ) ^ s) := by
    unfold kR
    nlinarith [mul_le_mul_of_nonneg_left hmono hc]
  linarith

theorem k1_pow_bound (s : ℕ) (hs : 13 ≤ s) :
    24000 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) * (1 / 4 : ℝ) ^ s ≤ (s : ℝ) ^ 2 - 10 * s + 5 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have hs' : (13 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    have hX : 0 ≤ (1 / 4 : ℝ) ^ s := by positivity
    have hpow : (1 / 4 : ℝ) ^ (s + 1) = (1 / 4 : ℝ) ^ s / 4 := by rw [pow_succ]; ring
    rw [hpow]
    set X := (1 / 4 : ℝ) ^ s with hXdef
    have hA : 0 < (s : ℝ) ^ 2 - 10 * s + 5 := by nlinarith
    have hpoly : ((s : ℝ) + 1) ^ 2 * (s + 2) * ((s : ℝ) ^ 2 - 10 * s + 5) ≤
        4 * s * ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - 8 * s - 4) := by
      have gen : ∀ u : ℝ, 13 ≤ u → (u + 1) ^ 2 * (u + 2) * (u ^ 2 - 10 * u + 5) ≤
          4 * u * (u ^ 2 - 1) * (u ^ 2 - 8 * u - 4) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 13 + t := ⟨u - 13, by linarith, by ring⟩
        nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
      exact gen _ hs'
    have hpos : 0 < 4 * (s : ℝ) * ((s : ℝ) ^ 2 - 1) := by nlinarith
    have key : 4 * (s : ℝ) * ((s : ℝ) ^ 2 - 1) * (6000 * s * ((s : ℝ) + 1) ^ 2 * (s + 2) * X) ≤
        4 * s * ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - 8 * s - 4) := by
      have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ ((s : ℝ) + 1) ^ 2 * (s + 2))
      nlinarith
    have := le_of_mul_le_mul_left key hpos
    nlinarith

/-- `s ≥ 13`. -/
theorem k1_R_large (n : ℝ) (s : ℕ) (hs : 13 ≤ s) (hsn : (s : ℝ) + 1 ≤ n) :
    0 ≤ kR n s ((1 / 4 : ℝ) ^ s) := by
  have hs' : (13 : ℝ) ≤ s := by exact_mod_cast hs
  have hX : 0 ≤ (1 / 4 : ℝ) ^ s := by positivity
  have hI := k1_pow_bound s hs
  set X := (1 / 4 : ℝ) ^ s
  have hn0 : 0 < n := by linarith
  have hb : (6 / 5 * (s : ℝ) - 1) / n ≤ 6 / 5 := by
    rw [div_le_iff₀ hn0]; linarith
  have hc : 0 ≤ 2000 * (s : ℝ) * X := by positivity
  have hL : 2400 * (s : ℝ) * X ≤ (3 / 5 * s - 1) / ((s : ℝ) ^ 2 - 1) - 1 / (2 * s) := by
    have e : (3 / 5 * (s : ℝ) - 1) / ((s : ℝ) ^ 2 - 1) - 1 / (2 * s) =
        ((s : ℝ) ^ 2 - 10 * s + 5) / (10 * s * ((s : ℝ) ^ 2 - 1)) := by
      have : (s : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [e, le_div_iff₀ (by nlinarith)]
    nlinarith
  unfold kR
  nlinarith [mul_le_mul_of_nonneg_left hb hc]

theorem k1_R_nonneg (n : ℝ) (hn : 107 ≤ n) (s : ℕ) (h2 : 2 ≤ s) (hsn : (s : ℝ) + 1 ≤ n) :
    0 ≤ kR n s ((1 / 4 : ℝ) ^ s) := by
  rcases Nat.lt_or_ge s 13 with h | h
  · exact k1_R_small n hn s h2 (by omega)
  · exact k1_R_large n s h hsn

/-- Cardinality of the conflicting ordered edges. -/
theorem card_conflicts {n : ℕ} (V : Finset (Fin n)) :
    (Finset.univ.filter (fun e : Edge n => IsConflict V e)).card = 2 * (V.card * (n - V.card)) := by
  have h : (Finset.univ.filter (fun e : Edge n => IsConflict V e)).map (Function.Embedding.subtype _) =
      V ×ˢ Vᶜ ∪ Vᶜ ×ˢ V := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_union, Finset.mem_product,
      Finset.mem_compl]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, hab⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h' := (Finset.mem_filter.1 h).2
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1, h'.2⟩
    · intro h
      have hne : a ≠ b := by
        rintro rfl; tauto
      refine ⟨⟨(a, b), hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      show (a ∈ V ∧ b ∉ V) ∨ (a ∉ V ∧ b ∈ V)
      tauto
  have hd : Disjoint (V ×ˢ Vᶜ) (Vᶜ ×ˢ V) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1
  rw [← Finset.card_map, h, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_compl, Fintype.card_fin]
  ring

theorem cutW_uniform {n : ℕ} (V : Finset (Fin n)) :
    cutW (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) V =
      2 * (V.card * ((n : ℝ) - V.card)) / ((n : ℝ) * (n - 1)) := by
  unfold cutW
  rw [Finset.sum_const, card_conflicts, nsmul_eq_mul]
  have : V.card ≤ n := by simpa using Finset.card_le_univ V
  push_cast [Nat.cast_sub this]
  ring

/-- The Lyapunov function of K1 as a function of the cardinality. -/
def kG (n : ℝ) (s : ℕ) : ℝ := kg n s ((1 / 4 : ℝ) ^ s)

theorem k1_step {n : ℝ} (hn : 107 ≤ n) (s : ℕ) (h1 : 1 ≤ s) (hsn : (s : ℝ) + 1 ≤ n) :
    kG n s + 2 * (s * (n - s)) / (n * (n - 1)) *
      (4 / 5 * kG n (s + 1) + (1 - 4 / 5) * kG n (s - 1) - kG n s) ≤ (1 - 1 / (n - 1)) * kG n s := by
  rcases Nat.lt_or_ge s 2 with h | h
  · obtain rfl : s = 1 := by omega
    have h5 : n ≠ 0 := by intro h; linarith
    have h6 : n - 1 ≠ 0 := by intro h; linarith
    have e : kG n 0 = 0 := by simp [kG, kg]
    simp only [kG, kg, Nat.sub_self, Nat.cast_one, Nat.cast_zero] at e ⊢
    rw [e, ← sub_nonneg]
    push_cast
    have : (1 - 1 / (n - 1)) * ((n - 1) * (1 / 1 + 2000 * 1 * (1 / 4 : ℝ) ^ 1)) -
        ((n - 1) * (1 / 1 + 2000 * 1 * (1 / 4 : ℝ) ^ 1) + 2 * (1 * (n - 1)) / (n * (n - 1)) *
          (4 / 5 * ((n - 2) * (1 / 2 + 2000 * 2 * (1 / 4 : ℝ) ^ 2)) +
            (1 - 4 / 5) * 0 - (n - 1) * (1 / 1 + 2000 * 1 * (1 / 4 : ℝ) ^ 1))) = 100.2 - 200.4 / n := by
      field_simp
      norm_num
      ring
    rw [this]
    have : 200.4 / n ≤ 100.2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · have hs : (2 : ℝ) ≤ s := by exact_mod_cast h
    have := k1_identity n s ((1 / 4 : ℝ) ^ s) hs hn
    have hR := k1_R_nonneg n hn s h hsn
    have hpos : 0 ≤ 2 * (n - s) / (n - 1) := by
      apply div_nonneg <;> linarith
    have hp1 : (1 / 4 : ℝ) ^ (s + 1) = (1 / 4 : ℝ) ^ s / 4 := by rw [pow_succ]; ring
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hp2 : (1 / 4 : ℝ) ^ m = 4 * (1 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    simp only [kG, Nat.add_sub_cancel]
    rw [hp1, hp2]
    have e1 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have e2 : ((m : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [e1, e2]
    have := mul_nonneg hpos hR
    linarith

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card]
  simp [Nat.mul_sub]

theorem coefP_two : coefP 2 = 4 / 5 := by norm_num [coefP]

theorem completeK1 : CompleteK1 := by
  intro n hn T y
  have hnr : (107 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hw : ∀ e : Edge n, 0 ≤ (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e := fun _ => by
    show 0 ≤ 1 / ((n : ℝ) * (n - 1)); positivity
  have hsum : ∑ e : Edge n, (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
    have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [this]
    field_simp
  have hcard : ∀ V : Finset (Fin n), (V.card : ℝ) ≤ n := fun V => by
    exact_mod_cast (Finset.card_le_univ V).trans (by simp)
  let F : Finset (Fin n) → ℝ := fun V => kG n V.card
  have hF : ∀ V, 0 ≤ F V := fun V => by
    simp only [F, kG, kg]
    exact mul_nonneg (sub_nonneg.2 (hcard V)) (by positivity)
  have hF0 : ∀ V : Finset (Fin n), Absorbed V → F V = 0 := by
    intro V hV
    rcases hV with rfl | rfl <;> simp [F, kG, kg]
  have hlyap : ∀ V : Finset (Fin n), ¬ Absorbed V →
      ∑ D, annVoter 2 (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) V D * F D ≤ (1 - 1 / ((n : ℝ) - 1)) * F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    show ∑ D, annVoter 2 _ V D * kG n D.card ≤ _
    rw [annVoter_apply_sum_card hsum, cutW_uniform, coefP_two]
    exact k1_step hnr V.card h1 (by exact_mod_cast h2)
  have hmin : ∀ V : Finset (Fin n), ¬ Absorbed V → 1 / ((n : ℝ) - 1) ≤ F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    have hs : (1 : ℝ) ≤ V.card := by exact_mod_cast h1
    have hsn : (V.card : ℝ) + 1 ≤ n := by exact_mod_cast h2
    simp only [F, kG, kg]
    have hX : 0 ≤ 2000 * (V.card : ℝ) * (1 / 4 : ℝ) ^ V.card := by positivity
    have : 1 / ((n : ℝ) - 1) ≤ ((n : ℝ) - V.card) / V.card := by
      rw [div_le_div_iff₀ hn1 (by linarith)]; nlinarith
    calc 1 / ((n : ℝ) - 1) ≤ ((n : ℝ) - V.card) / V.card := this
      _ = ((n : ℝ) - V.card) * (1 / V.card) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - V.card) hX]
  have := abarFrom_le_of_lyap hw hsum hF hF0 hlyap (one_div_pos.2 hn1) hmin T {y}
  refine this.trans (le_of_eq ?_)
  simp only [F, kG, kg, Finset.card_singleton, Nat.cast_one]
  field_simp
  norm_num
  ring

theorem exp_six_three : (501 : ℝ) ≤ Real.exp 6.3 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (1.3 : ℝ) ≤ Real.exp 0.3 := by
    have := Real.add_one_le_exp (0.3 : ℝ); linarith
  have h3 : Real.exp 6.3 = Real.exp 1 ^ 6 * Real.exp 0.3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [h3]
  have h4 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h1.le 6
  nlinarith [Real.exp_pos 0.3, Real.exp_pos 1]

theorem completeK1Tau : CompleteK1Tau := by
  intro n hn ε hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have hnr : (107 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hw : ∀ e : Edge n, 0 ≤ (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e := fun _ => by
    show 0 ≤ 1 / ((n : ℝ) * (n - 1)); positivity
  have hsum : ∑ e : Edge n, (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
    have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [this]
    field_simp
  have h1 := annAdvantage_le_sum_abar (q := 2) le_rfl (by omega) _ hw hsum T Q₁ Q₂ hQ α x
  refine h1.trans ?_
  have hy : ∀ y : Fin n, abarFrom 2 (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T {y} ≤
      501 * ((n : ℝ) - 1) ^ 2 * (1 - 1 / ((n : ℝ) - 1)) ^ T := fun y => completeK1 n hn T y
  refine (Finset.sum_le_sum fun y _ => hy y).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set L : ℝ := 3 * Real.log n + Real.log (1 / ε) + 6.3 with hL
  have hx : 0 ≤ 1 - 1 / ((n : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hn1]; linarith
  have hpow : (1 - 1 / ((n : ℝ) - 1)) ^ T ≤ Real.exp (-L) := by
    have h1 : 1 - 1 / ((n : ℝ) - 1) ≤ Real.exp (-(1 / ((n : ℝ) - 1))) := by
      have := Real.add_one_le_exp (-(1 / ((n : ℝ) - 1))); linarith
    calc (1 - 1 / ((n : ℝ) - 1)) ^ T ≤ Real.exp (-(1 / ((n : ℝ) - 1))) ^ T := pow_le_pow_left₀ hx h1 T
      _ = Real.exp (-(T / ((n : ℝ) - 1))) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ Real.exp (-L) := by
          apply Real.exp_le_exp.2
          have : L ≤ T / ((n : ℝ) - 1) := by rw [le_div_iff₀ hn1]; linarith
          linarith
  have hexpL : Real.exp L = (n : ℝ) ^ 3 * (1 / ε) * Real.exp 6.3 := by
    rw [hL, Real.exp_add, Real.exp_add, Real.exp_log (by positivity : (0:ℝ) < 1 / ε)]
    have : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
      rw [show (3 : ℝ) * Real.log n = (3 : ℕ) * Real.log n by norm_num, Real.exp_nat_mul,
        Real.exp_log hn0]
    rw [this]
  have hexpneg : Real.exp (-L) = ε / ((n : ℝ) ^ 3 * Real.exp 6.3) := by
    rw [Real.exp_neg, hexpL]; field_simp
  have h6 := exp_six_three
  have h6p : 0 < Real.exp 6.3 := Real.exp_pos _
  have hn3 : 0 < (n : ℝ) ^ 3 := by positivity
  calc (n : ℝ) * (501 * ((n : ℝ) - 1) ^ 2 * (1 - 1 / ((n : ℝ) - 1)) ^ T)
      ≤ (n : ℝ) * (501 * ((n : ℝ) - 1) ^ 2 * (ε / ((n : ℝ) ^ 3 * Real.exp 6.3))) := by
        rw [← hexpneg]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hn0.le
    _ = ε * (501 / Real.exp 6.3) * ((n : ℝ) * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 3) := by
        field_simp
    _ ≤ ε * 1 * 1 := by
        have a1 : 501 / Real.exp 6.3 ≤ 1 := by rw [div_le_one h6p]; exact h6
        have a2 : (n : ℝ) * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 3 ≤ 1 := by
          rw [div_le_one hn3]; nlinarith
        have a3 : 0 ≤ 501 / Real.exp 6.3 := by positivity
        have a4 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 3 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left a1 hε.le) a2 a4 (by positivity)
    _ = ε := by ring

end StrongDesign
