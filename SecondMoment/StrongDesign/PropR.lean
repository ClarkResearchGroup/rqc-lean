import StrongDesign.AnnealedLyap

/-!
# Propositions R1 and R4: annealed bounds for independently sampled edges

Note `StrongDesign/note/random_edges.md`. Both are Lyapunov bounds for the annealed voter model
(`abarFrom_le_of_lyap`).

## Main results (namespace `StrongDesign`)

* `propR1 : PropR1`: `F(V) = q^{-|V|}` contracts by `1 - (1 - η) c_G`.
* `propR4 : PropR4`: `F(V) = (n - |V|)/|V|` contracts by `1 - κ₀ n ĉ`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem card_of_not_absorbed {V : Finset (Fin n)} (hV : ¬ Absorbed V) : 1 ≤ V.card ∧ V.card + 1 ≤ n := by
  unfold Absorbed at hV
  push Not at hV
  refine ⟨Finset.card_pos.2 hV.1, ?_⟩
  have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hV.2)
  simpa using this

theorem singleton_not_absorbed (hn : 2 ≤ n) (y : Fin n) : ¬ Absorbed ({y} : Finset (Fin n)) := by
  intro h
  rcases h with h | h
  · simp at h
  · have := congrArg Finset.card h
    simp at this
    omega

theorem coefP_ge (q : ℕ) (hq : 2 ≤ q) : 4 / 5 ≤ coefP q := by
  unfold coefP
  have : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem coefEta_le_one (q : ℕ) : coefEta q ≤ 1 := by
  unfold coefEta
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((q : ℝ) - 1)]

/-! ## R1 -/

theorem propR1 : PropR1 := by
  intro n q w cG hq hn hw hsum hcut T y
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqi : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hqi0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  set g : ℕ → ℝ := fun s => ((q : ℝ)⁻¹) ^ s with hg
  let F : Finset (Fin n) → ℝ := fun V => if Absorbed V then 0 else g V.card
  have hFg : ∀ V, F V ≤ g V.card := fun V => by
    simp only [F]; split_ifs
    · exact pow_nonneg hqi0 _
    · exact le_rfl
  have hFnon : ∀ V, ¬ Absorbed V → F V = g V.card := fun V hV => by simp [F, hV]
  have hF0 : ∀ V, Absorbed V → F V = 0 := fun V hV => by simp [F, hV]
  have hF : ∀ V, 0 ≤ F V := fun V => by
    simp only [F]; split_ifs
    · exact le_rfl
    · exact pow_nonneg hqi0 _
  have hone : 0 ≤ 1 - coefEta q := sub_nonneg.2 (coefEta_le_one q)
  have hlyap : ∀ V, ¬ Absorbed V →
      ∑ D, annVoter q w V D * F D ≤ (1 - (1 - coefEta q) * cG) * F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 := ⟨V.card - 1, by omega⟩
    have hle : ∑ D, annVoter q w V D * F D ≤ ∑ D, annVoter q w V D * g D.card :=
      Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hFg D) (annVoter_nonneg hw V D)
    refine hle.trans ?_
    rw [annVoter_apply_sum_card hsum, hFnon V hV, hm]
    have hid : coefP q * g (m + 1 + 1) + (1 - coefP q) * g (m + 1 - 1) - g (m + 1) =
        (coefEta q - 1) * g (m + 1) := by
      simp only [hg, Nat.add_sub_cancel, pow_succ]
      unfold coefP coefEta
      field_simp
      ring
    rw [hid]
    have hgp : 0 ≤ g (m + 1) := pow_nonneg hqi0 _
    have := hcut V hV
    nlinarith [mul_nonneg hone hgp, mul_nonneg (mul_nonneg hone hgp) (sub_nonneg.2 this)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmin : ∀ V, ¬ Absorbed V → g (m + 1) ≤ F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    rw [hFnon V hV]
    exact pow_le_pow_of_le_one hqi0 hqi (by omega)
  have hFmin : 0 < g (m + 1) := pow_pos (by positivity) _
  have := abarFrom_le_of_lyap hw hsum hF hF0 hlyap hFmin hmin T {y}
  rw [hFnon _ (singleton_not_absorbed hn y)] at this
  refine this.trans (le_of_eq ?_)
  simp only [hg, Finset.card_singleton, Nat.add_sub_cancel, pow_succ, pow_zero]
  field_simp
  rw [one_div, inv_pow]
  field_simp

/-! ## R4 -/

theorem r4_step_ge2 (n x p chat C κ : ℝ) (hx2 : 2 ≤ x) (hxn : x + 1 ≤ n) (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1)
    (hchat : 0 ≤ chat) (hC : chat * (x * (n - x)) ≤ C) (hκ : κ ≤ 2 / 3 * (2 * (2 * p - 1) - 1)) :
    (n - x) / x + C * (p * ((n - (x + 1)) / (x + 1)) + (1 - p) * ((n - (x - 1)) / (x - 1)) - (n - x) / x) ≤
      (1 - κ * n * chat) * ((n - x) / x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx1' : 0 < x + 1 := by linarith
  have hx2' : 0 < x ^ 2 - 1 := by nlinarith
  have hnx : 0 ≤ n - x := by linarith
  set d := 2 * p - 1 with hd
  set L := p * ((n - (x + 1)) / (x + 1)) + (1 - p) * ((n - (x - 1)) / (x - 1)) - (n - x) / x with hLdef
  have hL : L = n * (1 - d * x) / (x * (x ^ 2 - 1)) := by
    rw [hLdef, hd]
    field_simp
    ring
  have hL0 : L ≤ 0 := by
    rw [hL]
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 1 ≤ d * x := by nlinarith
      nlinarith
    · positivity
  have h1 : C * L ≤ chat * (x * (n - x)) * L := mul_le_mul_of_nonpos_right hC hL0
  have hkey : κ * (x ^ 2 - 1) ≤ x * (d * x - 1) := by
    have h3 : 2 / 3 * (2 * d - 1) * (x ^ 2 - 1) ≤ x * (d * x - 1) := by
      have hd1 : d ≤ 1 := by rw [hd]; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hx2) (show 0 ≤ (2 - d) * x + 1 - 2 * d by nlinarith)]
    calc κ * (x ^ 2 - 1) ≤ 2 / 3 * (2 * d - 1) * (x ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right hκ hx2'.le
      _ ≤ _ := h3
  have e : -((n - x) / x * κ * n * chat) - chat * (x * (n - x)) * L =
      chat * (n - x) * n * (x * (d * x - 1) - κ * (x ^ 2 - 1)) / (x * (x ^ 2 - 1)) := by
    rw [hL]
    field_simp
    ring
  have h2 : 0 ≤ chat * (n - x) * n * (x * (d * x - 1) - κ * (x ^ 2 - 1)) / (x * (x ^ 2 - 1)) := by
    apply div_nonneg
    · have : (0 : ℝ) ≤ n := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hchat hnx) this) (sub_nonneg.2 hkey)
    · positivity
  nlinarith

theorem r4_step_one (n p chat C κ : ℝ) (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hchat : 0 ≤ chat)
    (hC : chat * (1 * (n - 1)) ≤ C) (hκ : κ ≤ (1 - p / 2) * (n - 1) / n) :
    (n - 1) / 1 + C * (p * ((n - (1 + 1)) / (1 + 1)) + (1 - p) * 0 - (n - 1) / 1) ≤
      (1 - κ * n * chat) * ((n - 1) / 1) := by
  have hn0 : 0 < n := by linarith
  have hκ' : κ * n ≤ (1 - p / 2) * (n - 1) := by rwa [le_div_iff₀ hn0] at hκ
  have hL0 : p * ((n - (1 + 1)) / (1 + 1)) + (1 - p) * 0 - (n - 1) / 1 ≤ -((1 - p / 2) * (n - 1)) := by
    nlinarith
  have h1 : C * (p * ((n - (1 + 1)) / (1 + 1)) + (1 - p) * 0 - (n - 1) / 1) ≤
      chat * (1 * (n - 1)) * (-((1 - p / 2) * (n - 1))) := by
    have hL' : p * ((n - (1 + 1)) / (1 + 1)) + (1 - p) * 0 - (n - 1) / 1 ≤ 0 := by nlinarith
    calc _ ≤ chat * (1 * (n - 1)) * (p * ((n - (1 + 1)) / (1 + 1)) + (1 - p) * 0 - (n - 1) / 1) :=
          mul_le_mul_of_nonpos_right hC hL'
      _ ≤ _ := mul_le_mul_of_nonneg_left hL0 (by nlinarith)
  have h2 : chat * (n - 1) * (κ * n) ≤ chat * (n - 1) * ((1 - p / 2) * (n - 1)) :=
    mul_le_mul_of_nonneg_left hκ' (by nlinarith)
  nlinarith

theorem propR4 : PropR4 := by
  intro n q w chat hq hn hw hsum hchat hcut T y
  have hP := coefP_ge q hq
  have hP1 := Coins.coefP_le_one q
  let G : ℕ → ℝ := fun s => ((n : ℝ) - s) / s
  let F : Finset (Fin n) → ℝ := fun V => G V.card
  have hFc : ∀ V : Finset (Fin n), (V.card : ℝ) ≤ n := fun V => by
    exact_mod_cast (Finset.card_le_univ V).trans (by simp)
  have hF : ∀ V, 0 ≤ F V := fun V => by
    simp only [F, G]
    exact div_nonneg (sub_nonneg.2 (hFc V)) (Nat.cast_nonneg _)
  have hF0 : ∀ V, Absorbed V → F V = 0 := by
    intro V hV
    rcases hV with rfl | rfl <;> simp [F, G]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlyap : ∀ V, ¬ Absorbed V →
      ∑ D, annVoter q w V D * F D ≤ (1 - kappa0 n q * n * chat) * F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    have hs := hcut V hV
    have := annVoter_apply_sum_card (q := q) hsum V G
    show ∑ D, annVoter q w V D * G D.card ≤ _
    rw [this]
    show _ ≤ _ * G V.card
    have hk1 : kappa0 n q ≤ 2 / 3 * (2 * drift q - 1) := min_le_left _ _
    have hk2 : kappa0 n q ≤ (1 - coefP q / 2) * (n - 1) / n := min_le_right _ _
    unfold drift at hk1
    rcases Nat.lt_or_ge V.card 2 with hlt | hge
    · have h1' : V.card = 1 := by omega
      rw [h1'] at hs ⊢
      have := r4_step_one n (coefP q) chat (cutW w V) (kappa0 n q) (by exact_mod_cast (by omega : 2 ≤ n))
        (by linarith) hP1 hchat (by simpa using hs) hk2
      norm_num [G] at this ⊢
      linarith
    · have hx2 : (2 : ℝ) ≤ V.card := by exact_mod_cast hge
      have hxn : (V.card : ℝ) + 1 ≤ n := by exact_mod_cast h2
      have := r4_step_ge2 n V.card (coefP q) chat (cutW w V) (kappa0 n q) hx2 hxn hP hP1 hchat hs hk1
      simp only [G]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]
      exact this
  have hmin : ∀ V, ¬ Absorbed V → 1 / ((n : ℝ) - 1) ≤ F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    have hs : (1 : ℝ) ≤ V.card := by exact_mod_cast h1
    have hsn : (V.card : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    simp only [F, G]
    rw [div_le_div_iff₀ hn1 (by linarith)]
    nlinarith
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := abarFrom_le_of_lyap hw hsum hF hF0 hlyap (one_div_pos.2 hn1) hmin T {y}
  refine this.trans (le_of_eq ?_)
  simp only [F, G, Finset.card_singleton, Nat.cast_one, div_one]
  field_simp

end StrongDesign
