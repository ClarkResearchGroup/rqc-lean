import Designs.Weak.Relative.SecondMoments.SignChain.Labels
import Misc.Designs.Sharpenings.PairsRelative.OneGate

/-!
# The potential after one gate

The potential of a signed partition is `partProd (P.fac θ) X / (1 + θ)` with `P.fac θ = h + θ ψ`, for a weight `ψ` from
`exists_partWeight`.

## Main result

* `exists_pairMean_fac_le`: if there are at most `η n` parts, a gate on a random pair of sites lowers `θ` to
  `θ (1 - κ/n)`, for every `κ` below the rate of the weight `ψ`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration Finset

variable {n : ℕ} {q κ κ' : ℝ}

namespace PartWeight

/-- The factor `h + θ ψ` of a part. -/
def fac (P : PartWeight q κ) (θ : ℝ) (a : ℕ) (t : Bool) : ℝ := partH q a t + θ * P.ψ a t

variable (P : PartWeight q κ) {θ : ℝ}

theorem ψ_nonneg (hq : 2 ≤ q) (a : ℕ) (t : Bool) : 0 ≤ P.ψ a t := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exact (P.ψ_zero t).ge
  · exact (partH_nonneg hq a t).trans (P.h_le a t h)

theorem partH_le_fac (hq : 2 ≤ q) (hθ : 0 ≤ θ) (a : ℕ) (t : Bool) : partH q a t ≤ P.fac θ a t :=
  le_add_of_nonneg_right (mul_nonneg hθ (P.ψ_nonneg hq a t))

theorem fac_pos (hq : 2 ≤ q) (hθ : 0 ≤ θ) (a : ℕ) (t : Bool) (ha : 1 ≤ a) : 0 < P.fac θ a t := by
  linarith only [half_le_partH hq ha t, P.partH_le_fac hq hθ a t]

theorem fac_zero_true (θ : ℝ) : P.fac θ 0 true = 2 := by
  norm_num [fac, partH, spin, P.ψ_zero]

/-- Two parts of any size gain at most a multiple of `θ`. -/
theorem pairGain_le (hq : 2 ≤ q) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (s t : Bool) :
    pairGain q (P.fac θ) a s b t ≤ θ * (5 * P.B + P.B ^ 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  have hB := P.one_le_B
  have hprod : ∀ a s b t, P.fac θ a s * P.fac θ b t ≤ partH q a s * partH q b t + θ * (4 * P.B + P.B ^ 2) := by
    intro a s b t
    have h1 := mul_le_mul (partH_le_two hq a s) (P.ψ_le b t) (P.ψ_nonneg hq b t) zero_le_two
    have h2 := mul_le_mul (P.ψ_le a s) (partH_le_two hq b t) (partH_nonneg hq b t) (by linarith only [hB])
    have h3 := mul_le_mul (P.ψ_le a s) (P.ψ_le b t) (P.ψ_nonneg hq b t) (by linarith only [hB])
    have h4 := mul_le_of_le_one_left (mul_nonneg (P.ψ_nonneg hq a s) (P.ψ_nonneg hq b t)) hθ1
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (h4.trans h3)) hθ
    unfold fac
    linarith only [h5]
  have h0 := pairGain_partH hq a s b t
  have h1 : (1 - eta q) * P.fac θ (a + 1 + (b + 1)) (s == t) ≤
      (1 - eta q) * partH q (a + 1 + (b + 1)) (s == t) + θ * P.B := by
    have h2 := mul_le_mul_of_nonneg_left (P.ψ_le (a + 1 + (b + 1)) (s == t)) hθ
    have h3 : (1 - eta q) * (θ * P.ψ (a + 1 + (b + 1)) (s == t)) ≤ θ * P.ψ (a + 1 + (b + 1)) (s == t) :=
      mul_le_of_le_one_left (mul_nonneg hθ (P.ψ_nonneg hq _ _)) (by linarith only [hη0])
    unfold fac
    linarith only [h2, h3]
  have h2 := mul_le_mul_of_nonneg_left (hprod (a + 1 - 1) s (b + 1 + 1) t) (half_pos hη0).le
  have h3 := mul_le_mul_of_nonneg_left (hprod (a + 1 + 1) s (b + 1 - 1) t) (half_pos hη0).le
  have h4 := mul_le_mul (P.partH_le_fac hq hθ (a + 1) s) (P.partH_le_fac hq hθ (b + 1) t) (partH_nonneg hq _ _)
    ((partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ (a + 1) s))
  have h5 : eta q * (θ * (4 * P.B + P.B ^ 2)) ≤ θ * (4 * P.B + P.B ^ 2) :=
    mul_le_of_le_one_left (mul_nonneg hθ (by positivity)) hη1.le
  unfold pairGain at h0 ⊢
  linarith only [h0, h1, h2, h3, h4, h5]

end PartWeight

theorem pairGain_comm (q : ℝ) (Φ : ℕ → Bool → ℝ) (a : ℕ) (s : Bool) (b : ℕ) (t : Bool) :
    pairGain q Φ a s b t = pairGain q Φ b t a s := by
  have h : (s == t) = (t == s) := by cases s <;> cases t <;> rfl
  rw [pairGain, pairGain, add_comm a b, h]
  ring

/-- `1 - ∑ y ≤ ∏ (1 - y)` for `y ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {y : ι → ℝ} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) :
    1 - ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 - y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 i))
    have h3 := mul_nonneg (h0 i) (sum_nonneg fun j (_ : j ∈ s) => h0 j)
    linarith only [h2, h3]

theorem sum_card_fib (X : SLab n) : ∑ k, ((X.fib k).card : ℝ) = n := by
  have h := card_eq_sum_card_fiberwise (f := X.l) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

theorem card_nonempty_fib (X : SLab n) : #{k | 1 ≤ (X.fib k).card} = X.parts := by
  unfold SLab.parts
  congr 1
  ext k
  rw [mem_filter, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [SLab.fib, Finset.Nonempty]

/-- **One gate on a random pair lowers `θ` to `θ (1 - κ/n)`**, if there are at most `η n` parts. -/
theorem exists_pairMean_fac_le (hq : 2 ≤ q) (P : PartWeight q κ') (hκ0 : 0 ≤ κ) (hκ : κ < κ') (hκ2 : κ ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, 2 ≤ n → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab n, (X.parts : ℝ) ≤ η * n →
      pairMean q (partProd (P.fac θ)) X / (1 + θ) ≤
        partProd (P.fac (θ * (1 - κ / n))) X / (1 + θ * (1 - κ / n)) := by
  have hB := P.one_le_B
  have hB0 : 0 < P.B := by linarith only [hB]
  set δ := P.δ / (2 + P.B) with hδ
  have hδ0 : 0 < δ := div_pos P.δ_pos (by linarith only [hB])
  set C := 4 * (5 * P.B + P.B ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  set c := 2 * (2 + P.B) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨b, hb⟩ := exists_nat_ge (max (P.b₀ : ℝ) (8 * κ * P.B / δ))
  have hbb : P.b₀ ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := P.one_le_b₀.trans hbb
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbκ : 8 * κ * P.B ≤ δ * b := by
    have := (le_max_right _ _).trans hb
    rw [div_le_iff₀ hδ0] at this
    linarith only [this]
  have hκ'0 : 0 < κ' := hκ0.trans_lt hκ
  set E := κ' * (2 * b) + C * b * b * c with hE
  have hE0 : 0 < E := by positivity
  refine ⟨min (1 / (4 * b)) ((κ' - κ) / E), lt_min (by positivity) (div_pos (sub_pos.2 hκ) hE0), ?_⟩
  intro n hn θ hθ hθ1 X hX
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hM1 : (X.parts : ℝ) * (4 * b) ≤ n := by
    have := hX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    exact this
  have hM2 : (X.parts : ℝ) * E ≤ (κ' - κ) * n := by
    have := hX.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
    rwa [div_mul_eq_mul_div, le_div_iff₀ hE0] at this
  have hMone : (1 : ℝ) ≤ X.parts := by exact_mod_cast X.one_le_parts (by omega)
  -- a part of largest size
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun k => (X.fib k).card
  have hgb : b ≤ (X.fib g).card := by
    by_contra hlt
    have h1 : (n : ℝ) ≤ X.parts * b := by
      rw [← sum_card_fib X, ← card_nonempty_fib X, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun k _ => ?_
      split_ifs with h
      · exact_mod_cast (hg k).trans (not_le.1 hlt).le
      · exact_mod_cast (by omega : (X.fib k).card ≤ 0)
    linarith only [h1, hM1, hn0]
  set Φ := P.fac θ with hΦ
  have hfac : ∀ a t, 1 ≤ a → 0 < Φ a t := P.fac_pos hq hθ
  set x : Fin n → ℝ := fun k => θ * P.ψ (X.fib k).card (X.t k) / Φ (X.fib k).card (X.t k) with hx
  have hΦ2 : ∀ a t, Φ a t ≤ 2 + P.B := fun a t => by
    have h1 := mul_le_of_le_one_left (P.ψ_nonneg hq a t) hθ1
    have h2 := P.ψ_le a t
    have h3 := partH_le_two hq a t
    show partH q a t + θ * P.ψ a t ≤ _
    linarith only [h1, h2, h3]
  have hΦh : ∀ a t, 1 ≤ a → 1 / 2 ≤ Φ a t := fun a t ha =>
    (half_le_partH hq ha t).trans (P.partH_le_fac hq hθ a t)
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    div_nonneg (mul_nonneg hθ (P.ψ_nonneg hq _ _)) ((partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _))
  have hxz : ∀ k, (X.fib k).card = 0 → x k = 0 := fun k hk => by simp [hx, hk, P.ψ_zero]
  have hcharge := sum_charge_le (a := fun k => (X.fib k).card) (x := x) (ρ := gainRatio q Φ X) (κ := κ) (κ' := κ')
    (δ := δ) (C := C) (c := c) (M := X.parts) (θ := θ) (B := 2 * P.B) (b := b) (g := g) (sum_card_fib X)
    (by exact_mod_cast (card_nonempty_fib X).le) hκ'0.le hκ0 hθ hC0 hδ0.le hx0 hxz ?_ ?_ ?_ ?_ ?_ hg hgb ?_ ?_ ?_
  rotate_left
  · -- the lower bound on `x`
    intro k hk
    have h1 := hfac _ (X.t k) hk
    have h2 := (half_le_partH hq hk (X.t k)).trans (P.h_le _ (X.t k) hk)
    have h3 := hΦ2 (X.fib k).card (X.t k)
    show θ ≤ c * (θ * P.ψ (X.fib k).card (X.t k) / Φ (X.fib k).card (X.t k))
    rw [mul_div_assoc', le_div_iff₀ h1, hc]
    have h4 := mul_le_mul h3 (by linarith only [h2] : (1 : ℝ) ≤ 2 * P.ψ (X.fib k).card (X.t k)) zero_le_one
      (by linarith only [hB])
    have h5 := mul_le_mul_of_nonneg_left h4 hθ
    linarith only [h5]
  · -- the upper bound on `x`
    intro k
    rcases Nat.eq_zero_or_pos (X.fib k).card with hk | hk
    · rw [hxz k hk]
      positivity
    · show θ * P.ψ (X.fib k).card (X.t k) / Φ (X.fib k).card (X.t k) ≤ θ * (2 * P.B)
      rw [div_le_iff₀ (hfac _ _ hk), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hθ
      have h1 := mul_le_mul_of_nonneg_left (hΦh _ (X.t k) hk) (by linarith only [hB] : 0 ≤ 2 * P.B)
      linarith only [h1, P.ψ_le (X.fib k).card (X.t k)]
  · intro k l
    rw [gainRatio, gainRatio, pairGain_comm, mul_comm (Φ (X.fib k).card (X.t k))]
  · -- against a large part
    intro k l hk hl
    have hl1 : 1 ≤ (X.fib l).card := hb1.trans hl
    have h1 := hfac _ (X.t k) hk
    have h2 := hfac _ (X.t l) hl1
    have hk0 : (0 : ℝ) < (X.fib k).card := by exact_mod_cast hk
    have h3 := P.gain_large θ hθ _ (X.t k) _ (X.t l) hk (hbb.trans hl)
    rw [gainRatio, div_le_iff₀ (mul_pos h1 h2)]
    refine h3.trans ?_
    have h4 : δ * Φ (X.fib k).card (X.t k) ≤ P.δ := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hB])]
      exact mul_le_mul_of_nonneg_left (hΦ2 _ _) P.δ_pos.le
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hθ) h2.le
    have e : κ' / 2 * (x k / (X.fib k).card) * Φ (X.fib k).card (X.t k) =
        θ * (κ' / 2 * (P.ψ (X.fib k).card (X.t k) / (X.fib k).card)) := by
      have := h1.ne'
      simp only [hx]
      field_simp
    have e' := congrArg (fun z => z * Φ (X.fib l).card (X.t l)) e
    show -(θ * (κ' / 2 * (P.ψ (X.fib k).card (X.t k) / (X.fib k).card) + P.δ) * Φ (X.fib l).card (X.t l)) ≤ _
    linarith only [h5, e']
  · -- any two parts
    intro k l hk hl
    have h1 := hΦh _ (X.t k) hk
    have h2 := hΦh _ (X.t l) hl
    have h3 := P.pairGain_le hq hθ hθ1 hk hl (X.t k) (X.t l)
    have h4 := mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
    have h6 : 0 < Φ (X.fib k).card (X.t k) * Φ (X.fib l).card (X.t l) := by linarith only [h4]
    rw [gainRatio, div_le_iff₀ h6]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hθ hC0)
    rw [hC] at h5 ⊢
    linarith only [h3, h5]
  · have h1 := mul_le_mul_of_nonneg_left hMone (by positivity : 0 ≤ κ' * b)
    rw [hE] at hM2
    linarith only [h1, hM2]
  · have h1 := mul_le_mul_of_nonneg_right hbκ hn0.le
    have h2 := mul_le_mul_of_nonneg_left hM1 (mul_nonneg hδ0.le (by linarith only [hbR] : (0 : ℝ) ≤ b))
    linarith only [h1, h2]
  · linarith only [hM1, hn0]
  -- the potential
  have hW0 : 0 ≤ partProd Φ X := prod_nonneg fun k _ => (partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _)
  have hκn : κ / n ≤ 1 := by rw [div_le_one hn0]; linarith only [hκ2, hn']
  have hκn0 : 0 ≤ κ / n := div_nonneg hκ0 hn0.le
  have hx1 : ∀ k, x k ≤ 1 := fun k =>
    div_le_one_of_le₀ (le_add_of_nonneg_left (partH_nonneg hq _ _))
      ((partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _))
  have hy0 : ∀ k, 0 ≤ κ / n * x k := fun k => mul_nonneg hκn0 (hx0 k)
  have hy1 : ∀ k, κ / n * x k ≤ 1 := fun k => (mul_le_of_le_one_left (hx0 k) hκn).trans (hx1 k)
  have hmean : pairMean q (partProd Φ) X ≤ partProd Φ X * (1 - ∑ k ∈ univ.erase g, κ / n * x k) := by
    rw [pairMean_partProd hn q (P.fac_zero_true θ) hfac]
    refine mul_le_mul_of_nonneg_left ?_ hW0
    have hD : (0 : ℝ) < n * (n - 1) := mul_pos hn0 (by linarith only [hn'])
    have hS : 0 ≤ ∑ k ∈ univ.erase g, x k := sum_nonneg fun k _ => hx0 k
    have h1 := mul_le_mul_of_nonneg_left hcharge (one_div_pos.2 hD).le
    have h2 : κ / n * ∑ k ∈ univ.erase g, x k ≤ 1 / (n * (n - 1)) * (κ * n * ∑ k ∈ univ.erase g, x k) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hS
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hn0 hD]
      have := mul_nonneg hκ0 hn0.le
      linarith only [this]
    rw [← mul_sum]
    linarith only [h1, h2]
  have hprod : partProd (P.fac (θ * (1 - κ / n))) X =
      partProd Φ X * ((1 - κ / n * x g) * ∏ k ∈ univ.erase g, (1 - κ / n * x k)) := by
    rw [mul_prod_erase univ (fun k => 1 - κ / n * x k) (mem_univ g), partProd, partProd, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rcases Nat.eq_zero_or_pos (X.fib k).card with hk | hk
    · rw [hxz k hk, hk]
      simp [hΦ, PartWeight.fac, P.ψ_zero]
    · have h1 := (hfac _ (X.t k) hk).ne'
      have e : x k * Φ (X.fib k).card (X.t k) = θ * P.ψ (X.fib k).card (X.t k) := div_mul_cancel₀ _ h1
      have e' : Φ (X.fib k).card (X.t k) = partH q (X.fib k).card (X.t k) + θ * P.ψ (X.fib k).card (X.t k) := rfl
      show partH q (X.fib k).card (X.t k) + θ * (1 - κ / n) * P.ψ (X.fib k).card (X.t k) = _
      linear_combination κ / n * e - e'
  have hxg : 1 + θ * (1 - κ / n) = (1 + θ) * (1 - κ / n * x g) := by
    have hgl := P.ψ_large _ (X.t g) (hbb.trans hgb)
    have hh := half_le_partH hq (hb1.trans hgb) (X.t g)
    have : x g * (1 + θ) = θ := by
      show θ * P.ψ (X.fib g).card (X.t g) / (partH q (X.fib g).card (X.t g) + θ * P.ψ (X.fib g).card (X.t g)) *
        (1 + θ) = θ
      rw [hgl]
      have h1 : partH q (X.fib g).card (X.t g) + θ * partH q (X.fib g).card (X.t g) ≠ 0 := by
        have := mul_nonneg hθ (by linarith only [hh] : 0 ≤ partH q (X.fib g).card (X.t g))
        linarith only [this, hh]
      field_simp
    linear_combination κ / n * this
  have h1θ : 0 < 1 + θ := by linarith only [hθ]
  have hpos : 0 < 1 - κ / n * x g := by
    have h1 : 0 < (1 + θ) * (1 - κ / n * x g) := by
      rw [← hxg]
      have := mul_nonneg hθ (sub_nonneg.2 hκn)
      linarith only [this]
    exact (mul_pos_iff_of_pos_left h1θ).1 h1
  rw [hprod, hxg, div_le_div_iff₀ h1θ (mul_pos h1θ hpos)]
  have h2 := hmean.trans (mul_le_mul_of_nonneg_left (one_sub_sum_le_prod (univ.erase g) hy0 hy1) hW0)
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos h1θ hpos).le
  linarith only [h3]

end StrongDesign

end
