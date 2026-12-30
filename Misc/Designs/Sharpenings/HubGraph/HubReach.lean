import Misc.Designs.Sharpenings.HubGraph.Window

/-!
# Opposite directions: from one site to the hub

**`hubReach : HubReach`**. From every nonempty start the support reaches a given number of hub sites within `O(N)` gates with
positive probability (`reach_seed`). Then it grows in the hub at a rate proportional to `L` (`hub_growth`).

The namespace `Reach` contains the steps: one round of `N` gates adds a site to a finite set in the support with positive
probability (`seed_round`), and the mean of `1/h` after one gate (`hub_step`), where `h` is the number of hub
sites in the support.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

namespace Reach

open Win

/-! ## The seed: one round adds one site -/

/-- The probability that the edge touches the set `Y`. -/
def hits (w : Edge N → ℝ) (Y : Finset (Fin N)) : ℝ := ∑ e, w e * ind (∃ x ∈ Y, Ends x e)

theorem hits_le {w : Edge N → ℝ} (hw : ∀ e, 0 ≤ w e) (Y : Finset (Fin N)) : hits w Y ≤ ∑ x ∈ Y, siteRate w x := by
  have h0 : ∀ (e : Edge N) (z : Fin N), (0 : ℝ) ≤ if Ends z e then w e else 0 := by
    intro e z
    split_ifs
    · exact hw e
    · exact le_rfl
  have h1 : ∑ x ∈ Y, siteRate w x = ∑ e, ∑ x ∈ Y, if Ends x e then w e else 0 := by
    unfold siteRate
    exact sum_comm
  rw [h1]
  unfold hits
  refine sum_le_sum fun e _ => ?_
  by_cases h : ∃ x ∈ Y, Ends x e
  · rw [ind_of h, mul_one]
    obtain ⟨x, hx, hxe⟩ := h
    have h2 : (if Ends x e then w e else 0) = w e := ite_eq_left hxe
    exact h2.ge.trans (single_le_sum (f := fun x => if Ends x e then w e else 0) (fun z _ => h0 e z) hx)
  · rw [ind_of_not h, mul_zero]
    exact sum_nonneg fun z _ => h0 e z

theorem hits_le_card {c C C₁ ε₀ L : ℝ} {blk : Fin N → Fin m} {w μ : Edge N → ℝ} (hg : GoodWeight c C ε₀ L blk w)
    (hN : 1 ≤ N) (hC : C ≤ C₁) (hμ : ∀ e, 0 ≤ μ e) (hμw : ∀ e, μ e ≤ 2 * w e) {Y : Finset (Fin N)} {J : ℕ}
    (hJ : Y.card ≤ J) : hits μ Y ≤ J * (4 * C₁) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hC₁ : 0 ≤ C₁ := (upper_nonneg hg hN).trans hC
  have h1 : ∀ x, siteRate μ x ≤ 4 * C₁ / N := by
    intro x
    have h2 : siteRate μ x ≤ 2 * siteRate w x := by
      unfold siteRate
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      by_cases h : Ends x e
      · rw [ite_eq_left h, ite_eq_left h]
        exact hμw e
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    have h3 := siteRate_le hg hN x
    have h4 : 2 * C / N ≤ 2 * C₁ / N := div_le_div_of_nonneg_right (by linarith only [hC]) hN0.le
    have h5 : 4 * C₁ / (N : ℝ) = 2 * (2 * C₁ / N) := by ring
    rw [h5]
    linarith only [h2, h3, h4]
  have h6 : ∑ x ∈ Y, siteRate μ x ≤ ∑ _x ∈ Y, 4 * C₁ / (N : ℝ) := sum_le_sum fun x _ => h1 x
  rw [sum_const, nsmul_eq_mul] at h6
  have h7 : (Y.card : ℝ) ≤ J := by exact_mod_cast hJ
  have h8 : (0 : ℝ) ≤ 4 * C₁ / N := by positivity
  have h9 : (J : ℝ) * (4 * C₁) / N = J * (4 * C₁ / N) := by ring
  rw [h9]
  exact (hits_le hμ Y).trans (h6.trans (mul_le_mul_of_nonneg_right h7 h8))

theorem sub_gate (e : Edge N) (mk : Mark) {B Y : Finset (Fin N)} (hY : Y ⊆ B) (h : ¬ ∃ x ∈ Y, Ends x e) :
    Y ⊆ gateS e mk B := fun x hx => (mem_gate_of_ne e mk B fun h1 => h ⟨x, hx, h1⟩).2 (hY hx)

/-- If the gate acts on a site of the support and both outputs are not zero, both ends are in the support. -/
theorem gate0_sub (e : Edge N) {B X : Finset (Fin N)} (hb : e.1.1 ∈ B ∨ e.1.2 ∈ B) (hX : X ⊆ B) {y : Fin N}
    (hy : Ends y e) : insert y X ⊆ gateS e 0 B := by
  intro z hz
  by_cases hz1 : e.1.1 = z
  · rw [← hz1]
    exact (gate0_fst e B).2 hb
  · by_cases hz2 : e.1.2 = z
    · rw [← hz2]
      exact (gate0_snd e B).2 hb
    · have hzX : z ∈ X := by
        rcases mem_insert.1 hz with h | h
        · rw [h] at hz1 hz2
          exact (hy.elim hz1 hz2).elim
        · exact h
      exact (mem_gate_of_ne e 0 B fun h => h.elim hz1 hz2).2 (hX hzX)

/-- `f` is at most `D` as long as the support contains `Y`. -/
theorem stp_keep {μ : Edge N → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) {B Y : Finset (Fin N)}
    (hY : Y ⊆ B) {f : Finset (Fin N) → ℝ} {D : ℝ} (h0 : 0 ≤ D) (hf : ∀ A, f A ≤ 1) (hD : ∀ A, Y ⊆ A → f A ≤ D) :
    stp q μ B f ≤ D + (1 - D) * hits μ Y := by
  have h1 : ∀ e, ∑ mk, wt q mk * f (gateS e mk B) ≤ D + (1 - D) * ind (∃ x ∈ Y, Ends x e) := by
    intro e
    by_cases h : ∃ x ∈ Y, Ends x e
    · rw [ind_of h]
      have h2 := (markMean_mono hq fun mk => hf (gateS e mk B)).trans_eq (markMean_const q 1)
      linarith only [h2]
    · rw [ind_of_not h, mul_zero, add_zero]
      exact (markMean_mono hq fun mk => hD _ (sub_gate e mk hY h)).trans_eq (markMean_const q D)
  have h2 : stp q μ B f ≤ ∑ e, μ e * (D + (1 - D) * ind (∃ x ∈ Y, Ends x e)) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) (hμ e)
  have h3 : ∑ e, μ e * (D + (1 - D) * ind (∃ x ∈ Y, Ends x e)) = (∑ e, μ e) * D + (1 - D) * hits μ Y := by
    unfold hits
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have h4 := mul_le_mul_of_nonneg_right hμ1 h0
  linarith only [h2, h3, h4]

/-- The support contains `X` and a further site of `T`. -/
def Got (X T A : Finset (Fin N)) : Prop := ∃ y ∈ T \ X, insert y X ⊆ A

theorem rateTo_sum_ind (μ : Edge N → ℝ) (x : Fin N) (S : Finset (Fin N)) :
    rateTo μ x S = ∑ e : Edge N, μ e * ind ((e.1.1 = x ∧ e.1.2 ∈ S) ∨ (e.1.2 = x ∧ e.1.1 ∈ S)) := by
  unfold rateTo
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (e.1.1 = x ∧ e.1.2 ∈ S) ∨ (e.1.2 = x ∧ e.1.1 ∈ S)
  · rw [ite_eq_left h, ind_of h, mul_one]
  · rw [ite_eq_right h, ind_of_not h, mul_zero]

/-- One gate on a support that contains `X`: it may leave `X`, and it may add a site of `T`. -/
theorem stp_seed {μ : Edge N → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) {B X T : Finset (Fin N)}
    (hX : X ⊆ B) {x₀ : Fin N} (hx₀ : x₀ ∈ X) {f : Finset (Fin N) → ℝ} {D D' : ℝ} (h0 : 0 ≤ D) (hf : ∀ A, f A ≤ 1)
    (hD : ∀ A, X ⊆ A → f A ≤ D) (hD' : ∀ A, Got X T A → f A ≤ D') :
    stp q μ B f ≤ D + (1 - D) * hits μ X - coefA q * (1 - D') * rateTo μ x₀ (T \ X) := by
  obtain ⟨P, hP⟩ : ∃ P : Edge N → Prop, P = fun e =>
    (e.1.1 = x₀ ∧ e.1.2 ∈ T \ X) ∨ (e.1.2 = x₀ ∧ e.1.1 ∈ T \ X) := ⟨_, rfl⟩
  have hrate : rateTo μ x₀ (T \ X) = ∑ e, μ e * ind (P e) := by
    rw [hP]
    exact rateTo_sum_ind μ x₀ (T \ X)
  have h1 : ∀ e, ∑ mk, wt q mk * f (gateS e mk B) ≤
      D + (1 - D) * ind (∃ x ∈ X, Ends x e) - coefA q * (1 - D') * ind (P e) := by
    intro e
    by_cases hg : P e
    · have hg' : (e.1.1 = x₀ ∧ e.1.2 ∈ T \ X) ∨ (e.1.2 = x₀ ∧ e.1.1 ∈ T \ X) := by
        rw [hP] at hg
        exact hg
      have hhit : ∃ x ∈ X, Ends x e := ⟨x₀, hx₀, hg'.imp And.left And.left⟩
      have hgot : Got X T (gateS e 0 B) := by
        rcases hg' with h | h
        · have hb : e.1.1 ∈ B := by
            rw [h.1]
            exact hX hx₀
          exact ⟨e.1.2, h.2, gate0_sub e (Or.inl hb) hX (Or.inr rfl)⟩
        · have hb : e.1.2 ∈ B := by
            rw [h.1]
            exact hX hx₀
          exact ⟨e.1.1, h.2, gate0_sub e (Or.inr hb) hX (Or.inl rfl)⟩
      rw [ind_of hg, ind_of hhit, Fin.sum_univ_three]
      show coefA q * f (gateS e 0 B) + coefB q * f (gateS e 1 B) + coefB q * f (gateS e 2 B) ≤ _
      have k0 := mul_le_mul_of_nonneg_left (hD' _ hgot) (coefA_nonneg hq)
      have k1 := mul_le_mul_of_nonneg_left (hf (gateS e 1 B)) (coefB_nonneg q)
      have k2 := mul_le_mul_of_nonneg_left (hf (gateS e 2 B)) (coefB_nonneg q)
      have k3 := coefA_add_two_coefB q
      linarith only [k0, k1, k2, k3]
    · rw [ind_of_not hg, mul_zero, sub_zero]
      by_cases h : ∃ x ∈ X, Ends x e
      · rw [ind_of h]
        have h2 := (markMean_mono hq fun mk => hf (gateS e mk B)).trans_eq (markMean_const q 1)
        linarith only [h2]
      · rw [ind_of_not h, mul_zero, add_zero]
        exact (markMean_mono hq fun mk => hD _ (sub_gate e mk hX h)).trans_eq (markMean_const q D)
  have h2 : stp q μ B f ≤
      ∑ e, μ e * (D + (1 - D) * ind (∃ x ∈ X, Ends x e) - coefA q * (1 - D') * ind (P e)) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) (hμ e)
  have h3 : ∑ e, μ e * (D + (1 - D) * ind (∃ x ∈ X, Ends x e) - coefA q * (1 - D') * ind (P e)) =
      (∑ e, μ e) * D + (1 - D) * hits μ X - coefA q * (1 - D') * ∑ e, μ e * ind (P e) := by
    unfold hits
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have h4 := mul_le_mul_of_nonneg_right hμ1 h0
  rw [hrate]
  linarith only [h2, h3, h4]

theorem stp_of_zero {μ : Edge N → ℝ} (h : ∀ e, μ e = 0) (B : Finset (Fin N)) (f : Finset (Fin N) → ℝ) :
    stp q μ B f = 0 := by
  unfold stp
  exact sum_eq_zero fun e _ => by rw [h e, zero_mul]

open Classical in
/-- The bound for the probability of failure when `i` gates are to come. -/
def seedPot (X T : Finset (Fin N)) (u ρ : ℝ) (i : ℕ) (A : Finset (Fin N)) : ℝ :=
  if Got X T A then 1 - ρ ^ i else if X ⊆ A then 1 - u * (i / N) * ρ ^ i else 1

section SeedPot

variable {X T : Finset (Fin N)} {u ρ : ℝ}

theorem seedPot_got {i : ℕ} {A : Finset (Fin N)} (h : Got X T A) : seedPot X T u ρ i A = 1 - ρ ^ i := by
  unfold seedPot
  exact ite_eq_left h

theorem seedPot_sub {i : ℕ} {A : Finset (Fin N)} (h : ¬ Got X T A) (h1 : X ⊆ A) :
    seedPot X T u ρ i A = 1 - u * (i / N) * ρ ^ i := by
  unfold seedPot
  rw [ite_eq_right h, ite_eq_left h1]

theorem seedPot_not {i : ℕ} {A : Finset (Fin N)} (h : ¬ Got X T A) (h1 : ¬ X ⊆ A) : seedPot X T u ρ i A = 1 := by
  unfold seedPot
  rw [ite_eq_right h, ite_eq_right h1]

theorem frac_bounds (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 ≤ ρ) (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N) :
    0 ≤ u * (i / N) * ρ ^ i ∧ u * (i / N) * ρ ^ i ≤ ρ ^ i := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have h2 : (i : ℝ) / N ≤ 1 := by
    rw [div_le_iff₀ hN0, one_mul]
    exact_mod_cast hi
  have h3 : 0 ≤ ρ ^ i := pow_nonneg hρ0 i
  exact ⟨mul_nonneg (mul_nonneg hu0 h1) h3, mul_le_of_le_one_left h3 (mul_le_one_aux hu1 h1 h2)⟩

theorem seedPot_le_one (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 ≤ ρ) (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N)
    (A : Finset (Fin N)) : seedPot X T u ρ i A ≤ 1 := by
  by_cases h : Got X T A
  · rw [seedPot_got h]
    linarith only [pow_nonneg hρ0 i]
  · by_cases h1 : X ⊆ A
    · rw [seedPot_sub h h1]
      linarith only [(frac_bounds hu0 hu1 hρ0 hN hi).1]
    · exact (seedPot_not h h1).le

theorem seedPot_nonneg (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N)
    (A : Finset (Fin N)) : 0 ≤ seedPot X T u ρ i A := by
  have h2 : ρ ^ i ≤ 1 := pow_le_one₀ hρ0 hρ1
  by_cases h : Got X T A
  · rw [seedPot_got h]
    linarith only [h2]
  · by_cases h1 : X ⊆ A
    · rw [seedPot_sub h h1]
      linarith only [(frac_bounds hu0 hu1 hρ0 hN hi).2, h2]
    · exact zero_le_one.trans (seedPot_not h h1).ge

theorem seedPot_le (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 ≤ ρ) (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N)
    {A : Finset (Fin N)} (hA : X ⊆ A) : seedPot X T u ρ i A ≤ 1 - u * (i / N) * ρ ^ i := by
  by_cases h : Got X T A
  · rw [seedPot_got h]
    linarith only [(frac_bounds hu0 hu1 hρ0 hN hi).2]
  · exact (seedPot_sub h hA).le

/-- The potential does not increase on average. -/
theorem seedPot_step {μ : Edge N → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ = 1 - β / N) {x₀ : Fin N} (hx₀ : x₀ ∈ X)
    (hh : ∀ Y : Finset (Fin N), Y.card ≤ X.card + 1 → hits μ Y ≤ β / N) (hr : u / N ≤ coefA q * rateTo μ x₀ (T \ X))
    {i : ℕ} (hi : i < N) (B : Finset (Fin N)) :
    stp q μ B (seedPot X T u ρ i) ≤ seedPot X T u ρ (i + 1) B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hβN : 0 ≤ β / N := by positivity
  have hρ1 : ρ ≤ 1 := by linarith only [hρ, hβN]
  have hpi : 0 ≤ ρ ^ i := pow_nonneg hρ0 i
  have hpi1 : ρ ^ i ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hle : ∀ A, seedPot X T u ρ i A ≤ 1 := fun A => seedPot_le_one hu0 hu1 hρ0 hN hi.le A
  have hsucc : ρ ^ (i + 1) = ρ ^ i - ρ ^ i * (β / N) := by
    rw [pow_succ, hρ]
    ring
  by_cases h : Got X T B
  · rw [seedPot_got h]
    obtain ⟨y, hy, hyB⟩ := h
    have hyX : y ∉ X := (mem_sdiff.1 hy).2
    have h1 := stp_keep hμ hμ1 hq hyB (f := seedPot X T u ρ i) (D := 1 - ρ ^ i) (by linarith only [hpi1]) hle
      fun A hA => (seedPot_got ⟨y, hy, hA⟩).le
    have h2 := mul_le_mul_of_nonneg_left (hh (insert y X) (card_insert_of_notMem hyX).le) hpi
    rw [hsucc]
    linarith only [h1, h2]
  · by_cases hX : X ⊆ B
    · rw [seedPot_sub h hX]
      obtain ⟨F, hF⟩ : ∃ F : ℝ, F = u * (i / N) * ρ ^ i := ⟨_, rfl⟩
      have hF0 : 0 ≤ F := by
        rw [hF]
        exact (frac_bounds hu0 hu1 hρ0 hN hi.le).1
      have hF1 : F ≤ 1 := by
        rw [hF]
        exact (frac_bounds hu0 hu1 hρ0 hN hi.le).2.trans hpi1
      have h1 := stp_seed hμ hμ1 hq hX hx₀ (T := T) (f := seedPot X T u ρ i) (D := 1 - F) (D' := 1 - ρ ^ i)
        (by linarith only [hF1]) hle (fun A hA => by
          rw [hF]
          exact seedPot_le hu0 hu1 hρ0 hN hi.le hA) fun A hA => (seedPot_got hA).le
      have h2 := mul_le_mul_of_nonneg_left (hh X (Nat.le_succ _)) hF0
      have h3 := mul_le_mul_of_nonneg_left hr hpi
      have h4 : u * (((i + 1 : ℕ) : ℝ) / N) * ρ ^ (i + 1) = F - F * (β / N) + ρ ^ i * (u / N) -
          ρ ^ i * (u / N) * (β / N) := by
        rw [hsucc, hF]
        push_cast
        ring
      have h5 : 0 ≤ ρ ^ i * (u / N) * (β / N) := mul_nonneg (mul_nonneg hpi (div_nonneg hu0 hN0.le)) hβN
      rw [h4]
      linarith only [h1, h2, h3, h5]
    · rw [seedPot_not h hX]
      exact stp_le_const hμ hμ1 hq B zero_le_one fun e mk => hle (gateS e mk B)

end SeedPot

theorem exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 := Real.add_one_le_exp (2 * x)
  have h3 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : 0 ≤ x * (1 - 2 * x) := mul_nonneg h0 (by linarith only [h1])
  have h5 : (1 - x) * (2 * x + 1) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h2 (by linarith only [h1])
  have h6 : 1 ≤ (1 - x) * Real.exp (2 * x) := by linarith only [h4, h5]
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-(2 * x))).le
  have h8 : Real.exp (-(2 * x)) * ((1 - x) * Real.exp (2 * x)) =
      (1 - x) * (Real.exp (-(2 * x)) * Real.exp (2 * x)) := by ring
  rw [h8, h3] at h7
  linarith only [h7]

theorem coefA_le_one (q : ℕ) : coefA q ≤ 1 := by
  linarith only [coefA_add_two_coefB q, coefB_nonneg q]

theorem three_coefB_le (hq : 2 ≤ q) : 3 * coefB q ≤ coefA q := by
  have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
  have h3 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have h4 : 3 * coefB q = 3 / ((q : ℝ) ^ 2 + 1) := by
    unfold coefB
    ring
  rw [h4]
  unfold coefA
  exact div_le_div_of_nonneg_right (by linarith only [h2]) h3.le

/-- **One round of `N` gates.** If the site `x₀` of `X` meets `T \ X` with probability `c₁/N` at least, the support contains `X`
and a further site of `T` after `N` gates, with probability bounded below. -/
theorem seed_round {ε c C C₁ L c₁ : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} {v : Policy N} (hq : 2 ≤ q)
    (hg : GoodWeight c C (1 / 4) L blk w) (hv : IsPolicy ε w v) (hε : ε ≤ 1 / 2) (hN : 1 ≤ N) (hC : C ≤ C₁)
    {J : ℕ} (hJN : 2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)) ≤ N) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) {X T : Finset (Fin N)}
    (hXJ : X.card ≤ J) {x₀ : Fin N} (hx₀ : x₀ ∈ X) (hr : c₁ / N ≤ rateTo w x₀ (T \ X)) {s : ℕ} (hs : 6 * N ≤ s)
    (U B : Finset (Fin N)) (hXB : X ⊆ B) :
    prb q v s N U B (Got X T) ≤ 1 - coefA q * c₁ / 2 * Real.exp (-(2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)))) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hC₁ : 0 ≤ C₁ := (upper_nonneg hg hN).trans hC
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ((J + 1 : ℕ) : ℝ) * (4 * C₁) := ⟨_, rfl⟩
  rw [← hβ] at hJN ⊢
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    positivity
  have hx0 : 0 ≤ β / N := by positivity
  have hx1 : β / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN0]
    linarith only [hJN]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - β / N := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by linarith only [hρ, hx1]
  have hρ1 : ρ ≤ 1 := by linarith only [hρ, hx0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = coefA q * c₁ / 2 := ⟨_, rfl⟩
  have hA0 := coefA_nonneg hq1
  have hA1 := coefA_le_one q
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hu1 : u ≤ 1 := by
    have h1 := mul_le_one_aux hA1 hc₁.le hc₁1
    linarith only [h1, hu, hu0]
  have hstep : ∀ i, i < N → ∀ U B : Finset (Fin N),
      stp q (v (s + i) U) B (seedPot X T u ρ i) ≤ seedPot X T u ρ (i + 1) B := by
    intro i hi U B
    by_cases hU : (U.card : ℝ) ≤ ε * (((s + i : ℕ) : ℝ) + 1)
    · have hst : (6 : ℝ) * N ≤ 1 * ((s + i : ℕ) : ℝ) := by
        rw [one_mul]
        exact_mod_cast hs.trans (Nat.le_add_right s i)
      have hup : ∀ e, v (s + i) U e ≤ 2 * w e := fun e => by
        have h1 := hv.le_of_large hg.nonneg one_pos le_rfl hN hst U e
        linarith only [h1]
      refine seedPot_step (hv.nonneg _ _) (hv.sum_le _ _) hq1 hN hβ0 hu0 hu1 hρ0 hρ hx₀ (fun Y hY => ?_) ?_ hi B
      · rw [hβ]
        exact hits_le_card hg hN hC (hv.nonneg _ _) hup (hY.trans (Nat.succ_le_succ hXJ))
      · have h1 : 1 / 2 * rateTo w x₀ (T \ X) ≤ rateTo (v (s + i) U) x₀ (T \ X) := by
          rw [rateTo_sum_ind, rateTo_sum_ind, mul_sum]
          refine sum_le_sum fun e _ => ?_
          have h2 := hv.lower (s + i) U e hU
          have h3 := mul_le_mul_of_nonneg_right hε (hg.nonneg e)
          have h4 : 1 / 2 * w e ≤ v (s + i) U e := by linarith only [h2, h3]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h4 (ind_nonneg _)
        have h5 : c₁ / 2 / N ≤ rateTo (v (s + i) U) x₀ (T \ X) := by
          have h6 : c₁ / 2 / (N : ℝ) = 1 / 2 * (c₁ / N) := by ring
          rw [h6]
          linarith only [h1, hr]
        have h7 : u / N = coefA q * (c₁ / 2 / N) := by
          rw [hu]
          ring
        rw [h7]
        exact mul_le_mul_of_nonneg_left h5 hA0
    · have h0 : ∀ e, v (s + i) U e = 0 := fun e => hv.stop (s + i) U e (not_le.1 hU)
      rw [stp_of_zero h0]
      exact seedPot_nonneg hu0 hu1 hρ0 hρ1 hN hi B
  have h1 := polMean_le_of_step hv.nonneg hq1 (seedPot X T u ρ) s N hstep U B
  have h2 : prb q v s N U B (Got X T) ≤
      polMean v s N U fun S => suppEx q S.reverse fun φ => seedPot X T u ρ 0 (φ B) := by
    unfold prb
    refine polMean_mono hv.nonneg s N U fun S _ => suppEx_mono_nested hq1 S.reverse fun φ _ _ => ?_
    by_cases h : Got X T (φ B)
    · rw [ind_of_not (not_not.2 h)]
      exact seedPot_nonneg hu0 hu1 hρ0 hρ1 hN (Nat.zero_le N) (φ B)
    · refine (ind_le_one _).trans (le_of_eq ?_)
      by_cases h' : X ⊆ φ B
      · rw [seedPot_sub h h', Nat.cast_zero, zero_div, mul_zero, zero_mul, sub_zero]
      · rw [seedPot_not h h']
  have h3 : seedPot X T u ρ N B ≤ 1 - u * (N / N) * ρ ^ N := seedPot_le hu0 hu1 hρ0 hN le_rfl hXB
  rw [div_self hN0.ne', mul_one] at h3
  have h4 : Real.exp (-(2 * β)) ≤ ρ ^ N := by
    have h5 := pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_sub hx0 hx1) N
    rw [← hρ, ← Real.exp_nat_mul] at h5
    have h6 : (N : ℝ) * -(2 * (β / N)) = -(2 * β) := by
      have h7 : (N : ℝ) * (β / N) = β := by
        rw [← mul_div_assoc, mul_comm, mul_div_assoc, div_self hN0.ne', mul_one]
      linarith only [h7]
    rwa [h6] at h5
  have h5 := mul_le_mul_of_nonneg_left h4 hu0
  rw [← hu]
  linarith only [h1, h2, h3, h5]

theorem rateTo_sdiff {c C C₁ ε₀ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hg : GoodWeight c C ε₀ L blk w)
    (hN : 1 ≤ N) (hC : C ≤ C₁) (x : Fin N) (X T : Finset (Fin N)) :
    rateTo w x T - X.card * (2 * C₁ / (N : ℝ) ^ 2) ≤ rateTo w x (T \ X) := by
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have h1 : rateTo w x T ≤ rateTo w x (T \ X) + rateTo w x X := by
    rw [rateTo_ind, rateTo_ind, rateTo_ind, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pw_nonneg hg.nonneg x y)
    by_cases h : y ∈ X
    · rw [ind_of h]
      linarith only [ind_le_one (y ∈ T), ind_nonneg (y ∈ T \ X)]
    · have h2 : ind (y ∈ T) ≤ ind (y ∈ T \ X) := ind_mono fun h1 => mem_sdiff.2 ⟨h1, h⟩
      linarith only [h2, ind_nonneg (y ∈ X)]
  have h2 := rateTo_le hg hN x X
  have h3 : 2 * C / (N : ℝ) ^ 2 ≤ 2 * C₁ / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith only [hC]) hN2
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)
  linarith only [h1, h2, h4]

/-! ## The growth in the hub: one gate -/

/-- The inverse of `h`, and `1` for `h = 0`. -/
def iv (h : ℕ) : ℝ := 1 / max 1 (h : ℝ)

theorem one_le_max (h : ℕ) : (1 : ℝ) ≤ max 1 (h : ℝ) := le_max_left _ _

theorem iv_nonneg (h : ℕ) : 0 ≤ iv h := by
  have h1 := one_le_max h
  unfold iv
  exact div_nonneg zero_le_one (by linarith only [h1])

theorem iv_le_one (h : ℕ) : iv h ≤ 1 := by
  have h1 := one_le_max h
  unfold iv
  rw [div_le_iff₀ (by linarith only [h1])]
  linarith only [h1]

theorem iv_eq {h : ℕ} (h1 : 1 ≤ h) : iv h = 1 / (h : ℝ) := by
  have h2 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  unfold iv
  rw [max_eq_right h2]

theorem iv_le {h : ℕ} {z : ℝ} (hz : 0 < z) (h1 : z ≤ h) : iv h ≤ 1 / z := by
  unfold iv
  exact one_div_le_one_div_of_le hz (h1.trans (le_max_right _ _))

/-- If `h < z`, then `z iv h` is at least one. -/
theorem one_le_mul_iv {h : ℕ} {z : ℝ} (hz : 1 ≤ z) (h1 : (h : ℝ) ≤ z) : 1 ≤ z * iv h := by
  have h2 := one_le_max h
  unfold iv
  rw [mul_one_div, le_div_iff₀ (by linarith only [h2]), one_mul]
  exact max_le hz h1

theorem iv_shift {h h' : ℕ} {D g l : ℝ} (hh : 2 ≤ h) (h1 : (h' : ℝ) = h + D) (hD : D = -1 ∨ D = 0 ∨ D = 1)
    (hg : 2 * g = 1 / (h : ℝ) - 1 / ((h : ℝ) + 1)) (hl : 2 * l = 1 / ((h : ℝ) - 1) - 1 / (h : ℝ)) :
    iv h' = 1 / (h : ℝ) - g * (D * (D + 1)) + l * (D * (D - 1)) := by
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have h3 : (1 : ℝ) ≤ h' := by
    rcases hD with h4 | h4 | h4
    · rw [h1, h4]
      linarith only [h2]
    · rw [h1, h4]
      linarith only [h2]
    · rw [h1, h4]
      linarith only [h2]
  unfold iv
  rw [max_eq_right h3, h1]
  rcases hD with h4 | h4 | h4
  · rw [h4]
    have e1 : (h : ℝ) + -1 = h - 1 := by ring
    rw [e1]
    linear_combination (-1 : ℝ) * hl
  · rw [h4, add_zero]
    ring
  · rw [h4]
    linear_combination hg

theorem ind_cases (P : Prop) : ind P = 0 ∨ ind P = 1 := by
  by_cases h : P
  · exact Or.inr (ind_of h)
  · exact Or.inl (ind_of_not h)

theorem ind_inter (x : Fin N) (B A : Finset (Fin N)) : ind (x ∈ B ∩ A) = ind (x ∈ A) * ind (x ∈ B) := by
  by_cases hA : x ∈ A
  · by_cases hB : x ∈ B
    · rw [ind_of hA, ind_of hB, ind_of (mem_inter.2 ⟨hB, hA⟩), one_mul]
    · have h : x ∉ B ∩ A := fun h => hB (mem_inter.1 h).1
      rw [ind_of_not h, ind_of_not hB, mul_zero]
  · have h : x ∉ B ∩ A := fun h => hA (mem_inter.1 h).2
    rw [ind_of_not h, ind_of_not hA, zero_mul]

theorem ind_sdiff (x : Fin N) (A B : Finset (Fin N)) : ind (x ∈ A \ B) = ind (x ∈ A) * (1 - ind (x ∈ B)) := by
  by_cases hA : x ∈ A
  · by_cases hB : x ∈ B
    · have h : x ∉ A \ B := fun h => (mem_sdiff.1 h).2 hB
      rw [ind_of_not h, ind_of hB, sub_self, mul_zero]
    · rw [ind_of hA, ind_of_not hB, ind_of (mem_sdiff.2 ⟨hA, hB⟩), sub_zero, one_mul]
  · have h : x ∉ A \ B := fun h => hA (mem_sdiff.1 h).1
    rw [ind_of_not h, ind_of_not hA, zero_mul]

/-- The change of the number of sites is `-1`, `0` or `1`, for each of the three outcomes. Here `a, b` say whether the first end
is in the hub and in the support, and `a', b'` the same for the second end. -/
theorem change_cases {a b a' b' : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (ha' : a' = 0 ∨ a' = 1)
    (hb' : b' = 0 ∨ b' = 1) :
    (a * (1 - b) * b' + a' * (1 - b') * b = -1 ∨ a * (1 - b) * b' + a' * (1 - b') * b = 0 ∨
      a * (1 - b) * b' + a' * (1 - b') * b = 1) ∧
    (a * (1 - b) * b' - a' * b' = -1 ∨ a * (1 - b) * b' - a' * b' = 0 ∨ a * (1 - b) * b' - a' * b' = 1) ∧
    (a' * (1 - b') * b - a * b = -1 ∨ a' * (1 - b') * b - a * b = 0 ∨ a' * (1 - b') * b - a * b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    norm_num

/-- The mean over the three outcomes, in terms of the gain `g` and the loss `l`. -/
theorem edge_real {a b a' b' g l p r t : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (ha' : a' = 0 ∨ a' = 1)
    (hb' : b' = 0 ∨ b' = 1) (hg : 0 ≤ g) (hl : 0 ≤ l) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + r + r = 1) :
    p * (t - g * ((a * (1 - b) * b' + a' * (1 - b') * b) * (a * (1 - b) * b' + a' * (1 - b') * b + 1)) +
        l * ((a * (1 - b) * b' + a' * (1 - b') * b) * (a * (1 - b) * b' + a' * (1 - b') * b - 1))) +
      r * (t - g * ((a * (1 - b) * b' - a' * b') * (a * (1 - b) * b' - a' * b' + 1)) +
        l * ((a * (1 - b) * b' - a' * b') * (a * (1 - b) * b' - a' * b' - 1))) +
      r * (t - g * ((a' * (1 - b') * b - a * b) * (a' * (1 - b') * b - a * b + 1)) +
        l * ((a' * (1 - b') * b - a * b) * (a' * (1 - b') * b - a * b - 1))) ≤
      t - p * (2 * g) * (a * b * (a' * (1 - b')) + a' * b' * (a * (1 - b))) +
        r * (2 * l) * (a * b * (1 - a' * (1 - b')) + a' * b' * (1 - a * (1 - b))) := by
  have ht : p * t + r * t + r * t = t := by rw [← add_mul, ← add_mul, hpr, one_mul]
  have h1 := mul_nonneg hp hg
  have h2 := mul_nonneg hp hl
  have h3 := mul_nonneg hr hg
  have h4 := mul_nonneg hr hl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    linarith only [ht, h1, h2, h3, h4]

/-- The pair `(x, y)` can add the site `y` of `A` to the support. -/
def gi (A B : Finset (Fin N)) (x y : Fin N) : ℝ := ind (x ∈ B ∩ A) * ind (y ∈ A \ B)

/-- The pair `(x, y)` can only remove the site `x` of `A` from the support. -/
def lo (A B : Finset (Fin N)) (x y : Fin N) : ℝ := ind (x ∈ B ∩ A) * (1 - ind (y ∈ A \ B))

theorem gi_nonneg (A B : Finset (Fin N)) (x y : Fin N) : 0 ≤ gi A B x y := mul_nonneg (ind_nonneg _) (ind_nonneg _)

theorem lo_nonneg (A B : Finset (Fin N)) (x y : Fin N) : 0 ≤ lo A B x y :=
  mul_nonneg (ind_nonneg _) (sub_nonneg.2 (ind_le_one _))

theorem iv_edge (hq : 1 ≤ q) (e : Edge N) (A B : Finset (Fin N)) (hh : 2 ≤ (B ∩ A).card) {g l : ℝ} (hg0 : 0 ≤ g)
    (hl0 : 0 ≤ l) (hg : 2 * g = 1 / ((B ∩ A).card : ℝ) - 1 / (((B ∩ A).card : ℝ) + 1))
    (hl : 2 * l = 1 / (((B ∩ A).card : ℝ) - 1) - 1 / ((B ∩ A).card : ℝ)) :
    ∑ mk, wt q mk * iv (gateS e mk B ∩ A).card ≤ 1 / ((B ∩ A).card : ℝ) -
      coefA q * (2 * g) * (gi A B e.1.1 e.1.2 + gi A B e.1.2 e.1.1) +
      coefB q * (2 * l) * (lo A B e.1.1 e.1.2 + lo A B e.1.2 e.1.1) := by
  obtain ⟨c0, c1, c2⟩ := cnt_gate e A B
  unfold up at c0 c1 c2
  rw [ind_sdiff, ind_sdiff] at c0
  rw [ind_sdiff, ind_inter] at c1
  rw [ind_sdiff, ind_inter] at c2
  have ka := ind_cases (e.1.1 ∈ A)
  have kb := ind_cases (e.1.1 ∈ B)
  have ka' := ind_cases (e.1.2 ∈ A)
  have kb' := ind_cases (e.1.2 ∈ B)
  obtain ⟨d0, d1, d2⟩ := change_cases ka kb ka' kb'
  have i0 := iv_shift hh c0 d0 hg hl
  have i1 := iv_shift hh c1 d1 hg hl
  have i2 := iv_shift hh c2 d2 hg hl
  have key := edge_real (t := 1 / ((B ∩ A).card : ℝ)) ka kb ka' kb' hg0 hl0 (coefA_nonneg hq) (coefB_nonneg q)
    (coefA_add_two_coefB q)
  rw [Fin.sum_univ_three]
  show coefA q * iv (gateS e 0 B ∩ A).card + coefB q * iv (gateS e 1 B ∩ A).card +
    coefB q * iv (gateS e 2 B ∩ A).card ≤ _
  rw [i0, i1, i2]
  unfold gi lo
  rw [ind_inter e.1.1 B A, ind_inter e.1.2 B A, ind_sdiff e.1.1 A B, ind_sdiff e.1.2 A B]
  exact key

/-- The gain `2g = 1/h - 1/(h+1)` and the loss `2l = 1/(h-1) - 1/h`. -/
theorem gain_facts {h g l t : ℝ} (hh : 41 ≤ h) (ht : t = 1 / h) (hg : 2 * g = 1 / h - 1 / (h + 1))
    (hl : 2 * l = 1 / (h - 1) - 1 / h) :
    0 ≤ g ∧ 0 ≤ l ∧ 2 * l ≤ 21 / 20 * (2 * g) ∧ 41 / 42 * t ≤ 2 * g * h ∧ 2 * g * h ≤ t := by
  have h0 : 0 < h := by linarith only [hh]
  have h1 : 0 < h + 1 := by linarith only [hh]
  have h2 : 0 < h - 1 := by linarith only [hh]
  have h0' := h0.ne'
  have h1' := h1.ne'
  have h2' := h2.ne'
  have e1 : 1 / h - 1 / (h + 1) = 1 / (h * (h + 1)) := by
    rw [div_sub_div _ _ h0' h1']
    congr 1
    ring
  have e2 : 1 / (h - 1) - 1 / h = 1 / (h * (h - 1)) := by
    rw [div_sub_div _ _ h2' h0', mul_comm (h - 1) h]
    congr 1
    ring
  have e3 : 2 * g * h = 1 / (h + 1) := by
    rw [hg, e1, div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_pos h0 h1).ne' h1']
    ring
  have p1 : 0 < 1 / (h * (h + 1)) := by positivity
  have p2 : 0 < 1 / (h * (h - 1)) := one_div_pos.2 (mul_pos h0 h2)
  refine ⟨by linarith only [hg, e1, p1], by linarith only [hl, e2, p2], ?_, ?_, ?_⟩
  · have e4 : 21 / 20 * (1 / (h * (h + 1))) = 21 / (20 * (h * (h + 1))) := by
      rw [div_mul_div_comm, mul_one]
    rw [hl, hg, e1, e2, e4, div_le_div_iff₀ (mul_pos h0 h2) (by positivity)]
    have h3 : 0 ≤ h * (h - 41) := mul_nonneg h0.le (by linarith only [hh])
    linarith only [h3]
  · have e4 : 41 / 42 * (1 / h) = 41 / (42 * h) := by
      rw [div_mul_div_comm, mul_one]
    rw [e3, ht, e4, div_le_div_iff₀ (by positivity) h1]
    linarith only [hh]
  · rw [e3, ht]
    exact one_div_le_one_div_of_le h0 (le_add_of_nonneg_right zero_le_one)

theorem gain_real {h T I D A₀ B₀ g l t : ℝ} (hh : 41 ≤ h) (ht : t = 1 / h) (hT : 0 ≤ T) (hB : 0 ≤ B₀)
    (hA : 3 * B₀ ≤ A₀) (hg : 2 * g = 1 / h - 1 / (h + 1)) (hl : 2 * l = 1 / (h - 1) - 1 / h)
    (hI : 19 / 20 * (h * T) ≤ I) (hD : D ≤ 2 * I + 3 / 20 * (h * T)) :
    t - A₀ * (2 * g) * (19 / 20 * I) + B₀ * (2 * l) * (21 / 20 * D) ≤ (1 - B₀ * T / 4) * t := by
  obtain ⟨g0, l0, hlg, hgh, _⟩ := gain_facts hh ht hg hl
  have h0 : 0 < h := by linarith only [hh]
  have t0 : 0 ≤ t := by
    rw [ht]
    positivity
  have hhT : 0 ≤ h * T := mul_nonneg h0.le hT
  have I0 : 0 ≤ I := by linarith only [hI, hhT]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * l := ⟨_, rfl⟩
  rw [← ha, ← hb] at hlg
  rw [← ha] at hgh
  rw [← ha, ← hb]
  have a0 : 0 ≤ a := by linarith only [ha, g0]
  have b0 : 0 ≤ b := by linarith only [hb, l0]
  have p1 : b * D ≤ 21 / 20 * a * (2 * I + 3 / 20 * (h * T)) :=
    (mul_le_mul_of_nonneg_left hD b0).trans (mul_le_mul_of_nonneg_right hlg (by linarith only [I0, hhT]))
  have q1 := mul_le_mul_of_nonneg_left p1 hB
  have q2 := mul_le_mul_of_nonneg_right hA (mul_nonneg a0 I0)
  have q3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI a0) hB
  have q4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgh hT) hB
  have q5 : 0 ≤ B₀ * (t * T) := mul_nonneg hB (mul_nonneg t0 hT)
  obtain ⟨x1, hx1⟩ : ∃ x : ℝ, x = A₀ * (a * I) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x : ℝ, x = B₀ * (a * I) := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x : ℝ, x = B₀ * (a * (h * T)) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x : ℝ, x = B₀ * (b * D) := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ x : ℝ, x = B₀ * (t * T) := ⟨_, rfl⟩
  have r1 : x4 ≤ 21 / 20 * (2 * x2 + 3 / 20 * x3) := by
    rw [hx4, hx2, hx3]
    linarith only [q1]
  have r2 : 3 * x2 ≤ x1 := by
    rw [hx1, hx2]
    linarith only [q2]
  have r3 : 19 / 20 * x3 ≤ x2 := by
    rw [hx2, hx3]
    linarith only [q3]
  have r4 : 41 / 42 * x5 ≤ x3 := by
    rw [hx5, hx3]
    linarith only [q4]
  have r5 : 0 ≤ x5 := q5.trans hx5.ge
  have e1 : t - A₀ * a * (19 / 20 * I) + B₀ * b * (21 / 20 * D) = t - 19 / 20 * x1 + 21 / 20 * x4 := by
    rw [hx1, hx4]
    ring
  have e2 : (1 - B₀ * T / 4) * t = t - x5 / 4 := by
    rw [hx5]
    ring
  rw [e1, e2]
  linarith only [r1, r2, r3, r4, r5]

theorem loss_real {h D B₀ g l t C₁ L M N' : ℝ} (hh : 41 ≤ h) (ht : t = 1 / h) (_hB : 0 ≤ B₀) (hB1 : B₀ ≤ 1)
    (hg : 2 * g = 1 / h - 1 / (h + 1)) (hl : 2 * l = 1 / (h - 1) - 1 / h) (hD0 : 0 ≤ D) (hN : 0 < N')
    (hC : 0 ≤ C₁) (hL : 0 ≤ L) (hD : D ≤ h * (2 * C₁ / N')) (hM : 0 < M) (hhM : M ≤ h) :
    t + B₀ * (2 * l) * (21 / 20 * D) ≤ (1 - B₀ * (L / N') / 4) * t + (5 * C₁ + L) / (N' * M) := by
  obtain ⟨_, l0, hlg, _, hgh⟩ := gain_facts hh ht hg hl
  have h0 : 0 < h := by linarith only [hh]
  have t0 : 0 ≤ t := by
    rw [ht]
    positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * l := ⟨_, rfl⟩
  rw [← hb] at hlg
  rw [← hb]
  have b0 : 0 ≤ b := by linarith only [hb, l0]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₁ / N' := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = L / N' := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by
    rw [hK]
    positivity
  have T0 : 0 ≤ T := by
    rw [hT]
    positivity
  have eK : 2 * C₁ / N' = 2 * K := by
    rw [hK]
    ring
  rw [eK] at hD
  -- the loss
  have h1 : b * h ≤ 21 / 20 * t := by
    have h2 := mul_le_mul_of_nonneg_right hlg h0.le
    linarith only [h2, hgh]
  have h2 : b * D ≤ 21 / 20 * t * (2 * K) := by
    have h3 := mul_le_mul_of_nonneg_left hD b0
    have h4 := mul_le_mul_of_nonneg_right h1 (by linarith only [K0] : 0 ≤ 2 * K)
    linarith only [h3, h4]
  have h3 : B₀ * (b * D) ≤ b * D := mul_le_of_le_one_left (mul_nonneg b0 hD0) hB1
  have h4 : 0 ≤ t * K := mul_nonneg t0 K0
  have h5 : B₀ * (T * t) ≤ T * t := mul_le_of_le_one_left (mul_nonneg T0 t0) hB1
  have h6 : 0 ≤ T * t := mul_nonneg T0 t0
  -- the additive error
  have h7 : t ≤ 1 / M := by
    rw [ht]
    exact one_div_le_one_div_of_le hM hhM
  have h8 := mul_le_mul_of_nonneg_left h7 (by linarith only [K0, T0] : 0 ≤ 5 * K + T)
  have e1 : (5 * C₁ + L) / (N' * M) = (5 * K + T) * (1 / M) := by
    rw [hK, hT]
    ring
  have e2 : B₀ * b * (21 / 20 * D) = 21 / 20 * (B₀ * (b * D)) := by ring
  have e3 : (1 - B₀ * T / 4) * t = t - B₀ * (T * t) / 4 := by ring
  rw [← hT, e1, e2, e3]
  linarith only [h2, h3, h4, h5, h6, h8]

/-- The hub sites in the support, and their rates. -/
theorem sum_gi (w : Edge N → ℝ) (A B : Finset (Fin N)) :
    ∑ e : Edge N, w e * (gi A B e.1.1 e.1.2 + gi A B e.1.2 e.1.1) = ∑ x, ind (x ∈ B ∩ A) * rateTo w x (A \ B) := by
  rw [sum_ends w (gi A B)]
  refine sum_congr rfl fun x _ => ?_
  rw [rateTo_ind, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold gi
  ring

theorem sum_lo (w : Edge N → ℝ) (A B : Finset (Fin N)) : ∑ e : Edge N, w e * (lo A B e.1.1 e.1.2 + lo A B e.1.2 e.1.1) =
    ∑ x, ind (x ∈ B ∩ A) * (siteRate w x - rateTo w x (A \ B)) := by
  rw [sum_ends w (lo A B)]
  refine sum_congr rfl fun x _ => ?_
  rw [rateTo_ind, siteRate_eq, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold lo
  ring

theorem rateTo_split (w : Edge N → ℝ) (x : Fin N) (A B : Finset (Fin N)) :
    rateTo w x A = rateTo w x (A \ B) + rateTo w x (B ∩ A) := by
  rw [rateTo_ind, rateTo_ind, rateTo_ind, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [ind_sdiff, ind_inter]
  ring

theorem ind_sum_le {S : Finset (Fin N)} {f g : Fin N → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    ∑ x, ind (x ∈ S) * f x ≤ ∑ x, ind (x ∈ S) * g x := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ S
  · exact mul_le_mul_of_nonneg_left (h x hx) (ind_nonneg _)
  · rw [ind_of_not hx, zero_mul, zero_mul]

theorem ind_sum_const (S : Finset (Fin N)) (z : ℝ) : ∑ x, ind (x ∈ S) * z = S.card * z := by
  rw [← sum_mul, sum_ind]

/-- **One gate in the hub.** The mean of `1/h` decreases by the factor `1 - coefB L/(4N)`, up to an error that is small for
large `M`. -/
theorem hub_step {ε c C C₁ L M : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} {v : Policy N} (hq : 2 ≤ q)
    (hg : GoodWeight c C (1 / 4) L blk w) (hv : IsPolicy ε w v) {a : Fin m} (ha : IsHubCell L blk w a) (hN : 1 ≤ N)
    (hL : 0 < L) (hLN : L ≤ N) (hC : C ≤ C₁) (hε : ε ≤ 1 / 20) {t : ℕ} (ht : 120 * N ≤ t) (hM : 0 < M)
    (hMN : M * (2 * C₁ / (N : ℝ) ^ 2) ≤ L / N / 20) (U B : Finset (Fin N)) (hh : 41 ≤ (B ∩ cell blk a).card) :
    stp q (v t U) B (fun B' => iv (B' ∩ cell blk a).card) ≤
      (1 - coefB q * (L / N) / 4) * iv (B ∩ cell blk a).card + (5 * C₁ + L) / (N * M) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hC₁ : 0 ≤ C₁ := (upper_nonneg hg hN).trans hC
  have hB0 := coefB_nonneg q
  have hB1 := coefB_le_one q
  have hA3 := three_coefB_le hq
  have hA0 := coefA_nonneg hq1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = L / N := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  have hT1 : T ≤ 1 := by
    rw [hT, div_le_iff₀ hN0, one_mul]
    exact hLN
  have herr : 0 ≤ (5 * C₁ + L) / ((N : ℝ) * M) := by positivity
  by_cases hU : (U.card : ℝ) ≤ ε * ((t : ℝ) + 1)
  swap
  · have h0 : ∀ e, v t U e = 0 := fun e => hv.stop t U e (not_le.1 hU)
    rw [stp_of_zero h0, ← hT]
    have h1 := mul_le_one_aux hB1 hT0 hT1
    have h2 : 0 ≤ 1 - coefB q * T / 4 := by linarith only [h1]
    exact add_nonneg (mul_nonneg h2 (iv_nonneg _)) herr
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin N), A = cell blk a := ⟨_, rfl⟩
  rw [← hA] at hh ⊢
  obtain ⟨h, hhd⟩ : ∃ h : ℝ, h = ((B ∩ A).card : ℝ) := ⟨_, rfl⟩
  have h41 : 41 ≤ h := by
    rw [hhd]
    exact_mod_cast hh
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / h := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, 2 * g = 1 / h - 1 / (h + 1) := ⟨(1 / h - 1 / (h + 1)) / 2, by ring⟩
  obtain ⟨l, hld⟩ : ∃ l : ℝ, 2 * l = 1 / (h - 1) - 1 / h := ⟨(1 / (h - 1) - 1 / h) / 2, by ring⟩
  obtain ⟨g0, l0, -, -, -⟩ := gain_facts h41 hτ hgd hld
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact div_nonneg zero_le_one (by linarith only [h41])
  have hivh : iv (B ∩ A).card = τ := by
    rw [iv_eq (le_trans (by norm_num) hh), hτ, hhd]
  -- the weights of the policy
  have hup : ∀ e, v t U e ≤ 21 / 20 * w e := fun e => by
    have h1 : (120 : ℝ) * N ≤ t := by exact_mod_cast ht
    have h2 := hv.le_of_large hg.nonneg (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num) hN
      (by linarith only [h1] : 6 * (N : ℝ) ≤ 1 / 20 * t) U e
    linarith only [h2]
  have hlow : ∀ e, 19 / 20 * w e ≤ v t U e := fun e => by
    have h1 := hv.lower t U e hU
    have h2 := mul_le_mul_of_nonneg_right hε (hg.nonneg e)
    linarith only [h1, h2]
  -- one edge
  have hedge : ∀ e : Edge N, v t U e * ∑ mk, wt q mk * iv (gateS e mk B ∩ A).card ≤ v t U e * τ -
      coefA q * (2 * g) * (19 / 20 * (w e * (gi A B e.1.1 e.1.2 + gi A B e.1.2 e.1.1))) +
      coefB q * (2 * l) * (21 / 20 * (w e * (lo A B e.1.1 e.1.2 + lo A B e.1.2 e.1.1))) := by
    intro e
    have h1 := iv_edge hq1 e A B (le_trans (by norm_num) hh) g0 l0 (by rw [← hhd]; exact hgd)
      (by rw [← hhd]; exact hld)
    rw [← hhd, ← hτ] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hv.nonneg t U e)
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = gi A B e.1.1 e.1.2 + gi A B e.1.2 e.1.1 := ⟨_, rfl⟩
    obtain ⟨Lo, hLo⟩ : ∃ Lo : ℝ, Lo = lo A B e.1.1 e.1.2 + lo A B e.1.2 e.1.1 := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := by
      rw [hG]
      exact add_nonneg (gi_nonneg A B _ _) (gi_nonneg A B _ _)
    have hLo0 : 0 ≤ Lo := by
      rw [hLo]
      exact add_nonneg (lo_nonneg A B _ _) (lo_nonneg A B _ _)
    rw [← hG, ← hLo] at h2 ⊢
    have h3 : 0 ≤ coefA q * (2 * g) := mul_nonneg hA0 (by linarith only [g0])
    have h4 : 0 ≤ coefB q * (2 * l) := mul_nonneg hB0 (by linarith only [l0])
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlow e) hG0) h3
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hup e) hLo0) h4
    have e1 : v t U e * (τ - coefA q * (2 * g) * G + coefB q * (2 * l) * Lo) =
        v t U e * τ - coefA q * (2 * g) * (v t U e * G) + coefB q * (2 * l) * (v t U e * Lo) := by ring
    have e2 : 19 / 20 * w e * G = 19 / 20 * (w e * G) := by ring
    have e3 : 21 / 20 * w e * Lo = 21 / 20 * (w e * Lo) := by ring
    rw [e1] at h2
    rw [e2] at h5
    rw [e3] at h6
    linarith only [h2, h5, h6]
  -- all edges
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∑ x, ind (x ∈ B ∩ A) * rateTo w x (A \ B) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ x, ind (x ∈ B ∩ A) * (siteRate w x - rateTo w x (A \ B)) := ⟨_, rfl⟩
  have hsum : stp q (v t U) B (fun B' => iv (B' ∩ A).card) ≤
      τ - coefA q * (2 * g) * (19 / 20 * I) + coefB q * (2 * l) * (21 / 20 * D) := by
    have h1 : stp q (v t U) B (fun B' => iv (B' ∩ A).card) ≤ ∑ e : Edge N, (v t U e * τ -
        coefA q * (2 * g) * (19 / 20 * (w e * (gi A B e.1.1 e.1.2 + gi A B e.1.2 e.1.1))) +
        coefB q * (2 * l) * (21 / 20 * (w e * (lo A B e.1.1 e.1.2 + lo A B e.1.2 e.1.1)))) :=
      sum_le_sum fun e _ => hedge e
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_gi, sum_lo,
      ← hI, ← hD] at h1
    have h2 := mul_le_mul_of_nonneg_right (hv.sum_le t U) hτ0
    linarith only [h1, h2]
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (sub_nonneg.2 (rateTo_le_siteRate hg.nonneg x _))
  refine hsum.trans ?_
  rw [hivh, ← hT]
  by_cases hhM : h ≤ M
  · -- the hub is not full
    have hself : ∀ x, rateTo w x (B ∩ A) ≤ T / 20 := by
      intro x
      have h1 := rateTo_le hg hN x (B ∩ A)
      have h2 : 2 * C / (N : ℝ) ^ 2 ≤ 2 * C₁ / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)
      have h3 : (0 : ℝ) ≤ 2 * C₁ / (N : ℝ) ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 (by linarith only [h41] : 0 ≤ h)
      have h5 := mul_le_mul_of_nonneg_right hhM h3
      rw [← hhd] at h1
      rw [← hT] at hMN
      linarith only [h1, h4, h5, hMN]
    have hx : ∀ x ∈ B ∩ A, blk x = a := by
      intro x hx
      have h1 := (mem_inter.1 hx).2
      rw [hA] at h1
      exact mem_cell.1 h1
    have hIge : 19 / 20 * (h * T) ≤ I := by
      have h1 : ∑ x, ind (x ∈ B ∩ A) * (19 / 20 * T) ≤ ∑ x, ind (x ∈ B ∩ A) * rateTo w x (A \ B) :=
        ind_sum_le fun x hx1 => by
          have h2 := (ha x (hx x hx1)).1
          rw [← hA, ← hT, rateTo_split w x A B] at h2
          linarith only [h2, hself x]
      rw [ind_sum_const, ← hhd, ← hI] at h1
      linarith only [h1]
    have hDle : D ≤ 2 * I + 3 / 20 * (h * T) := by
      have h1 : ∑ x, ind (x ∈ B ∩ A) * (siteRate w x - rateTo w x (A \ B)) ≤
          ∑ x, ind (x ∈ B ∩ A) * (2 * rateTo w x (A \ B) + 3 / 20 * T) :=
        ind_sum_le fun x hx1 => by
          have h2 := (ha x (hx x hx1)).2
          rw [← hA, rateTo_split w x A B] at h2
          linarith only [h2, hself x]
      have h2 : ∑ x, ind (x ∈ B ∩ A) * (2 * rateTo w x (A \ B) + 3 / 20 * T) =
          2 * ∑ x, ind (x ∈ B ∩ A) * rateTo w x (A \ B) + ∑ x, ind (x ∈ B ∩ A) * (3 / 20 * T) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [h2, ind_sum_const, ← hhd, ← hI, ← hD] at h1
      linarith only [h1]
    have h1 := gain_real h41 hτ hT0 hB0 hA3 hgd hld hIge hDle
    linarith only [h1, herr]
  · -- the hub is almost full: the loss is small
    have hDle : D ≤ h * (2 * C₁ / N) := by
      have h1 : ∑ x, ind (x ∈ B ∩ A) * (siteRate w x - rateTo w x (A \ B)) ≤
          ∑ x, ind (x ∈ B ∩ A) * (2 * C₁ / N) :=
        ind_sum_le fun x _ => by
          have h2 := siteRate_le hg hN x
          have h3 := rateTo_nonneg hg.nonneg x (A \ B)
          have h4 : 2 * C / (N : ℝ) ≤ 2 * C₁ / N := div_le_div_of_nonneg_right (by linarith only [hC]) hN0.le
          linarith only [h2, h3, h4]
      rwa [ind_sum_const, ← hhd, ← hD] at h1
    have h1 := loss_real h41 hτ hB0 hB1 hgd hld hD0 hN0 hC₁ hL.le hDle hM (not_le.1 hhM).le
    rw [← hT] at h1
    have h2 : 0 ≤ I := by
      rw [hI]
      exact sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (rateTo_nonneg hg.nonneg x _)
    have h3 : 0 ≤ coefA q * (2 * g) * (19 / 20 * I) :=
      mul_nonneg (mul_nonneg hA0 (by linarith only [g0])) (by linarith only [h2])
    linarith only [h1, h3]

/-- The bound for the probability of failure when `i` gates are to come. -/
def hubPot (A : Finset (Fin N)) (Θ ρ κ e : ℝ) (i : ℕ) (B : Finset (Fin N)) : ℝ :=
  min 1 ((41 + Θ * ρ ^ i) * iv (B ∩ A).card + (41 * i * e + Θ * κ * (1 - ρ ^ i)))

theorem hubPot_step {μ : Edge N → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e ≤ 1) (hq : 1 ≤ q) {A B : Finset (Fin N)}
    {Θ lam ρ κ e : ℝ} (hΘ : 0 ≤ Θ) (hρ : ρ = 1 - lam) (hlam : 0 ≤ lam) (hρ0 : 0 ≤ ρ) (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hκe : κ * lam = e) (h : 41 ≤ (B ∩ A).card →
      stp q μ B (fun B' => iv (B' ∩ A).card) ≤ ρ * iv (B ∩ A).card + e) (i : ℕ) :
    stp q μ B (hubPot A Θ ρ κ e i) ≤ hubPot A Θ ρ κ e (i + 1) B := by
  have hρ1 : ρ ≤ 1 := by linarith only [hρ, hlam]
  have hone : stp q μ B (hubPot A Θ ρ κ e i) ≤ 1 := stp_le_const hμ hμ1 hq B zero_le_one fun _ _ => min_le_left _ _
  have hE : ∀ j : ℕ, 0 ≤ 41 * (j : ℝ) * e + Θ * κ * (1 - ρ ^ j) := by
    intro j
    have h1 : ρ ^ j ≤ 1 := pow_le_one₀ hρ0 hρ1
    have h2 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have h3 : 0 ≤ (j : ℝ) * e := mul_nonneg h2 he
    have h4 : 0 ≤ Θ * κ * (1 - ρ ^ j) := mul_nonneg (mul_nonneg hΘ hκ) (by linarith only [h1])
    linarith only [h3, h4]
  have hD : ∀ j : ℕ, 0 ≤ Θ * ρ ^ j := fun j => mul_nonneg hΘ (pow_nonneg hρ0 j)
  have hiv := iv_nonneg (B ∩ A).card
  refine le_min hone ?_
  rcases Nat.lt_or_ge (B ∩ A).card 41 with hc | hc
  · have h1 : ((B ∩ A).card : ℝ) ≤ 41 := by exact_mod_cast hc.le
    have h2 := one_le_mul_iv (by norm_num : (1 : ℝ) ≤ 41) h1
    have h3 := mul_nonneg (hD (i + 1)) hiv
    have h4 := hE (i + 1)
    linarith only [hone, h2, h3, h4]
  · have h1 : stp q μ B (hubPot A Θ ρ κ e i) ≤
        stp q μ B (fun B' => (41 + Θ * ρ ^ i) * iv (B' ∩ A).card + (41 * i * e + Θ * κ * (1 - ρ ^ i))) :=
      stp_mono hμ hq B fun _ => min_le_right _ _
    rw [stp_add q μ B (fun B' => (41 + Θ * ρ ^ i) * iv (B' ∩ A).card)
      (fun _ => 41 * i * e + Θ * κ * (1 - ρ ^ i)), stp_const_mul q μ B (41 + Θ * ρ ^ i)
      (fun B' => iv (B' ∩ A).card)] at h1
    have h2 : stp q μ B (fun _ => 41 * i * e + Θ * κ * (1 - ρ ^ i)) ≤ 41 * i * e + Θ * κ * (1 - ρ ^ i) :=
      stp_le_const hμ hμ1 hq B (hE i) fun _ _ => le_rfl
    have h3 := mul_le_mul_of_nonneg_left (h hc) (by linarith only [hD i] : 0 ≤ 41 + Θ * ρ ^ i)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = iv (B ∩ A).card := ⟨_, rfl⟩
    rw [← hy] at h3 hiv ⊢
    have h4 : ρ * y ≤ y := mul_le_of_le_one_left hiv hρ1
    have e1 : (41 + Θ * ρ ^ i) * (ρ * y + e) = 41 * (ρ * y) + Θ * ρ ^ (i + 1) * y + (41 * e + Θ * ρ ^ i * e) := by
      rw [pow_succ]
      ring
    have e2 : 41 * ((i + 1 : ℕ) : ℝ) * e + Θ * κ * (1 - ρ ^ (i + 1)) =
        41 * i * e + Θ * κ * (1 - ρ ^ i) + (41 * e + Θ * ρ ^ i * e) := by
      rw [pow_succ, ← hκe, hρ]
      push_cast
      ring
    have e3 : (41 + Θ * ρ ^ (i + 1)) * y = 41 * y + Θ * ρ ^ (i + 1) * y := by ring
    rw [e1] at h3
    rw [e2, e3]
    linarith only [h1, h2, h3, h4]

/-- `log N` is at most a small power of `N`. -/
theorem log_sq_le {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : (4 * η + 1) ^ 4 ≤ (N : ℝ)) : (η * Real.log N + 1) ^ 2 ≤ N := by
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = √(N : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact Real.sqrt_nonneg _
  have hz2 : z ^ 2 = N := by
    rw [hz]
    exact Real.sq_sqrt hN0.le
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = √z := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact Real.sqrt_nonneg _
  have hy2 : y ^ 2 = z := by
    rw [hy]
    exact Real.sq_sqrt hz0
  have hy4 : y ^ 4 = N := by
    rw [← hz2, ← hy2]
    ring
  have hy1 : 4 * η + 1 ≤ y := by
    by_contra h
    have h1 := pow_lt_pow_left₀ (not_le.1 h) hy0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hy4] at h1
    exact absurd hN (not_le.2 h1)
  have hy0' : 0 < y := by linarith only [hy1, hη]
  have hlog : Real.log N ≤ 4 * y := by
    rw [← hy4, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hy0'
    push_cast
    linarith only [h1]
  have hlog0 : 0 ≤ Real.log N := by
    refine Real.log_nonneg (le_trans ?_ hN)
    exact one_le_pow₀ (by linarith only [hη])
  have h1 := mul_le_mul_of_nonneg_left hlog hη.le
  have h2 := mul_le_mul_of_nonneg_right hy1 hy0
  have h3 : η * Real.log N + 1 ≤ y ^ 2 := by
    have h4 : y ^ 2 = y * y := by ring
    rw [h4]
    linarith only [h1, h2, hy1, hη]
  have h5 := pow_le_pow_left₀ (add_nonneg (mul_nonneg hη.le hlog0) zero_le_one) h3 2
  have h6 : (y ^ 2) ^ 2 = N := by
    rw [hy2]
    exact hz2
  rwa [h6] at h5

open Classical in
theorem prb_of_card (v : Policy N) (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q) (s k : ℕ) (U B A : Finset (Fin N)) (a₀ : ℕ) :
    prb q v s k U B (fun B' => a₀ ≤ (B' ∩ A).card) ≤
      polMean v s k U fun S => suppEx q S.reverse fun φ => if (φ B ∩ A).card < a₀ then 1 else 0 := by
  unfold prb
  refine polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ _ _ => ?_
  by_cases h : (φ B ∩ A).card < a₀
  · rw [ite_eq_left h]
    exact ind_le_one _
  · rw [ite_eq_right h]
    exact (ind_of_not (not_not.2 (not_lt.1 h))).le

open Classical in
theorem prb_of_frac (v : Policy N) (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q) (s k : ℕ) (U B A : Finset (Fin N)) (z : ℝ) :
    prb q v s k U B (fun B' => z ≤ ((B' ∩ A).card : ℝ)) =
      polMean v s k U fun S => suppEx q S.reverse fun φ => if ((φ B ∩ A).card : ℝ) < z then 1 else 0 := by
  have h1 : ∀ φ : Finset (Fin N) → Finset (Fin N), ind (¬ z ≤ ((φ B ∩ A).card : ℝ)) =
      if ((φ B ∩ A).card : ℝ) < z then 1 else 0 := by
    intro φ
    by_cases h : ((φ B ∩ A).card : ℝ) < z
    · rw [ite_eq_left h]
      exact ind_of (not_le.2 h)
    · rw [ite_eq_right h]
      exact ind_of_not (not_not.2 (not_lt.1 h))
  unfold prb
  exact le_antisymm
    (polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ _ _ => (h1 φ).le)
    (polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ _ _ => (h1 φ).ge)

end Reach

open Win Reach

open Classical in
/-- **The seed.** For every number `a₀` there are `τ` and `p₀ > 0` such that `⌈τ N⌉` gates bring at least `a₀` hub sites into the
support with probability at least `p₀`, from every nonempty start. Lists that are stopped count as a success. -/
theorem reach_seed {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {c C L : ℝ} (hc : 0 < c) (hL : 0 < L) (a₀ : ℕ) :
    ∃ τ p₀ ε' s₀ : ℝ, 0 < τ ∧ 0 < p₀ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m)
      (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) L blk w → IsPolicy ε w v → ∀ a, IsHubCell L blk w a →
      ∀ s : ℕ, s₀ * N ≤ s → ∀ U B : Finset (Fin N), B.Nonempty →
        polMean v s ⌈τ * N⌉₊ U (fun S => suppEx q S.reverse fun φ => if (φ B ∩ cell blk a).card < a₀ then 1 else 0) ≤ 1 - p₀ := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = |C| + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by
    rw [hC₁]
    positivity
  have hCC : C ≤ C₁ := by
    rw [hC₁]
    linarith only [le_abs_self C]
  -- a lower bound of the rates
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min 1 (min (c ^ 2) L) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min one_pos (lt_min (pow_pos hc 2) hL)
  have hc₂1 : c₂ ≤ 1 := hc₂.le.trans (min_le_left _ _)
  have hc₂c : c₂ ≤ c ^ 2 := hc₂.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₂L : c₂ ≤ L := hc₂.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = a₀ + 1 := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : ℝ, p₁ = coefA q * (c₂ / 2) / 2 * Real.exp (-(2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)))) := ⟨_, rfl⟩
  have hA0 : 0 < coefA q := by
    have h1 := three_coefB_le hq
    have h2 := coefB_pos' q
    linarith only [h1, h2]
  have hp₁0 : 0 < p₁ := by
    rw [hp₁]
    positivity
  have hp₁1 : p₁ ≤ 1 := by
    have h1 : Real.exp (-(2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 : coefA q * (c₂ / 2) ≤ 1 := mul_le_one_aux (coefA_le_one q) (by linarith only [hc₂0]) (by linarith only [hc₂1])
    rw [hp₁]
    exact mul_le_one_aux (by linarith only [h2]) (Real.exp_pos _).le h1
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = m + a₀ + 1 := ⟨_, rfl⟩
  refine ⟨(R : ℝ), p₁ ^ R, 1 / 2, 6, ?_, pow_pos hp₁0 R, by norm_num, fun ε _ hε => ?_⟩
  · have h1 : 0 < R := by omega
    exact_mod_cast h1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)) + J * (2 * C₁) / (c₂ / 2))
  refine ⟨max N₀ 1, fun N blk w v hN hg hv a ha s hs U B hB => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNr : 2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)) + J * (2 * C₁) / (c₂ / 2) ≤ N := by
    refine hN₀.trans ?_
    exact_mod_cast (le_max_left _ _).trans hN
  have hNa : 0 ≤ 2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)) := by positivity
  have hNb : 0 ≤ (J : ℝ) * (2 * C₁) / (c₂ / 2) := by positivity
  have hN2 : 2 * (((J + 1 : ℕ) : ℝ) * (4 * C₁)) ≤ N := by linarith only [hNr, hNb]
  have hN3 : (J : ℝ) * (2 * C₁) ≤ N * (c₂ / 2) := by
    have h1 : (J : ℝ) * (2 * C₁) / (c₂ / 2) ≤ N := by linarith only [hNr, hNa]
    rwa [div_le_iff₀ (by linarith only [hc₂0])] at h1
  have hs' : 6 * N ≤ s := by exact_mod_cast hs
  -- one round
  have hround : ∀ (X T : Finset (Fin N)) (x₀ : Fin N), X.card ≤ J → x₀ ∈ X → c₂ / N ≤ rateTo w x₀ T →
      ∀ s' : ℕ, 6 * N ≤ s' → ∀ U' B' : Finset (Fin N), X ⊆ B' → prb q v s' N U' B' (Got X T) ≤ 1 - p₁ := by
    intro X T x₀ hXJ hx₀ hr s' hs1 U' B' hXB
    have h1 := rateTo_sdiff hg hN1 hCC x₀ X T
    have h2 : (X.card : ℝ) ≤ J := by exact_mod_cast hXJ
    have h3 : (0 : ℝ) ≤ 2 * C₁ / (N : ℝ) ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : (J : ℝ) * (2 * C₁ / (N : ℝ) ^ 2) ≤ c₂ / 2 / N := by
      have e1 : (J : ℝ) * (2 * C₁ / (N : ℝ) ^ 2) = J * (2 * C₁) / (N : ℝ) ^ 2 := by ring
      rw [e1, div_le_div_iff₀ (by positivity) hN0]
      have h6 := mul_le_mul_of_nonneg_right hN3 hN0.le
      linarith only [h6]
    have h7 : c₂ / 2 / (N : ℝ) = c₂ / N / 2 := by ring
    have h8 : c₂ / 2 / N ≤ rateTo w x₀ (T \ X) := by
      rw [h7] at h5 ⊢
      linarith only [h1, h4, h5, hr]
    rw [hp₁]
    exact seed_round hq hg hv hε hN1 hCC hN2 (by linarith only [hc₂0]) (by linarith only [hc₂1, hc₂0]) hXJ hx₀ h8 hs1 U' B'
      hXB
  obtain ⟨d, hd0, hdm, hd⟩ := exists_depth_blocks hg a
  -- the stages
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Finset (Fin N) → Prop, G = fun i A =>
    (∃ x ∈ A, d (blk x) ≤ m - i) ∧ i - m ≤ (A ∩ cell blk a).card := ⟨_, rfl⟩
  have hGi : ∀ i A, G i A ↔ (∃ x ∈ A, d (blk x) ≤ m - i) ∧ i - m ≤ (A ∩ cell blk a).card := by
    intro i A
    rw [hG]
  have hstage : ∀ i, i < R → ∀ s' : ℕ, 6 * N ≤ s' → ∀ U' B' : Finset (Fin N), G i B' →
      prb q v s' N U' B' (G (i + 1)) ≤ 1 - p₁ := by
    intro i hi s' hs1 U' B' hB'
    obtain ⟨⟨x, hxB, hdx⟩, hcard⟩ := (hGi i B').1 hB'
    have hxs : ({x} : Finset (Fin N)) ⊆ B' := singleton_subset_iff.2 hxB
    have hx1 : ({x} : Finset (Fin N)).card ≤ J := by
      rw [card_singleton]
      omega
    rcases Nat.lt_or_ge i m with him | him
    · by_cases hd1 : d (blk x) ≤ m - (i + 1)
      · have hr : c₂ / N ≤ rateTo w x univ := by
          have h1 := hg.rate_ge x
          have h2 : siteRate w x = rateTo w x univ := by rw [siteRate_eq, rateTo_eq]
          have h3 : c₂ / (N : ℝ) ≤ 1 / N := div_le_div_of_nonneg_right hc₂1 hN0.le
          have h4 : (1 - 1 / 4 : ℝ) * (2 / N) = 3 / 2 * (1 / N) := by ring
          have h5 : (0 : ℝ) ≤ 1 / N := by positivity
          rw [h2, h4] at h1
          linarith only [h1, h3, h5]
        refine (prb_mono hv.nonneg hq1 s' N U' B' fun A hA => ?_).trans
          (hround {x} univ x hx1 (mem_singleton_self x) hr s' hs1 U' B' hxs)
        obtain ⟨y, _, hyA⟩ := hA
        exact (hGi (i + 1) A).2 ⟨⟨x, hyA (mem_insert_of_mem (mem_singleton_self x)), hd1⟩, by omega⟩
      · rcases hd (blk x) with h | ⟨b', hadj, hlt⟩
        · rw [h, hd0] at hd1
          exact absurd (Nat.zero_le _) hd1
        · have hne : b' ≠ blk x := by
            intro h
            rw [h] at hlt
            exact lt_irrefl _ hlt
          have hr : c₂ / N ≤ rateTo w x (cell blk b') :=
            (div_le_div_of_nonneg_right hc₂c hN0.le).trans (rateTo_adj hg hc hN1 hne hadj rfl)
          refine (prb_mono hv.nonneg hq1 s' N U' B' fun A hA => ?_).trans
            (hround {x} (cell blk b') x hx1 (mem_singleton_self x) hr s' hs1 U' B' hxs)
          obtain ⟨y, hy, hyA⟩ := hA
          have hyb : blk y = b' := mem_cell.1 (mem_sdiff.1 hy).1
          refine (hGi (i + 1) A).2 ⟨⟨y, hyA (mem_insert_self y _), ?_⟩, by omega⟩
          rw [hyb]
          omega
    · have hdx0 : d (blk x) = 0 := by omega
      have hxa : blk x = a := by
        rcases hd (blk x) with h | ⟨b', _, hlt⟩
        · exact h
        · omega
      have hxA : x ∈ B' ∩ cell blk a := mem_inter.2 ⟨hxB, mem_cell.2 hxa⟩
      have hpos : 0 < (B' ∩ cell blk a).card := Finset.card_pos.2 ⟨x, hxA⟩
      have hle : max 1 (i - m) ≤ (B' ∩ cell blk a).card := max_le hpos hcard
      obtain ⟨X, hXs, hXc⟩ := exists_subset_card_eq hle
      have hXpos : 0 < X.card := by
        rw [hXc]
        exact lt_of_lt_of_le one_pos (le_max_left _ _)
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hXpos
      have hx₀a : blk x₀ = a := mem_cell.1 (mem_inter.1 (hXs hx₀)).2
      have hXJ : X.card ≤ J := by
        rw [hXc]
        exact max_le (by omega) (by omega)
      have hr : c₂ / N ≤ rateTo w x₀ (cell blk a) :=
        (div_le_div_of_nonneg_right hc₂L hN0.le).trans (ha x₀ hx₀a).1
      refine (prb_mono hv.nonneg hq1 s' N U' B' fun A hA => ?_).trans
        (hround X (cell blk a) x₀ hXJ hx₀ hr s' hs1 U' B' fun z hz => (mem_inter.1 (hXs hz)).1)
      obtain ⟨y, hy, hyA⟩ := hA
      have hyT := mem_sdiff.1 hy
      have hsub : insert y X ⊆ A ∩ cell blk a := by
        intro z hz
        refine mem_inter.2 ⟨hyA hz, ?_⟩
        rcases mem_insert.1 hz with h | h
        · rw [h]
          exact hyT.1
        · exact (mem_inter.1 (hXs h)).2
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hyT.2, hXc] at h1
      have h2 : i - m ≤ max 1 (i - m) := le_max_right _ _
      refine (hGi (i + 1) A).2 ⟨⟨x₀, hyA (mem_insert_of_mem hx₀), ?_⟩, by omega⟩
      rw [hx₀a, hd0]
      exact Nat.zero_le _
  have hG0 : G 0 B := by
    obtain ⟨x, hx⟩ := hB
    exact (hGi 0 B).2 ⟨⟨x, hx, by
      rw [Nat.sub_zero]
      exact hdm (blk x)⟩, by omega⟩
  have h1 := prb_iter_mul hv.nonneg hv.sum_le hq1 N (6 * N) (sub_nonneg.2 hp₁1) (by linarith only [hp₁0]) G R hstage s hs'
    U B hG0
  have e1 : (1 : ℝ) - (1 - p₁) = p₁ := by ring
  rw [e1] at h1
  have e2 : ⌈(R : ℝ) * N⌉₊ = R * N := ceil_eq (Nat.cast_mul R N).symm
  rw [e2]
  refine (le_prb hv.nonneg hq1 s (R * N) U B (G R) fun S φ _ => ?_).trans h1
  split_ifs with hw
  · refine (ind_of ?_).ge
    intro h
    have h2 := ((hGi R (φ B)).1 h).2
    omega
  · exact ind_nonneg _

open Classical in
/-- **Growth in the hub.** From `a₀` hub sites on, the number `h` of hub sites in the support grows: as long as
`h ≥ 41`, the mean of `1/h` decays with the rate `L/(4 (q² + 1) N)`, up to an error of order `1/(N R θ |hub|)` per gate. Here `R`
is large, depending on `C, L, δ`. So `h` is at least the fraction `θ` of the hub after `k` gates, up to the probability that
`h` falls below `41`. The bound `k² ≤ N³` keeps the sum of the errors small. -/
theorem hub_growth {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {c C L δ : ℝ} (hc : 0 < c) (hL : 0 < L) (hδ : 0 < δ) :
    ∃ (a₀ : ℕ) (θ ε' s₀ : ℝ), 0 < θ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m)
      (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) L blk w → IsPolicy ε w v → ∀ a, IsHubCell L blk w a →
      ∀ s k : ℕ, s₀ * N ≤ s → k ^ 2 ≤ N ^ 3 → ∀ U B : Finset (Fin N), a₀ ≤ (B ∩ cell blk a).card →
        polMean v s k U (fun S => suppEx q S.reverse fun φ =>
          if ((φ B ∩ cell blk a).card : ℝ) < θ * (cell blk a).card then 1 else 0) ≤
            δ + N * Real.exp (-(L / (4 * ((q : ℝ) ^ 2 + 1)) * k / N)) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = |C| + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by
    rw [hC₁]
    positivity
  have hCC : C ≤ C₁ := by
    rw [hC₁]
    linarith only [le_abs_self C]
  have hb := coefB_pos' q
  have hb1 := coefB_le_one q
  -- the constants
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = coefB q * L / 4 := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 * C₁ + L := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 4 * K / (l * δ) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min 1 (L / (40 * R * C₁)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := hθ.le.trans (min_le_left _ _)
  have hθ2 : θ * (40 * R * C₁) ≤ L := by
    have h1 : θ ≤ L / (40 * R * C₁) := hθ.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 164 * K / (δ * R * θ * c) := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    positivity
  have hXe : X * (δ * R * θ * c) = 164 * K := by
    rw [hX]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨a₀, ha₀⟩ := exists_nat_ge (164 / δ)
  refine ⟨a₀, θ, 1 / 20, 120, hθ0, by norm_num, fun ε _ hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (L + X ^ 2)
  refine ⟨max N₀ 1, fun N blk w v hN hg hv a ha s k hs hk U B hB => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNr : L + X ^ 2 ≤ N := by
    refine hN₀.trans ?_
    exact_mod_cast (le_max_left _ _).trans hN
  have hNL : L ≤ N := by linarith only [hNr, sq_nonneg X]
  have hNX : X ^ 2 ≤ N := by linarith only [hNr, hL]
  have hs' : 120 * N ≤ s := by exact_mod_cast hs
  -- the size of the hub
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = θ * (cell blk a).card := ⟨_, rfl⟩
  have hH := hg.card_ge a
  have hΘ1 : θ * (c * N) ≤ Θ := by
    rw [hΘ]
    exact mul_le_mul_of_nonneg_left hH hθ0.le
  have hΘ0 : 0 < Θ := lt_of_lt_of_le (by positivity) hΘ1
  have hΘθ : Θ ≤ θ * N := by
    rw [hΘ]
    exact mul_le_mul_of_nonneg_left (card_cell_le blk a) hθ0.le
  have hΘN : Θ ≤ N := hΘθ.trans (mul_le_of_le_one_left hN0.le hθ1)
  have hM0 : 0 < R * Θ := mul_pos hR0 hΘ0
  have hMN : R * Θ * (2 * C₁ / (N : ℝ) ^ 2) ≤ L / N / 20 := by
    have h1 : R * Θ * (2 * C₁) ≤ L / 20 * N := by
      have h2 := mul_le_mul_of_nonneg_left hΘθ (by positivity : 0 ≤ R * (2 * C₁))
      have h3 := mul_le_mul_of_nonneg_right hθ2 hN0.le
      linarith only [h2, h3]
    have e1 : R * Θ * (2 * C₁ / (N : ℝ) ^ 2) = R * Θ * (2 * C₁) / (N : ℝ) ^ 2 := by ring
    have e2 : L / N / 20 = L / 20 / (N : ℝ) := by ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) hN0]
    have h4 := mul_le_mul_of_nonneg_right h1 hN0.le
    linarith only [h4]
  -- the rate and the errors
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = coefB q * (L / N) / 4 := ⟨_, rfl⟩
  have hlaml : lam = l / N := by
    rw [hlam, hl]
    ring
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    positivity
  have hlam1 : lam ≤ 1 := by
    have h1 : L / N ≤ 1 := by
      rw [div_le_iff₀ hN0, one_mul]
      exact hNL
    have h2 := mul_le_one_aux hb1 (by positivity : 0 ≤ L / (N : ℝ)) h1
    linarith only [h2, hlam]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - lam := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by linarith only [hρ, hlam1]
  have hρ1 : ρ ≤ 1 := by linarith only [hρ, hlam0]
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = K / (N * (R * Θ)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K / (R * Θ * l) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    positivity
  have hκe : κ * lam = e := by
    rw [hκ, hlaml, he, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hΘκ : Θ * κ = δ / 4 := by
    have h1 : R * (l * δ) = 4 * K := by
      rw [hR]
      exact div_mul_cancel₀ _ (by positivity)
    rw [hκ, ← mul_div_assoc, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-Θ) * h1
  -- the potential
  have hstep : ∀ i, i < k → ∀ U B : Finset (Fin N),
      stp q (v (s + i) U) B (hubPot (cell blk a) Θ ρ κ e i) ≤ hubPot (cell blk a) Θ ρ κ e (i + 1) B := by
    intro i _ U B
    refine hubPot_step (hv.nonneg _ _) (hv.sum_le _ _) hq1 hΘ0.le hρ hlam0 hρ0 hκ0 he0 hκe (fun hh => ?_) i
    have h1 := hub_step hq hg hv ha hN1 hL hNL hCC hε (hs'.trans (Nat.le_add_right s i)) hM0 hMN U B hh
    rw [← hlam, ← hρ, ← hK, ← he] at h1
    exact h1
  have h1 := polMean_le_of_step hv.nonneg hq1 (hubPot (cell blk a) Θ ρ κ e) s k hstep U B
  rw [← hΘ]
  have e0 : ∀ y : ℝ, (41 + Θ * ρ ^ 0) * y + (41 * ((0 : ℕ) : ℝ) * e + Θ * κ * (1 - ρ ^ 0)) = (41 + Θ) * y := by
    intro y
    rw [pow_zero, Nat.cast_zero]
    ring
  have h0 : hubPot (cell blk a) Θ ρ κ e k B ≤
      (41 + Θ * ρ ^ k) * iv (B ∩ cell blk a).card + (41 * k * e + Θ * κ * (1 - ρ ^ k)) := min_le_right _ _
  refine le_trans (b := polMean v s k U fun S => suppEx q S.reverse fun φ => hubPot (cell blk a) Θ ρ κ e 0 (φ B)) ?_
    (h1.trans (h0.trans ?_))
  · -- the end
    refine polMean_mono hv.nonneg s k U fun S _ => suppEx_mono_nested hq1 S.reverse fun φ _ _ => ?_
    unfold hubPot
    rw [e0]
    split_ifs with h
    · exact le_min le_rfl (one_le_mul_iv (by linarith only [hΘ0]) (by linarith only [h]))
    · exact le_min zero_le_one (mul_nonneg (by linarith only [hΘ0]) (iv_nonneg _))
  · -- the start
    have hiv1 := iv_le_one (B ∩ cell blk a).card
    have h2 : 41 * iv (B ∩ cell blk a).card ≤ δ / 4 := by
      have h3 : 164 / δ ≤ ((B ∩ cell blk a).card : ℝ) := by
        refine ha₀.trans ?_
        exact_mod_cast hB
      have h4 := iv_le (by positivity : 0 < 164 / δ) h3
      rw [one_div_div] at h4
      linarith only [h4]
    have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
    have h3 : Θ * ρ ^ k * iv (B ∩ cell blk a).card ≤ N * ρ ^ k :=
      (mul_le_of_le_one_right (mul_nonneg hΘ0.le hρk) hiv1).trans (mul_le_mul_of_nonneg_right hΘN hρk)
    have h4 : ρ ^ k ≤ Real.exp (-(L / (4 * ((q : ℝ) ^ 2 + 1)) * k / N)) := by
      have h5 : ρ ≤ Real.exp (-lam) := by
        rw [hρ]
        exact Real.one_sub_le_exp_neg lam
      have h6 := pow_le_pow_left₀ hρ0 h5 k
      rw [← Real.exp_nat_mul] at h6
      have h7 : (k : ℝ) * -lam = -(L / (4 * ((q : ℝ) ^ 2 + 1)) * k / N) := by
        have h8 : L / (4 * ((q : ℝ) ^ 2 + 1)) = l := by
          rw [hl, ← div_div]
          unfold coefB
          ring
        rw [h8, hlaml]
        ring
      rwa [h7] at h6
    have h5 := mul_le_mul_of_nonneg_left h4 hN0.le
    have h6 : 41 * (k : ℝ) * e ≤ δ / 4 := by
      have hk' : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by exact_mod_cast hk
      have q1 : (k : ℝ) * X ≤ (N : ℝ) ^ 2 := by
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        have h7 := mul_le_mul hk' hNX (sq_nonneg X) (by positivity)
        have e1 : ((k : ℝ) * X) ^ 2 = (k : ℝ) ^ 2 * X ^ 2 := by ring
        have e2 : ((N : ℝ) ^ 2) ^ 2 = (N : ℝ) ^ 3 * N := by ring
        rw [e1, e2]
        exact h7
      have q2 := mul_le_mul_of_nonneg_right q1 (by positivity : 0 ≤ δ * R * θ * c)
      have q3 := mul_le_mul_of_nonneg_left hΘ1 (by positivity : 0 ≤ δ * R * (N : ℝ))
      have e1 : (k : ℝ) * X * (δ * R * θ * c) = 164 * (k * K) := by
        rw [mul_assoc, hXe]
        ring
      have e2 : (N : ℝ) ^ 2 * (δ * R * θ * c) = δ * R * N * (θ * (c * N)) := by ring
      rw [e1, e2] at q2
      rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [q2, q3]
    have h7 : Θ * κ * (1 - ρ ^ k) ≤ δ / 4 := by
      rw [hΘκ]
      exact mul_le_of_le_one_right (by linarith only [hδ]) (by linarith only [hρk])
    have e1 : (41 + Θ * ρ ^ k) * iv (B ∩ cell blk a).card =
        41 * iv (B ∩ cell blk a).card + Θ * ρ ^ k * iv (B ∩ cell blk a).card := by ring
    rw [e1]
    linarith only [h2, h3, h5, h6, h7, hδ]

/-- **From one site to the hub.** -/
theorem hubReach : HubReach := by
  intro q η hq hη
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hQ : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  refine ⟨16 * ((q : ℝ) ^ 2 + 1) / η, by positivity, fun m c C δ hc hδ => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 16 * ((q : ℝ) ^ 2 + 1) / η := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 < L := by
    rw [hL]
    positivity
  have hLη : L / (4 * ((q : ℝ) ^ 2 + 1)) = 4 / η := by
    rw [hL, div_div, div_eq_div_iff (by positivity) hη.ne']
    ring
  have hδ4 : 0 < δ / 4 := by linarith only [hδ]
  obtain ⟨a₀, θ, ε₁, s₁, hθ, hε₁, hgrow⟩ := hub_growth hq m (C := C) hc hL0 hδ4
  obtain ⟨τ, p₀, ε₂, s₂, hτ, hp₀, hε₂, hseed⟩ := reach_seed hq m (C := C) hc hL0 a₀
  -- the number of attempts
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = max (1 - p₀) 0 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := (le_max_right _ _).trans hβ.ge
  have hβp : 1 - p₀ ≤ β := (le_max_left _ _).trans hβ.ge
  have hβ1 : β < 1 := by
    rw [hβ]
    exact max_lt (by linarith only [hp₀]) one_pos
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ4 hβ1
  refine ⟨θ, min ε₁ ε₂, max s₁ s₂, hθ, lt_min hε₁ hε₂, fun ε hε hεle => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hgrow ε hε (hεle.trans (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hseed ε hε (hεle.trans (min_le_right _ _))
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((4 * η + 1) ^ 4 + Real.exp (2 * j * (τ + 1) / η) + 4 / δ)
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N blk w v hN hg hv a ha s k hs hk U B hB => ?_⟩
  have hNN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNr : (4 * η + 1) ^ 4 + Real.exp (2 * j * (τ + 1) / η) + 4 / δ ≤ N := by
    refine hN₃.trans ?_
    exact_mod_cast hNN3
  have r1 : 0 < (4 * η + 1) ^ 4 := by positivity
  have r2 := Real.exp_pos (2 * j * (τ + 1) / η)
  have r3 : 0 < 4 / δ := by positivity
  have hNlog : (4 * η + 1) ^ 4 ≤ (N : ℝ) := by linarith only [hNr, r2, r3]
  have hNexp : 2 * j * (τ + 1) / η ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith only [hNr, r1, r3]
  have hNδ : 4 / δ ≤ N := by linarith only [hNr, r1, r2]
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1'
  have hNl0 : 0 ≤ η * (N * Real.log N) := mul_nonneg hη.le (mul_nonneg hN0.le hlog0)
  have hs1 : s₁ * N ≤ s := (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le).trans hs
  have hs2 : s₂ * N ≤ s := (mul_le_mul_of_nonneg_right (le_max_right _ _) hN0.le).trans hs
  -- the number of gates that are used
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈η * (N * Real.log N)⌉₊ := ⟨_, rfl⟩
  have hk₀1 : η * (N * Real.log N) ≤ k₀ := by
    rw [hk₀]
    exact Nat.le_ceil _
  have hk₀2 : (k₀ : ℝ) ≤ η * (N * Real.log N) + 1 := by
    rw [hk₀]
    exact (Nat.ceil_lt_add_one hNl0).le
  have hk₀k : k₀ ≤ k := by
    rw [hk₀]
    exact Nat.ceil_le.2 hk
  have hk₀3 : k₀ ^ 2 ≤ N ^ 3 := by
    have h1 := log_sq_le hη hNlog
    have h2 : (k₀ : ℝ) ≤ N * (η * Real.log N + 1) := by linarith only [hk₀2, hN1']
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg k₀) h2 2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N : ℝ) ^ 2)
    have h5 : (k₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      have e1 : ((N : ℝ) * (η * Real.log N + 1)) ^ 2 = (N : ℝ) ^ 2 * (η * Real.log N + 1) ^ 2 := by ring
      have e2 : (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * N := by ring
      rw [e1] at h3
      rw [e2]
      exact h3.trans h4
    exact_mod_cast h5
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = ⌈τ * N⌉₊ := ⟨_, rfl⟩
  have hjT : ((j * T₁ : ℕ) : ℝ) ≤ η * (N * Real.log N) / 2 := by
    have h1 : (T₁ : ℝ) ≤ (τ + 1) * N := by
      have h2 : (T₁ : ℝ) ≤ τ * N + 1 := by
        rw [hT₁]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h2, hN1']
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    have h3 := hNexp
    rw [div_le_iff₀ hη] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hN0.le
    push_cast
    linarith only [h2, h4]
  have hjk : j * T₁ ≤ k₀ := by
    have h1 : ((j * T₁ : ℕ) : ℝ) ≤ k₀ := by
      linarith only [hjT, hk₀1, hNl0]
    exact_mod_cast h1
  obtain ⟨K₂, hK₂⟩ := Nat.exists_eq_add_of_le hjk
  have hK₂1 : η * (N * Real.log N) / 2 ≤ K₂ := by
    have h1 : (k₀ : ℝ) = ((j * T₁ : ℕ) : ℝ) + K₂ := by
      rw [hK₂]
      exact Nat.cast_add _ _
    linarith only [h1, hjT, hk₀1]
  -- the growth of the last gates
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin N) → Prop, G = fun B' => θ * (cell blk a).card ≤ ((B' ∩ cell blk a).card : ℝ) :=
    ⟨_, rfl⟩
  have hgr : ∀ k' : ℕ, K₂ ≤ k' → k' ≤ k₀ → ∀ s' : ℕ, s₁ * N ≤ s' → ∀ U' B' : Finset (Fin N), a₀ ≤ (B' ∩ cell blk a).card →
      prb q v s' k' U' B' G ≤ δ / 2 := by
    intro k' h1 h2 s' hs' U' B' hB'
    have h3 := hN₁ N blk w v hNN1 hg hv a ha s' k' hs' ((Nat.pow_le_pow_left h2 2).trans hk₀3) U' B' hB'
    rw [← prb_of_frac v hv.nonneg hq1 s' k' U' B' (cell blk a) (θ * (cell blk a).card)] at h3
    rw [hG]
    refine h3.trans ?_
    have h4 : (K₂ : ℝ) ≤ k' := by exact_mod_cast h1
    have h5 : 2 * Real.log N ≤ L / (4 * ((q : ℝ) ^ 2 + 1)) * k' / N := by
      rw [hLη, le_div_iff₀ hN0, div_mul_eq_mul_div, le_div_iff₀ hη]
      linarith only [h4, hK₂1]
    have h6 : Real.exp (-(L / (4 * ((q : ℝ) ^ 2 + 1)) * k' / N)) ≤ Real.exp (-(2 * Real.log N)) :=
      Real.exp_le_exp.2 (neg_le_neg h5)
    have h7 : (N : ℝ) * Real.exp (-(2 * Real.log N)) = 1 / N := by
      have h8 : -(2 * Real.log N) = -Real.log N + -Real.log N := by ring
      rw [h8, Real.exp_add, Real.exp_neg, Real.exp_log hN0, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul, one_div]
    have h8 : 1 / (N : ℝ) ≤ δ / 4 := by
      have h9 := one_div_le_one_div_of_le r3 hNδ
      rwa [one_div_div] at h9
    have h9 := mul_le_mul_of_nonneg_left h6 hN0.le
    linarith only [h7, h8, h9]
  -- the attempts
  have hatt : ∀ i : ℕ, i ≤ j → ∀ s' : ℕ, s₁ * N ≤ s' → s₂ * N ≤ s' → ∀ U' B' : Finset (Fin N), B'.Nonempty →
      prb q v s' (i * T₁ + K₂) U' B' G ≤ δ / 2 + β ^ i := by
    intro i
    induction i with
    | zero =>
      intro _ s' _ _ U' B' _
      have h1 := prb_le_one hv.nonneg hv.sum_le hq1 s' (0 * T₁ + K₂) U' B' G
      rw [pow_zero]
      linarith only [h1, hδ]
    | succ i ih =>
      intro hi s' h1 h2 U' B' hB'
      have e1 : (i + 1) * T₁ + K₂ = T₁ + (i * T₁ + K₂) := by ring
      have hle : i * T₁ + K₂ ≤ k₀ := by
        rw [hK₂]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right T₁ (Nat.le_of_succ_le hi)) K₂
      have h2' : s₂ * N ≤ ((s' + (i * T₁ + K₂) : ℕ) : ℝ) := by
        refine h2.trans ?_
        exact_mod_cast Nat.le_add_right s' (i * T₁ + K₂)
      have hfirst : prb q v (s' + (i * T₁ + K₂)) T₁ U' B' (fun B'' => a₀ ≤ (B'' ∩ cell blk a).card) ≤ β := by
        have h3 := hN₂ N blk w v hNN2 hg hv a ha (s' + (i * T₁ + K₂)) h2' U' B' hB'
        rw [← hT₁] at h3
        exact (prb_of_card v hv.nonneg hq1 _ T₁ U' B' (cell blk a) a₀).trans (h3.trans hβp)
      have hrest : ∀ U'' B'' : Finset (Fin N), (B'.Nonempty → B''.Nonempty) →
          prb q v s' (i * T₁ + K₂) U'' B'' G ≤ δ / 2 + β ^ i * ind (¬ a₀ ≤ (B'' ∩ cell blk a).card) := by
        intro U'' B'' hne
        by_cases h : a₀ ≤ (B'' ∩ cell blk a).card
        · rw [ind_of_not (not_not.2 h), mul_zero, add_zero]
          exact hgr (i * T₁ + K₂) (Nat.le_add_left _ _) hle s' h1 U'' B'' h
        · rw [ind_of h, mul_one]
          exact ih (Nat.le_of_succ_le hi) s' h1 h2 U'' B'' (hne hB')
      have h3 := prb_comp hv.nonneg hv.sum_le hq1 s' T₁ (i * T₁ + K₂) U' B' (fun B'' => a₀ ≤ (B'' ∩ cell blk a).card) G
        (by linarith only [hδ] : 0 ≤ δ / 2) (pow_nonneg hβ0 i) hfirst hrest
      rw [e1, pow_succ]
      exact h3
  have hlast : ∀ U' B' : Finset (Fin N), B'.Nonempty → prb q v s k₀ U' B' G ≤ δ := by
    intro U' B' hB'
    have h1 := hatt j le_rfl s hs1 hs2 U' B' hB'
    rw [← hK₂] at h1
    linarith only [h1, hj, hδ]
  -- all gates
  have hk' : k = (k - k₀) + k₀ := (Nat.sub_add_cancel hk₀k).symm
  have hall : prb q v s ((k - k₀) + k₀) U B G ≤ δ + 0 * 1 :=
    prb_comp hv.nonneg hv.sum_le hq1 s (k - k₀) k₀ U B (fun _ => True) G hδ.le le_rfl
      (prb_le_one hv.nonneg hv.sum_le hq1 _ _ U B _) fun U' B' hne => by
        rw [zero_mul, add_zero]
        exact hlast U' B' (hne hB)
  rw [← hk', zero_mul, add_zero, hG] at hall
  exact (prb_of_frac v hv.nonneg hq1 s k U B (cell blk a) (θ * (cell blk a).card)).ge.trans hall

end StrongDesign.HubGraph

end
