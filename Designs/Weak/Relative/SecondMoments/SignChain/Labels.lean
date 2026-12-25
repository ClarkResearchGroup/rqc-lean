import Designs.Weak.Relative.SecondMoments.SignChain.Defs
import Designs.Weak.Relative.SecondMoments.SignChain.Algebra

/-!
# Signed labellings: counting, signs and the base case

A merge lowers the number of parts by one and conserves the sector `∏ t`; the initial labelling gives `2^n δ_τ` and
`2^n π(τ)`; the case `T = 0` of the induction (Step 6 of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`).
Moves and the cut count of Step 5 are in `Misc/Designs/BlockEquilibration/RandomEdge/Labels.lean`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

theorem spin_cases (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp [spin]

theorem prod_pm {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 := by
  refine Finset.prod_induction f (fun x => x = 1 ∨ x = -1) ?_ (Or.inl rfl) (fun i _ => hf i)
  rintro a b (rfl | rfl) (rfl | rfl) <;> simp

theorem charF_cases (T : Finset (Fin n)) (x : Config n) : charF T x = 1 ∨ charF T x = -1 :=
  prod_pm T _ fun _ => spin_cases _

namespace SLab

theorem g_nonneg (X : SLab n) (x : Config n) : 0 ≤ X.g x := by
  refine Finset.prod_nonneg fun k _ => ?_
  rcases spin_cases (X.t k) with h | h <;> rcases charF_cases (X.fib k) x with h' | h' <;>
    rw [h, h'] <;> norm_num

theorem h_nonneg {q : ℝ} (hq : 1 < q) (X : SLab n) : 0 ≤ X.h q := by
  refine Finset.prod_nonneg fun k _ => ?_
  have hq0 : 0 < q := by linarith
  have h1 : q⁻¹ ^ (X.fib k).card ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 hq0.le) (inv_le_one_of_one_le₀ hq.le)
  have h0 : 0 ≤ q⁻¹ ^ (X.fib k).card := pow_nonneg (inv_nonneg.2 hq0.le) _
  rcases spin_cases (X.t k) with h | h <;> rw [h] <;> nlinarith

theorem sgn_merge (X : SLab n) {a b : Fin n} (hab : a ≠ b) : (X.merge a b).sgn = X.sgn := by
  have key : ∀ f : Fin n → ℝ, ∏ k, f k = f a * f b * ∏ k ∈ (univ.erase a).erase b, f k := by
    intro f
    have h1 := Finset.mul_prod_erase univ f (Finset.mem_univ a)
    have h2 := Finset.mul_prod_erase (univ.erase a) f
      (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
    rw [← h1, ← h2]; ring
  unfold sgn
  rw [key (fun k => spin ((X.merge a b).t k)), key (fun k => spin (X.t k))]
  have hr : ∏ k ∈ (univ.erase a).erase b, spin ((X.merge a b).t k) =
      ∏ k ∈ (univ.erase a).erase b, spin (X.t k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h1 : k ≠ b := (Finset.mem_erase.1 hk).1
    have h2 : k ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    simp [merge, Function.update_of_ne h1, Function.update_of_ne h2]
  rw [hr]
  congr 1
  have : (X.merge a b).t a = true := by simp [merge]
  have h2 : (X.merge a b).t b = (X.t a == X.t b) := by
    simp [merge, Function.update_of_ne hab.symm]
  simp only [this, h2]
  cases X.t a <;> cases X.t b <;> simp [spin]

theorem parts_merge (X : SLab n) (e : Gate n) (hab : X.l e.fst ≠ X.l e.snd) :
    (X.merge (X.l e.fst) (X.l e.snd)).parts + 1 = X.parts := by
  have himg : univ.image (X.merge (X.l e.fst) (X.l e.snd)).l =
      (univ.image X.l).erase (X.l e.fst) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, merge]
    constructor
    · rintro ⟨s, hs⟩
      by_cases h : X.l s = X.l e.fst
      · simp only [h, ↓reduceIte] at hs
        exact ⟨hs ▸ hab.symm, e.snd, hs⟩
      · simp only [h, ↓reduceIte] at hs
        exact ⟨hs ▸ h, s, hs⟩
    · rintro ⟨hk, s, rfl⟩
      exact ⟨s, by simp only [hk, ↓reduceIte]⟩
  unfold parts
  rw [himg]
  exact Finset.card_erase_add_one (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem one_le_parts (X : SLab n) (hn : 1 ≤ n) : 1 ≤ X.parts := by
  unfold parts
  apply Finset.card_pos.2
  exact ⟨X.l ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem init_g (τ y : Config n) : (init τ).g y = 2 ^ n * (if y = τ then 1 else 0) := by
  have hf : ∀ k, (init τ).fib k = {k} := fun k => by
    ext i
    simp only [fib, init, id, Finset.mem_singleton]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have : (init τ).g y = ∏ i, (1 + spin (τ i) * spin (y i)) := by
    unfold g
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hf k]; simp [charF, init]
  rw [this]
  split_ifs with hy
  · subst hy
    have : ∀ i, 1 + spin (y i) * spin (y i) = 2 := fun i => by
      cases y i <;> norm_num [spin]
    simp [this]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have : 1 + spin (τ i) * spin (y i) = 0 := by
      revert hi
      cases y i <;> cases τ i <;> norm_num [spin]
    rw [mul_zero, Finset.prod_eq_zero (Finset.mem_univ i) this]

theorem init_h (q : ℝ) (τ : Config n) : (init τ).h q = 2 ^ n * piWeight q τ := by
  have hf : ∀ k, (init τ).fib k = {k} := fun k => by
    ext i
    simp only [fib, init, id, Finset.mem_singleton]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have h2 : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
  rw [h2, piWeight, ← Finset.prod_mul_distrib]
  unfold h
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hf k]; simp [init, div_eq_mul_inv]
  ring

theorem init_parts (τ : Config n) : (init τ).parts = n := by
  simp [parts, init]

theorem init_sgn (τ : Config n) : (init τ).sgn = parity τ := rfl

theorem sgn_cases (X : SLab n) : X.sgn = 1 ∨ X.sgn = -1 :=
  prod_pm _ _ fun _ => spin_cases _

theorem sum_piWeight (q : ℝ) (_hq : q ≠ 0) : ∑ y : Config n, piWeight q y = 1 := by
  unfold piWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => (1 + spin b / q) / 2)]
  have : ∑ b : Bool, (1 + spin b / q) / 2 = 1 := by
    simp [spin]; ring
  rw [this]; simp

theorem sum_piWeight_parity (q : ℝ) (_hq : q ≠ 0) :
    ∑ y : Config n, piWeight q y * parity y = q⁻¹ ^ n := by
  have : ∀ y : Config n, piWeight q y * parity y = ∏ i, ((1 + spin (y i) / q) / 2 * spin (y i)) := by
    intro y
    unfold piWeight parity
    rw [Finset.prod_mul_distrib]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => (1 + spin b / q) / 2 * spin b)]
  have : ∑ b : Bool, (1 + spin b / q) / 2 * spin b = q⁻¹ := by
    simp [spin]; ring
  rw [this]; simp

/-- `π(Ω_s) = (1 + s q^{−n})/2` for `s = ±1`. -/
theorem sectorMass_eq {q : ℝ} (hq : 1 < q) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sectorMass n q s = (1 + s * q⁻¹ ^ n) / 2 := by
  have hq0 : q ≠ 0 := by linarith
  unfold sectorMass
  rw [Finset.sum_filter]
  have : ∀ y : Config n, (if parity y = s then piWeight q y else 0) =
      (piWeight q y + s * (piWeight q y * parity y)) / 2 := by
    intro y
    rcases prod_pm univ (fun i => spin (y i)) (fun i => spin_cases _) with h | h <;>
      rcases hs with rfl | rfl <;> simp only [parity, h] <;> norm_num
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_piWeight q hq0,
    sum_piWeight_parity q hq0]

/-- Base case, one part: `π(Ω_s) g_X(σ) = h(X)` on the sector of `X`. -/
theorem base_one {q : ℝ} (hq : 1 < q) (X : SLab n) (h1 : X.parts = 1) (σ : Config n)
    (hσ : parity σ = X.sgn) : sectorMass n q X.sgn * X.g σ = X.h q := by
  obtain ⟨k0, hk0⟩ := Finset.card_eq_one.1 h1
  have hl : ∀ i, X.l i = k0 := fun i => by
    have : X.l i ∈ univ.image X.l := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hk0] at this; simpa using this
  have hf0 : X.fib k0 = univ := by ext i; simp [fib, hl]
  have hf : ∀ k, k ≠ k0 → X.fib k = ∅ := fun k hk => by
    ext i; simp [fib, hl i]; exact fun h => hk h.symm
  set s0 := spin (X.t k0) with hs0
  set P := ∏ k ∈ univ.erase k0, (1 + spin (X.t k)) with hP
  set R := ∏ k ∈ univ.erase k0, spin (X.t k) with hR
  have hg : X.g σ = (1 + s0 * parity σ) * P := by
    unfold g
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k0), hf0]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [hf k (Finset.mem_erase.1 hk).1, charF]
  have hh : X.h q = (1 + s0 * q⁻¹ ^ n) * P := by
    unfold h
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k0), hf0]
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [hf k (Finset.mem_erase.1 hk).1]
  have hsg : X.sgn = s0 * R := by
    unfold sgn; rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k0)]
  have hPR : P * R = P := by
    rw [hP, hR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases spin_cases (X.t k) with h | h <;> rw [h] <;> norm_num
  have hs02 : s0 * s0 = 1 := by rcases spin_cases (X.t k0) with h | h <;> rw [hs0, h] <;> norm_num
  rw [sectorMass_eq hq X.sgn_cases, hg, hh, hσ, hsg]
  have : (1 + s0 * (s0 * R)) * P = 2 * P := by
    have : s0 * (s0 * R) = R := by rw [← mul_assoc, hs02, one_mul]
    rw [this]; linarith
  calc (1 + s0 * R * q⁻¹ ^ n) / 2 * ((1 + s0 * (s0 * R)) * P)
      = (1 + s0 * R * q⁻¹ ^ n) * P := by rw [this]; ring
    _ = P + s0 * q⁻¹ ^ n * (P * R) := by ring
    _ = _ := by rw [hPR]; ring

/-- Base case, `c` parts: `g_X(σ) ≤ C^c h(X)`, `C = 2q/(q−1)`. -/
theorem g_le_pow_mul_h {q : ℝ} (hq : 1 < q) (X : SLab n) (σ : Config n) :
    X.g σ ≤ (2 * q / (q - 1)) ^ X.parts * X.h q := by
  classical
  set C := 2 * q / (q - 1) with hC
  have hfac : ∀ k, 1 + spin (X.t k) * charF (X.fib k) σ ≤
      (if (X.fib k).Nonempty then C else 1) * (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) := by
    intro k
    by_cases hne : (X.fib k).Nonempty
    · simp only [hne, ↓reduceIte]
      exact part_ratio_le hq (Finset.card_pos.2 hne) (X.t k) (charF_cases _ _)
    · simp only [hne, ↓reduceIte]
      have : X.fib k = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      simp [this, charF]
  have hpart : (∏ k : Fin n, if (X.fib k).Nonempty then C else 1) = C ^ X.parts := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    unfold parts
    congr 1
    ext k
    simp [fib, Finset.Nonempty]
  have hnn : ∀ k ∈ (univ : Finset (Fin n)), 0 ≤ 1 + spin (X.t k) * charF (X.fib k) σ := by
    intro k _
    rcases spin_cases (X.t k) with h | h <;> rcases charF_cases (X.fib k) σ with h' | h' <;>
      rw [h, h'] <;> norm_num
  calc X.g σ ≤ ∏ k, ((if (X.fib k).Nonempty then C else 1) *
        (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card)) :=
        Finset.prod_le_prod₀ hnn (fun k _ => hfac k)
    _ = C ^ X.parts * X.h q := by rw [Finset.prod_mul_distrib, hpart]; rfl

end SLab

end BlockEquilibration
