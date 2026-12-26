import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.Weak.Relative.SecondMoments.CriterionProof
import Misc.Designs.Sharpenings.GridWeak.Process

/-!
# Functions of the signs near one site

A function `h` of the signs on a small set `I` is run through blocks `Bs` of connected gates and then through a circuit
`R`. After the blocks the process on signed partitions has one part, up to a small potential. What is left of the
dependence on the start `σ` are characters of nonempty sets inside the light cone of `I`, which `R` damps.

* `app_charF_sub_le`: a character varies over a sector at most by twice its weight `wt`.
* `val_sub_le`: the variation of `g_Z` over a sector, for a state `Z` whose sites outside `C` have one label.
* `local_bound`: the value of `h` is within the fraction `3 θ` of its mean over the sector.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt tilt_const_mul tilt_add pot mean_tilt_pot_le from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private blockRate from Designs.Weak.Relative.SecondMoments.CriterionProof
open private charF_mul_self sum_pi_charF pullback_eq parity_eq from Designs.Weak.Relative.SecondMoments.Converse

variable {n L D : ℕ}

/-! ## Characters -/

private lemma app_cons (q : ℝ) (e : Edge n) (R : List (Edge n)) (f : Config n → ℝ) :
    app q (e :: R) f = app q R ((BlockEquilibration.gateKernel q (toGate e)).mulVec f) := by
  have h1 : schedKernel q ((e :: R).map toGate).reverse =
      schedKernel q (R.map toGate).reverse * BlockEquilibration.gateKernel q (toGate e) := by simp [schedKernel]
  rw [app, app, h1, ← Matrix.mulVec_mulVec]

private lemma pullback_out {A : Finset (Fin n)} (u : Fin n) {v : Fin n} (hv : v ∉ A) :
    pullback A u v = (A.erase u).erase v := by
  ext i
  simp only [pullback, mem_filter, mem_univ, true_and, relabel, Function.update_apply, mem_erase, id]
  by_cases h1 : i = u <;> by_cases h2 : i = v <;> simp_all

private lemma pullback_in {A : Finset (Fin n)} (u : Fin n) {v : Fin n} (hv : v ∈ A) :
    pullback A u v = insert u (insert v A) := by
  ext i
  simp only [pullback, mem_filter, mem_univ, true_and, relabel, Function.update_apply, mem_insert, id]
  by_cases h1 : i = u <;> by_cases h2 : i = v <;> simp_all

private lemma gate_agree {q : ℝ} (hq : 1 < q) (e : Gate n) {A : Finset (Fin n)} (h : e.fst ∈ A ↔ e.snd ∈ A) :
    (BlockEquilibration.gateKernel q e).mulVec (charF A) = charF A := by
  funext x
  rw [gate_char hq, ite_eq_right (show ¬ Crosses A (e.fst, e.snd) from not_not.2 h), pullback_eq h, pullback_eq h.symm]
  ring

private lemma gate_conflict {q : ℝ} (hq : 1 < q) (e : Gate n) {A : Finset (Fin n)} (h : ¬(e.fst ∈ A ↔ e.snd ∈ A)) :
    (BlockEquilibration.gateKernel q e).mulVec (charF A) =
      (eta q / 2) • (charF ((A.erase e.fst).erase e.snd) + charF (insert e.fst (insert e.snd A))) := by
  funext x
  rw [gate_char hq, ite_eq_left (show Crosses A (e.fst, e.snd) from h)]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases h1 : e.fst ∈ A
  · have h2 : e.snd ∉ A := fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
    rw [pullback_out _ h2, pullback_in _ h1, Finset.insert_comm]
    ring
  · have h2 : e.snd ∈ A := by tauto
    rw [pullback_in _ h2, pullback_out _ h1, Finset.erase_right_comm]
    ring

/-- The gates `R` leave at most the fraction `wt (eta q) R A` of the variation of `χ_A`. -/
theorem app_charF_sub_le {q : ℝ} (hq : 1 < q) (R : List (Edge n)) (A : Finset (Fin n)) (σ σ' : Config n) :
    |app q R (charF A) σ - app q R (charF A) σ'| ≤ 2 * wt (eta q) R A := by
  induction R generalizing A with
  | nil =>
    simp only [app, schedKernel, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mulVec, wt]
    split_ifs with hA
    · simp [hA, charF]
    · rcases charF_cases A σ with h | h <;> rcases charF_cases A σ' with h' | h' <;> rw [h, h'] <;> norm_num
  | cons e R ih =>
    rw [app_cons, wt]
    split_ifs with h
    · rw [gate_agree hq (toGate e) h]
      exact ih A
    · have hc : 0 ≤ eta q / 2 := by linarith [zero_lt_eta hq]
      have h1 := abs_le.1 (ih ((A.erase e.1.1).erase e.1.2))
      have h2 := abs_le.1 (ih (insert e.1.1 (insert e.1.2 A)))
      rw [gate_conflict hq (toGate e) h]
      simp only [app, toGate, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at h1 h2 ⊢
      rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hc
      · linarith only [h1.1, h2.1]
      · linarith only [h1.2, h2.2]

private lemma wt_empty (r : ℝ) (R : List (Edge n)) : wt r R ∅ = 0 := by
  induction R with
  | nil => simp [wt]
  | cons e R ih => simpa [wt] using ih

private lemma wt_nonneg {r : ℝ} (hr : 0 ≤ r) (R : List (Edge n)) : ∀ A, 0 ≤ wt r R A := by
  induction R with
  | nil => intro A; simp only [wt]; split_ifs <;> norm_num
  | cons e R ih =>
    intro A
    simp only [wt]
    split_ifs
    · exact ih A
    · exact mul_nonneg (by linarith) (add_nonneg (ih _) (ih _))

private lemma subset_cone (W : List (Edge n)) : ∀ A, A ⊆ cone A W := by
  induction W with
  | nil => exact fun A => Subset.rfl
  | cons e W ih =>
    intro A
    simp only [cone]
    split_ifs
    · exact ((subset_insert _ _).trans (subset_insert _ _)).trans (ih _)
    · exact ih A

/-! ## Linear functions of `h` -/

private lemma app_sum {ι : Type*} (q : ℝ) (W : List (Edge n)) (s : Finset ι) (c : ι → ℝ) (f : ι → Config n → ℝ)
    (σ : Config n) :
    app q W (fun y => ∑ i ∈ s, c i * f i y) σ = ∑ i ∈ s, c i * app q W (f i) σ := by
  simp only [app, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

private lemma app_eq_sector {q : ℝ} (hq : 1 < q) (W : List (Edge n)) (f : Config n → ℝ) (σ : Config n) :
    app q W f σ = ∑ y : Config n with parity y = parity σ, schedKernel q (W.map toGate).reverse σ y * f y := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rfl
  · change schedKernel q (W.map toGate).reverse σ y * f y = 0
    rw [sched_parity hq _ (Ne.symm h), zero_mul]

private lemma app_parity {q : ℝ} (hq : 1 < q) (W : List (Edge n)) (f : Config n → ℝ) (σ : Config n) :
    app q W (fun y => parity y * f y) σ = parity σ * app q W f σ := by
  rw [app_eq_sector hq, app_eq_sector hq, Finset.mul_sum]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]; ring

private lemma avg_eq_div (q : ℝ) (σ : Config n) (f : Config n → ℝ) :
    avg q σ f = (∑ y : Config n with parity y = parity σ, piWeight q y * f y) / sectorMass n q (parity σ) := by
  rw [avg, Finset.sum_div]
  exact sum_congr rfl fun y hy => by rw [sectorWeight_eq, (mem_filter.1 hy).2]; ring

private lemma sectorMass_pos {q : ℝ} (hq : 1 < q) (σ : Config n) : 0 < sectorMass n q (parity σ) :=
  Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨σ, by simp⟩

private lemma sectorMass_le_one {q : ℝ} (hq : 1 < q) (s : ℝ) : sectorMass n q s ≤ 1 := by
  rw [← SLab.sum_piWeight (n := n) q (by linarith)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => (piWeight_pos hq y).le

/-- The gates preserve the mean over a sector. -/
private lemma avg_app {q : ℝ} (hq : 1 < q) (W : List (Edge n)) (f : Config n → ℝ) (σ : Config n) :
    avg q σ (app q W f) = avg q σ f := by
  rw [avg_eq_div, avg_eq_div]
  congr 1
  have h1 : ∀ x ∈ univ.filter (fun y : Config n => parity y = parity σ), piWeight q x * app q W f x =
      ∑ y : Config n with parity y = parity σ, piWeight q x * schedKernel q (W.map toGate).reverse x y * f y := by
    intro x hx
    rw [app_eq_sector hq, (mem_filter.1 hx).2, Finset.mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [sum_congr rfl h1, Finset.sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← sched_stationary hq (W.map toGate).reverse y, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · rw [sched_parity hq _ fun h' => h (h'.trans (mem_filter.1 hy).2), mul_zero]

private lemma abs_sub_avg_le {q : ℝ} (hq : 1 < q) {σ : Config n} {f : Config n → ℝ} {a B : ℝ}
    (h : ∀ y, parity y = parity σ → |a - f y| ≤ B) : |a - avg q σ f| ≤ B := by
  have hm := sectorMass_pos hq σ
  have h1 : ∑ y : Config n with parity y = parity σ, piWeight q y * f y ≤ (a + B) * sectorMass n q (parity σ) := by
    rw [sectorMass, Finset.mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h y (mem_filter.1 hy).2)).1]) (piWeight_pos hq y).le
  have h2 : (a - B) * sectorMass n q (parity σ) ≤ ∑ y : Config n with parity y = parity σ, piWeight q y * f y := by
    rw [sectorMass, Finset.mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_comm (piWeight q y)]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h y (mem_filter.1 hy).2)).2]) (piWeight_pos hq y).le
  rw [← div_le_iff₀ hm, ← avg_eq_div] at h1
  rw [← le_div_iff₀ hm, ← avg_eq_div] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The variation of one state -/

/-- The expansion of a product over the labels in the unions of parts. -/
private lemma prod_fib (Z : SLab n) (u : Fin n → ℝ) :
    ∏ k, (1 + spin (Z.t k) * ∏ i ∈ Z.fib k, u i) =
      ∑ S ∈ univ.powerset, (∏ k ∈ S, spin (Z.t k)) * ∏ i with Z.l i ∈ S, u i := by
  rw [Finset.prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise_of_maps_to (s := univ.filter fun i => Z.l i ∈ S) (t := S)
    (g := Z.l) fun i hi => (mem_filter.1 hi).2]
  congr 1
  refine prod_congr rfl fun k hk => prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [SLab.mem_fib, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hk, h⟩, fun h => h.2⟩

private lemma g_eq (Z : SLab n) :
    Z.g = fun y => ∑ S ∈ univ.powerset, (∏ k ∈ S, spin (Z.t k)) * charF (univ.filter fun i => Z.l i ∈ S) y :=
  funext fun y => prod_fib Z fun i => spin (y i)

private lemma h_eq (q : ℝ) (Z : SLab n) : Z.h q = ∑ y, piWeight q y * Z.g y := by
  have h1 := prod_fib Z fun _ => q⁻¹
  simp only [Finset.prod_const] at h1
  rw [SLab.h, h1, g_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← one_div, ← sum_pi_charF, Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

private lemma pot_nonneg (m : ℕ) : 0 ≤ pot 3 m := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) m
  unfold pot
  linarith

private lemma four_pow_le {m : ℕ} (hm : 2 ≤ m) : (4 : ℝ) ^ m ≤ 16 / 9 * pot 3 m := by
  have h : (16 : ℝ) + 48 * m ≤ 7 * 4 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; push_cast; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  unfold pot
  norm_num
  linarith

/-- If no empty label has the sign `-`, the weight of a state is not too small. -/
private lemma two_pow_le {q : ℝ} (hq : 2 ≤ q) (Z : SLab n) (hZ : ∀ k, Z.fib k = ∅ → Z.t k = true) :
    (2 : ℝ) ^ n ≤ 4 ^ Z.parts * Z.h q := by
  classical
  have hpart : (∏ k : Fin n, if (Z.fib k).Nonempty then (4 : ℝ) else 1) = 4 ^ Z.parts := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext k
    simp [SLab.fib, Finset.Nonempty]
  have h2 : (2 : ℝ) ^ n = ∏ _k : Fin n, (2 : ℝ) := by simp
  rw [← hpart, SLab.h, ← Finset.prod_mul_distrib, h2]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun k _ => ?_
  by_cases hne : (Z.fib k).Nonempty
  · have hi : q⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hi0 : 0 ≤ q⁻¹ := by positivity
    have h3 : q⁻¹ ^ (Z.fib k).card ≤ q⁻¹ := pow_le_of_le_one hi0 (by linarith) (card_pos.2 hne).ne'
    have h4 : 0 ≤ q⁻¹ ^ (Z.fib k).card := by positivity
    rw [ite_eq_left hne]
    rcases spin_cases (Z.t k) with h | h <;> rw [h] <;> linarith
  · have h0 := not_nonempty_iff_eq_empty.1 hne
    rw [ite_eq_right hne, hZ k h0, h0]
    norm_num [spin]

/-- The variation over a sector for a state in which all sites outside `C` have one label. -/
private lemma val_sub_le {q : ℝ} (hq : 2 ≤ q) {C : Finset (Fin n)} {x₀ : Fin n} (hx : x₀ ∉ C) {R : List (Edge n)}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ C → wt (eta q) R A ≤ θ) {Z : SLab n}
    (hZ : ∀ x y, x ∉ C → y ∉ C → Z.l x = Z.l y) {σ σ' : Config n} (h : parity σ = parity σ') :
    val q σ R Z - val q σ' R Z ≤ 32 / 9 * θ * (pot 3 Z.parts * Z.h q) := by
  have hq1 : 1 < q := by linarith
  have hh := Z.h_nonneg hq1
  have hrhs : 0 ≤ 32 / 9 * θ * (pot 3 Z.parts * Z.h q) := by have := pot_nonneg Z.parts; positivity
  by_cases hbad : ∀ k, Z.fib k = ∅ → Z.t k = true
  swap
  · push Not at hbad
    obtain ⟨k, h1, h2⟩ := hbad
    have hg : Z.g = 0 := funext fun y => prod_eq_zero (mem_univ k) (by simp [h1, h2, charF, spin])
    simpa [val, hg] using hrhs
  set b : ℝ := if Z.parts = 1 then 0 else θ with hb
  have hb0 : 0 ≤ b := by rw [hb]; split_ifs <;> simp [hθ0]
  set F : Finset (Fin n) → Finset (Fin n) := fun S => univ.filter fun i => Z.l i ∈ S with hF
  have h1 : ∀ S, Z.l x₀ ∉ S → |app q R (charF (F S)) σ - app q R (charF (F S)) σ'| ≤ 2 * b := by
    intro S hS
    refine (app_charF_sub_le hq1 R (F S) σ σ').trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rcases (F S).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · rw [h0, wt_empty]; exact hb0
    · have hp : Z.parts ≠ 1 := fun hp => hS (by
        rw [card_le_one.1 hp.le _ (mem_image_of_mem Z.l (mem_univ x₀)) _ (mem_image_of_mem Z.l (mem_univ i))]
        exact (mem_filter.1 hi).2)
      rw [hb, ite_eq_right hp]
      refine hθ _ ⟨i, hi⟩ fun j hj => ?_
      by_contra hjC
      exact hS (hZ j x₀ hjC hx ▸ (mem_filter.1 hj).2)
  have h2 : ∀ S, |app q R (charF (F S)) σ - app q R (charF (F S)) σ'| ≤ 2 * b := by
    intro S
    by_cases hS : Z.l x₀ ∈ S
    · have hc : (F Sᶜ)ᶜ = F S := by ext i; simp [hF]
      have hf : charF (F S) = fun y => parity y * charF (F Sᶜ) y :=
        funext fun y => by rw [mul_comm, parity_eq, hc]
      rw [hf, app_parity hq1, app_parity hq1, ← h, ← mul_sub, abs_mul]
      have hp : |parity σ| = 1 := by
        rcases prod_pm univ (fun i => spin (σ i)) (fun i => spin_cases _) with hp | hp <;> simp [parity, hp]
      rw [hp, one_mul]
      exact h1 _ (by simpa using hS)
    · exact h1 S hS
  have h3 : val q σ R Z - val q σ' R Z ≤ 2 ^ n * (2 * b) := by
    change app q R Z.g σ - app q R Z.g σ' ≤ _
    rw [g_eq, app_sum, app_sum, ← Finset.sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (2 * b) fun S _ => ?_).trans_eq (by simp)
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    have hc : |∏ k ∈ S, spin (Z.t k)| = 1 := by
      rcases prod_pm S (fun k => spin (Z.t k)) (fun k => spin_cases _) with hp | hp <;> simp [hp]
    rw [abs_mul, hc, one_mul]
    exact h2 S
  refine h3.trans ?_
  by_cases hp : Z.parts = 1
  · rw [hb, ite_eq_left hp]; simpa using hrhs
  rw [hb, ite_eq_right hp]
  have hp2 : 2 ≤ Z.parts := by have := Z.one_le_parts x₀.pos; omega
  have h4 := (two_pow_le hq Z hbad).trans (mul_le_mul_of_nonneg_right (four_pow_le hp2) hh)
  linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * θ by linarith)]

/-! ## The blocks -/

/-- After the blocks the process has one part, up to a small potential. -/
private lemma tilt_pot_blocks_le {q : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) {Bs : List (List (Edge n))}
    (hB : ∀ B ∈ Bs, IsWindow B) {X : SLab n} {m : ℕ} (hX : X.parts ≤ m)
    (hδ : 3 * (m : ℝ) * (1 - pPrime q / 2) ^ Bs.length ≤ 1) :
    tilt q (fun Y => pot 3 Y.parts * Y.h q) Bs.flatten X ≤ 3 / 4 * X.h q := by
  classical
  have hq1 : 1 < q := by linarith
  have hc : Bs.length ≤ countBlocks (fun B => B.CrossesJointly 1) (Bs.map RandomSchedule.fixed) := by
    unfold countBlocks
    rw [List.countP_eq_length.2, List.length_map]
    intro B hBm
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hBm
    exact decide_eq_true (RandomSchedule.crossesJointly_of_le_crossingRate
      (crossingRateConnected n _ hn fun _ _ => hB S hS).ge)
  have h := mean_tilt_pot_le hq1 (by omega) le_rfl (blockRate hq zero_le_one le_rfl) (show (0 : ℝ) ≤ 3 by norm_num)
    (Bs.map RandomSchedule.fixed) Bs.length hc X
  rw [FixedSchedule.mean_concat_fixed, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq1))
  have hr : 0 ≤ (1 - pPrime q / 2) ^ Bs.length := pow_nonneg (by linarith [pPrime_le_one hq1]) _
  set c := (1 - pPrime q / 2) ^ Bs.length
  have hXm : (X.parts : ℝ) ≤ m := by exact_mod_cast hX
  have hx0 : 0 ≤ X.parts * (3 * c) := by positivity
  have hx1 : X.parts * (3 * c) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hXm (show 0 ≤ 3 * c by linarith)]
  have h1 : (1 + 3 * c) ^ X.parts ≤ Real.exp (X.parts * (3 * c)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (3 * c)]) _
  have h2 := Real.exp_bound' hx0 hx1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  unfold pot
  nlinarith only [h1, h2, hx0, hx1]

/-- The variation over a sector of the value of a state that is constant outside `I`. -/
private lemma state_sub_le {q : ℝ} (hq : 2 ≤ q) {I : Finset (Fin n)} (hIne : I.Nonempty)
    {Bs : List (List (Edge n))} (hB : ∀ B ∈ Bs, IsWindow B) {R : List (Edge n)} {x₀ : Fin n}
    (hx : x₀ ∉ cone I Bs.flatten) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ cone I Bs.flatten → wt (eta q) R A ≤ θ)
    (hδ : 3 * ((I.card : ℝ) + 1) * (1 - pPrime q / 2) ^ Bs.length ≤ 1) {X : SLab n}
    (hX : ∀ x y, x ∉ I → y ∉ I → X.l x = X.l y) (hp : X.parts ≤ I.card + 1) {σ σ' : Config n}
    (h : parity σ = parity σ') :
    val q σ (Bs.flatten ++ R) X - val q σ' (Bs.flatten ++ R) X ≤ 3 * θ * X.h q := by
  have hq1 : 1 < q := by linarith
  have hθ0 : 0 ≤ θ := (wt_nonneg (zero_lt_eta hq1).le R I).trans (hθ I hIne (subset_cone _ _))
  have hn : 2 ≤ n := by
    obtain ⟨i, hi⟩ := hIne
    have : Nontrivial (Fin n) := ⟨i, x₀, fun h => hx (subset_cone _ _ (h ▸ hi))⟩
    exact Fin.nontrivial_iff_two_le.1 this
  set C := cone I Bs.flatten with hC
  -- the sites outside the part of the light cone that is still ahead have one label
  have h1 : tilt q (val q σ R) Bs.flatten X ≤
      tilt q (fun Y => val q σ' R Y + 32 / 9 * θ * (pot 3 Y.parts * Y.h q)) Bs.flatten X := by
    refine tilt_mono_inv hq1 (fun S Y => ∃ C', cone C' S = C ∧ ∀ x y, x ∉ C' → y ∉ C' → Y.l x = Y.l y)
      ?_ ?_ ?_ Bs.flatten X ⟨I, rfl, hX⟩
    · rintro e S Y ⟨C', h1, h2⟩ -
      simp only [cone] at h1
      split_ifs at h1
      · exact ⟨_, h1, fun x y hx hy => h2 x y (fun h => hx (by simp [h])) fun h => hy (by simp [h])⟩
      · exact ⟨C', h1, h2⟩
    · rintro e S Y ⟨C', h1, h2⟩ hab
      simp only [cone] at h1
      split_ifs at h1 with ht
      · have h3 : ∀ x, x ∉ insert e.1.1 (insert e.1.2 C') → x ≠ e.1.1 ∧ x ≠ e.1.2 ∧ x ∉ C' := fun x hx => by
          simpa only [mem_insert, not_or] using hx
        refine ⟨⟨_, h1, fun x y hx hy => ?_⟩, ⟨_, h1, fun x y hx hy => ?_⟩, ⟨_, h1, fun x y hx hy => ?_⟩⟩ <;>
          have hxy := h2 x y (h3 x hx).2.2 (h3 y hy).2.2
        · simp only [SLab.merge, hxy]
        · simp only [SLab.move, Function.update_of_ne (h3 x hx).1, Function.update_of_ne (h3 y hy).1, hxy]
        · simp only [SLab.move, Function.update_of_ne (h3 x hx).2.1, Function.update_of_ne (h3 y hy).2.1, hxy]
      · exact absurd (h2 _ _ (fun h => ht (Or.inl h)) fun h => ht (Or.inr h)) hab
    · rintro Y ⟨C', h1, h2⟩
      obtain rfl : C' = C := h1
      linarith [val_sub_le hq hx hθ0 hθ h2 h]
  rw [tilt_add, tilt_const_mul] at h1
  have h2 := tilt_pot_blocks_le hq hn hB hp (by push_cast; exact hδ)
  have hh := mul_nonneg hθ0 (X.h_nonneg hq1)
  rw [val_append hq1, val_append hq1]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32 / 9 * θ by linarith)]

/-! ## Functions of the signs on `I` -/

/-- The sites of `I` are parts of their own with the signs `η`, the other sites are one part with the sign `b`. -/
private def st (I : Finset (Fin n)) (x₀ : Fin n) (η : Config n) (b : Bool) : SLab n :=
  ⟨fun i => if i ∈ I then i else x₀, fun k => if k ∈ I then η k else if k = x₀ then b else true⟩

private lemma st_g {I : Finset (Fin n)} {x₀ : Fin n} (hx : x₀ ∉ I) (η : Config n) {b : Bool} {σ : Config n}
    (hb : spin b = parity σ * charF I η) (y : Config n) :
    (st I x₀ η b).g y = if parity y = parity σ ∧ ∀ i ∈ I, y i = η i then 2 ^ n else 0 := by
  have hfI : ∀ k ∈ I, 1 + spin ((st I x₀ η b).t k) * charF ((st I x₀ η b).fib k) y = 1 + spin (η k) * spin (y k) := by
    intro k hk
    have : (st I x₀ η b).fib k = {k} := by
      ext i
      simp only [SLab.mem_fib, st, mem_singleton]
      split_ifs with hi
      · rfl
      · exact ⟨fun h => absurd (h ▸ hk) hx, fun h => absurd (h ▸ hk) hi⟩
    rw [this]
    simp [st, hk, charF]
  have hf0 : 1 + spin ((st I x₀ η b).t x₀) * charF ((st I x₀ η b).fib x₀) y =
      1 + parity σ * parity y * (charF I η * charF I y) := by
    have : (st I x₀ η b).fib x₀ = Iᶜ := by
      ext i
      simp only [SLab.mem_fib, st, mem_compl]
      split_ifs with hi
      · exact ⟨fun h => absurd (h ▸ hi) hx, fun h => absurd hi h⟩
      · simp [hi]
    rw [this, ← parity_eq]
    simp only [st, hx, ite_false, ite_true, hb]
    ring
  by_cases hm : ∀ i ∈ I, y i = η i
  · have hc : charF I η * charF I y = 1 := by
      rw [show charF I η = charF I y from prod_congr rfl fun i hi => by rw [hm i hi], charF_mul_self]
    rw [hc, mul_one] at hf0
    by_cases hp : parity y = parity σ
    · rw [ite_eq_left ⟨hp, hm⟩]
      have : ∀ k, 1 + spin ((st I x₀ η b).t k) * charF ((st I x₀ η b).fib k) y = 2 := by
        intro k
        by_cases hk : k ∈ I
        · rw [hfI k hk, hm k hk]; cases η k <;> norm_num [spin]
        by_cases hk0 : k = x₀
        · rw [hk0, hf0, hp]
          rcases prod_pm univ (fun i => spin (σ i)) (fun i => spin_cases _) with h | h <;>
            simp only [parity, h] <;> norm_num
        · have : (st I x₀ η b).fib k = ∅ := by
            ext i
            simp only [SLab.mem_fib, st, notMem_empty, iff_false]
            split_ifs with hi
            · exact fun h => hk (h ▸ hi)
            · exact fun h => hk0 h.symm
          rw [this]
          norm_num [st, hk, hk0, charF, spin]
      simp only [SLab.g, this, prod_const, card_univ, Fintype.card_fin]
    · rw [ite_eq_right fun h => hp h.1]
      refine prod_eq_zero (mem_univ x₀) ?_
      rw [hf0]
      revert hp
      rcases prod_pm univ (fun i => spin (σ i)) (fun i => spin_cases _) with h | h <;>
        rcases prod_pm univ (fun i => spin (y i)) (fun i => spin_cases _) with h' | h' <;>
        simp only [parity, h, h'] <;> norm_num
  · rw [ite_eq_right fun h => hm h.2]
    push Not at hm
    obtain ⟨i, hi, hne⟩ := hm
    refine prod_eq_zero (mem_univ i) ?_
    rw [hfI i hi]
    revert hne
    cases y i <;> cases η i <;> norm_num [spin]

/-- **Local bound.** A nonnegative function of the signs on `I`, run through connected blocks and then through `R`, is
within the fraction `3 θ` of its mean over the sector, if `R` damps every character in the light cone of `I` to `θ`. -/
theorem local_bound {q : ℝ} (hq : 2 ≤ q) {I : Finset (Fin n)} (hIne : I.Nonempty) {Bs : List (List (Edge n))}
    (hB : ∀ B ∈ Bs, IsWindow B) {R : List (Edge n)} {x₀ : Fin n} (hx : x₀ ∉ cone I Bs.flatten) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ cone I Bs.flatten → wt (eta q) R A ≤ θ)
    (hδ : 3 * ((I.card : ℝ) + 1) * (1 - pPrime q / 2) ^ Bs.length ≤ 1)
    {h : Config n → ℝ} (h0 : ∀ y, 0 ≤ h y) (hI : DepOn h I) (σ : Config n) :
    |app q (Bs.flatten ++ R) h σ - avg q σ h| ≤ 3 * θ * avg q σ h := by
  have hq1 : 1 < q := by linarith
  have hθ0 : 0 ≤ θ := (wt_nonneg (zero_lt_eta hq1).le R I).trans (hθ I hIne (subset_cone _ _))
  have hxI : x₀ ∉ I := fun h => hx (subset_cone _ _ h)
  set W := Bs.flatten ++ R
  -- the indicator functions of the signs on `I`, as states
  set η : Finset (Fin n) → Config n := fun T i => decide (i ∈ T) with hη
  have hbT : ∀ T, ∃ b : Bool, spin b = parity σ * charF I (η T) := fun T => by
    rcases prod_pm univ (fun i => spin (σ i)) (fun i => spin_cases _) with h | h <;>
      rcases charF_cases I (η T) with h' | h' <;> simp only [parity, h, h']
    exacts [⟨true, by norm_num [spin]⟩, ⟨false, by norm_num [spin]⟩, ⟨false, by norm_num [spin]⟩,
      ⟨true, by norm_num [spin]⟩]
  choose b hb using hbT
  set X : Finset (Fin n) → SLab n := fun T => st I x₀ (η T) (b T) with hXdef
  have hg : ∀ T y, (X T).g y = if parity y = parity σ ∧ ∀ i ∈ I, y i = η T i then 2 ^ n else 0 := fun T =>
    st_g hxI (η T) (hb T)
  have hone : ∀ T, |app q W (X T).g σ - avg q σ (X T).g| ≤ 3 * θ * avg q σ (X T).g := by
    intro T
    have hXl : ∀ x y, x ∉ I → y ∉ I → (X T).l x = (X T).l y := fun x y hx hy => by simp [hXdef, st, hx, hy]
    have hXp : (X T).parts ≤ I.card + 1 := by
      refine (card_le_card fun k hk => ?_).trans (card_insert_le x₀ I)
      obtain ⟨i, -, rfl⟩ := mem_image.1 hk
      simp only [hXdef, st]
      split_ifs with hi <;> simp [hi]
    have hh : (X T).h q ≤ avg q σ (X T).g := by
      have hsum : (X T).h q = ∑ y : Config n with parity y = parity σ, piWeight q y * (X T).g y := by
        rw [h_eq, Finset.sum_filter]
        refine sum_congr rfl fun y _ => ?_
        split_ifs with hy
        · rfl
        · rw [hg, ite_eq_right fun h => hy h.1, mul_zero]
      rw [avg_eq_div, ← hsum, le_div_iff₀ (sectorMass_pos hq1 σ)]
      exact mul_le_of_le_one_right ((X T).h_nonneg hq1) (sectorMass_le_one hq1 _)
    rw [← avg_app hq1 W (X T).g σ]
    refine (abs_sub_avg_le hq1 (B := 3 * θ * (X T).h q) fun y hy => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans ?_
    · exact state_sub_le hq hIne hB hx hθ hδ hXl hXp hy.symm
    · exact state_sub_le hq hIne hB hx hθ hδ hXl hXp hy
    · rw [avg_app hq1]
      exact mul_le_mul_of_nonneg_left hh (by linarith)
  -- `h` is a sum of these indicator functions on the sector
  have hsum : ∀ y, parity y = parity σ → h y = ∑ T ∈ I.powerset, h (η T) / 2 ^ n * (X T).g y := by
    intro y hy
    have hy0 : ∀ i ∈ I, y i = η (I.filter fun i => y i = true) i := fun i hi => by simp [hη, hi]
    rw [sum_eq_single (I.filter fun i => y i = true)]
    · rw [hg, ite_eq_left ⟨hy, hy0⟩, hI y _ hy0]
      field_simp
    · intro T hT hne
      rw [hg, ite_eq_right, mul_zero]
      rintro ⟨-, h2⟩
      refine hne (Finset.ext fun i => ?_)
      by_cases hi : i ∈ I
      · simp [hi, h2 i hi, hη]
      · simp only [mem_filter, hi, false_and, iff_false]
        exact fun h => hi (mem_powerset.1 hT h)
    · exact fun h => absurd (mem_powerset.2 (filter_subset _ _)) h
  have h1 : app q W h σ = ∑ T ∈ I.powerset, h (η T) / 2 ^ n * app q W (X T).g σ := by
    rw [← app_sum, app_eq_sector hq1, app_eq_sector hq1]
    exact sum_congr rfl fun y hy => by rw [hsum y (mem_filter.1 hy).2]
  have h2 : avg q σ h = ∑ T ∈ I.powerset, h (η T) / 2 ^ n * avg q σ (X T).g := by
    simp only [avg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [hsum y (mem_filter.1 hy).2, Finset.mul_sum]
    exact sum_congr rfl fun T _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  have hc : 0 ≤ h (η T) / 2 ^ n := div_nonneg (h0 _) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hone T) hc

end StrongDesign.GridWeak

end
