import Designs.LowerBounds.WeakRelative.Characters
import Designs.Weak.Relative.SecondMoments.SignChain.Labels
import Misc.Designs.Sharpenings.MatchingsRelative.SetChain

/-!
# A signed partition with one part that contains almost all sites

Let one part of a signed partition contain all but `r` sites. After `t` layers of random perfect matchings, started at a
sign configuration `σ` of the same sector, the function `g` of the partition has almost its stationary mean `h`. The
proof expands the other parts in characters. The kernel of the circuit acts on a character `χ_A` by the set chain `setRun`, and
all signs are removed by domination (`Dom`).

## Main results

* `pow_mul_schedKernel_mulVec_charF`: `q^|A| (K χ_A)(σ)` is `setRun` applied to `B ↦ ∏_{i ∈ B} q σ_i`.
* `Dom.abs_sum_sub_le`: the sum over the sets of parts other than `g` for a function `f` differs from `f ∅ ∏ (1 + w_k)`
  by at most `∏ (1 + w_k)` times the increase of a dominating function from `∅` to the sites outside part `g`.
* `matchAvg_kernel_giant_le`: the relative distance to the stationary mean `h` for a partition with a giant part.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ}

/-! ## Characters under a circuit -/

private theorem pullback_of_mem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∈ A) :
    pullback A u v = insert u (insert v A) := by
  ext i
  have hm : i ∈ pullback A u v ↔ relabel u v i ∈ A := mem_filter.trans (and_iff_right (mem_univ i))
  by_cases hi : i = u
  · rw [hm, hi, relabel, Function.update_self]
    exact iff_of_true hv (mem_insert_self u _)
  · rw [hm, relabel, Function.update_of_ne hi, id, mem_insert, mem_insert]
    exact ⟨fun h => Or.inr (Or.inr h), fun h => (h.resolve_left hi).elim (fun h1 => by rw [h1]; exact hv) fun h1 => h1⟩

private theorem pullback_of_notMem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∉ A) :
    pullback A u v = (A.erase u).erase v := by
  ext i
  have hm : i ∈ pullback A u v ↔ relabel u v i ∈ A := mem_filter.trans (and_iff_right (mem_univ i))
  by_cases hi : i = u
  · rw [hm, hi, relabel, Function.update_self]
    exact iff_of_false hv fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl
  · rw [hm, relabel, Function.update_of_ne hi, id, mem_erase, mem_erase]
    exact ⟨fun h => ⟨fun h1 => hv (h1 ▸ h), hi, h⟩, fun h => h.2.2⟩

/-- One gate: with the weight `q^|A|`, the action on characters is one step of the set chain. -/
private theorem pow_mul_gateAct (q : ℝ) (e : Edge n) (G : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    q ^ A.card * WeakRelativeLower.gateAct q e G A = setStep q e (fun B => q ^ B.card * G B) A := by
  have hcross : ∀ I D : Finset (Fin n), I.card = A.card + 1 → D.card + 1 = A.card →
      q ^ A.card * (eta q * ((G I + G D) / 2)) =
        1 / (q ^ 2 + 1) * (q ^ I.card * G I) + (1 - 1 / (q ^ 2 + 1)) * (q ^ D.card * G D) := by
    intro I D hI hD
    have h0 : (q ^ 2 + 1) * (1 / (q ^ 2 + 1)) = 1 := mul_one_div_cancel (by positivity)
    have h1 : eta q = 2 * q * (1 / (q ^ 2 + 1)) := by unfold eta; ring
    have h2 : 1 - 1 / (q ^ 2 + 1) = q ^ 2 * (1 / (q ^ 2 + 1)) := by linear_combination (-1 : ℝ) * h0
    rw [hI, ← hD, h1, h2]
    ring
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
  · have hs : e.1.1 ∈ A ↔ e.1.2 ∈ A := iff_of_true h1 h2
    have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h hs
    unfold WeakRelativeLower.gateAct setStep
    rw [ite_eq_right hc, ite_eq_left hs, pullback_of_mem h2, pullback_of_mem h1, insert_eq_of_mem h2,
      insert_eq_of_mem h1, insert_eq_of_mem h2]
    change _ = q ^ A.card * G A
    ring
  · have hs : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => h2 (h.1 h1)
    have hc : Crosses A (e.1.1, e.1.2) := hs
    have hI : (insert e.1.1 (insert e.1.2 A)).card = A.card + 1 := by
      rw [insert_eq_of_mem (mem_insert_of_mem h1), card_insert_of_notMem h2]
    have h3 : e.1.2 ∉ A.erase e.1.1 := fun h => h2 (mem_of_mem_erase h)
    have hD : ((A.erase e.1.1).erase e.1.2).card + 1 = A.card := by
      rw [erase_eq_of_notMem h3, card_erase_add_one h1]
    unfold WeakRelativeLower.gateAct setStep
    rw [ite_eq_left hc, ite_eq_right hs, pullback_of_notMem h2, pullback_of_mem h1, Finset.insert_comm e.1.2 e.1.1 A,
      add_comm (G ((A.erase e.1.1).erase e.1.2))]
    exact hcross _ _ hI hD
  · have hs : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => h1 (h.2 h2)
    have hc : Crosses A (e.1.1, e.1.2) := hs
    have hI : (insert e.1.1 (insert e.1.2 A)).card = A.card + 1 := by
      rw [insert_eq_of_mem h2, card_insert_of_notMem h1]
    have hD : ((A.erase e.1.1).erase e.1.2).card + 1 = A.card := by
      rw [erase_eq_of_notMem h1, card_erase_add_one h2]
    have hE : (A.erase e.1.2).erase e.1.1 = (A.erase e.1.1).erase e.1.2 := by
      ext x
      simp only [mem_erase]
      exact and_left_comm
    unfold WeakRelativeLower.gateAct setStep
    rw [ite_eq_left hc, ite_eq_right hs, pullback_of_mem h2, pullback_of_notMem h1, hE]
    exact hcross _ _ hI hD
  · have hs : e.1.1 ∈ A ↔ e.1.2 ∈ A := iff_of_false h1 h2
    have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h hs
    unfold WeakRelativeLower.gateAct setStep
    rw [ite_eq_right hc, ite_eq_left hs, pullback_of_notMem h2, pullback_of_notMem h1, erase_eq_of_notMem h1,
      erase_eq_of_notMem h2, erase_eq_of_notMem h1]
    change _ = q ^ A.card * G A
    ring

private theorem pow_mul_schedAct (q : ℝ) (F : Finset (Fin n) → ℝ) (S : List (Edge n)) (A : Finset (Fin n)) :
    q ^ A.card * WeakRelativeLower.schedAct q S F A = setRun q (fun B => q ^ B.card * F B) S A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : setRun q (fun B => q ^ B.card * F B) S = fun B => q ^ B.card * WeakRelativeLower.schedAct q S F B :=
      funext fun B => (ih B).symm
    change _ = setStep q e (setRun q (fun B => q ^ B.card * F B) S) A
    rw [h]
    exact pow_mul_gateAct q e (WeakRelativeLower.schedAct q S F) A

/-- **The kernel of a circuit on a character** is the set chain applied to a product function. -/
theorem pow_mul_schedKernel_mulVec_charF (hq : 1 < q) (σ : Config n) (S : List (Edge n)) (A : Finset (Fin n)) :
    q ^ A.card * (schedKernel q (S.map toGate).reverse).mulVec (charF A) σ =
      setRun q (siteProd fun i => q * spin (σ i)) S A := by
  have h := WeakRelativeLower.mulVec_charF hq S A σ
  rw [toGateList_get] at h
  have hF : (fun B : Finset (Fin n) => q ^ B.card * charF B σ) = siteProd fun i => q * spin (σ i) :=
    funext fun B => by
      change q ^ B.card * ∏ i ∈ B, spin (σ i) = ∏ i ∈ B, q * spin (σ i)
      rw [prod_mul_distrib, prod_const]
  rw [h, ← hF]
  exact pow_mul_schedAct q (fun B => charF B σ) S A

/-! ## The sum over the sets of parts other than one -/

private theorem fib_disjoint (Y : SLab n) {a b : Fin n} (hab : a ≠ b) : Disjoint (Y.fib a) (Y.fib b) :=
  Finset.disjoint_left.2 fun _ ha hb => hab ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)

/-- `∑_D ∏_{k ∈ D} w_k φ(⋃_{k ∈ D} F_k)` over the sets `D` of labels without `g`, where `w_k = t_k q^(-|F_k|)`. -/
private def partSum (q : ℝ) (Y : SLab n) (g : Fin n) (φ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ D ∈ (univ.erase g).powerset, (∏ k ∈ D, spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) * φ (D.biUnion Y.fib)

/-- `∏_{k ≠ g} (1 + w_k)`. -/
private def restProd (q : ℝ) (Y : SLab n) (g : Fin n) : ℝ :=
  ∏ k ∈ univ.erase g, (1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card)

private theorem partSum_add (q : ℝ) (Y : SLab n) (g : Fin n) (φ ψ : Finset (Fin n) → ℝ) :
    partSum q Y g (fun A => φ A + ψ A) = partSum q Y g φ + partSum q Y g ψ := by
  unfold partSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => mul_add _ _ _

private theorem partSum_const_mul (q : ℝ) (Y : SLab n) (g : Fin n) (c : ℝ) (φ : Finset (Fin n) → ℝ) :
    partSum q Y g (fun A => c * φ A) = c * partSum q Y g φ := by
  unfold partSum
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem abs_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) : |s * x| = |x| := by
  rcases hs with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

private theorem inv_mem (hq : 2 ≤ q) : 0 ≤ q⁻¹ ∧ q⁻¹ ≤ 1 / 2 ∧ q⁻¹ ≤ 1 := by
  have h : q⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hq
  exact ⟨inv_nonneg.2 (by linarith only [hq]), by linarith only [h], by linarith only [h]⟩

private theorem weight_bounds (hq : 2 ≤ q) (Y : SLab n) (k : Fin n) :
    0 ≤ 1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card ∧
      ((Y.fib k).Nonempty → |spin (Y.t k) * q⁻¹ ^ (Y.fib k).card| ≤ 1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) := by
  obtain ⟨h0, h1, h2⟩ := inv_mem hq
  have hp0 : 0 ≤ q⁻¹ ^ (Y.fib k).card := pow_nonneg h0 _
  have hp1 : q⁻¹ ^ (Y.fib k).card ≤ 1 := pow_le_one₀ h0 h2
  have ha : |spin (Y.t k) * q⁻¹ ^ (Y.fib k).card| = q⁻¹ ^ (Y.fib k).card :=
    (abs_sign_mul (spin_cases _) _).trans (abs_of_nonneg hp0)
  have hl := neg_abs_le (spin (Y.t k) * q⁻¹ ^ (Y.fib k).card)
  rw [ha] at hl
  refine ⟨by linarith only [hl, hp1], fun hne => ?_⟩
  have h3 : q⁻¹ ^ (Y.fib k).card ≤ q⁻¹ := pow_le_of_le_one h0 h2 (card_pos.2 hne).ne'
  rw [ha]
  linarith only [hl, h1, h3]

private theorem subset_biUnion_fib_iff (Y : SLab n) (S D : Finset (Fin n)) :
    S ⊆ D.biUnion Y.fib ↔ ∀ x ∈ S, Y.l x ∈ D := by
  constructor
  · intro h x hx
    obtain ⟨k, hk, hxk⟩ := mem_biUnion.1 (h hx)
    rw [(mem_filter.1 hxk).2]
    exact hk
  · intro h x hx
    exact mem_biUnion.2 ⟨Y.l x, h x hx, mem_filter.2 ⟨mem_univ x, rfl⟩⟩

/-- The sum for `up_S`, if `S` has no site in part `g`: it is a product over the labels. -/
private theorem abs_partSum_up_le (hq : 2 ≤ q) (Y : SLab n) (g : Fin n) {S : Finset (Fin n)}
    (hS : ∀ x ∈ S, Y.l x ≠ g) : |partSum q Y g (fun A => if S ⊆ A then 1 else 0)| ≤ restProd q Y g := by
  have h1 : ∀ D ∈ (univ.erase g).powerset,
      (∏ k ∈ D, spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) * (if S ⊆ D.biUnion Y.fib then (1 : ℝ) else 0) =
        (∏ k ∈ D, spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) *
          ∏ k ∈ univ.erase g \ D, (if k ∈ S.image Y.l then (0 : ℝ) else 1) := by
    intro D _
    congr 1
    by_cases h : ∀ x ∈ S, Y.l x ∈ D
    · rw [ite_eq_left ((subset_biUnion_fib_iff Y S D).2 h)]
      refine Eq.symm (prod_eq_one fun k hk => ite_eq_right fun hk' => ?_)
      obtain ⟨x, hx, hxk⟩ := mem_image.1 hk'
      exact (mem_sdiff.1 hk).2 (hxk ▸ h x hx)
    · rw [ite_eq_right fun h' : S ⊆ D.biUnion Y.fib => h ((subset_biUnion_fib_iff Y S D).1 h')]
      push Not at h
      obtain ⟨x, hx, hxD⟩ := h
      exact Eq.symm (prod_eq_zero (mem_sdiff.2 ⟨mem_erase.2 ⟨hS x hx, mem_univ _⟩, hxD⟩)
        (ite_eq_left (mem_image_of_mem Y.l hx)))
  have h2 : partSum q Y g (fun A => if S ⊆ A then 1 else 0) = ∏ k ∈ univ.erase g,
      (spin (Y.t k) * q⁻¹ ^ (Y.fib k).card + if k ∈ S.image Y.l then (0 : ℝ) else 1) :=
    (sum_congr rfl h1).trans (prod_add _ _ _).symm
  rw [h2, abs_prod, restProd]
  refine prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
  by_cases hk : k ∈ S.image Y.l
  · obtain ⟨x, _, hxk⟩ := mem_image.1 hk
    rw [ite_eq_left hk, add_zero]
    exact (weight_bounds hq Y k).2 ⟨x, mem_filter.2 ⟨mem_univ x, hxk⟩⟩
  · rw [ite_eq_right hk, add_comm _ (1 : ℝ)]
    exact (abs_of_nonneg (weight_bounds hq Y k).1).le

private theorem abs_partSum_sub_le {f F : Finset (Fin n) → ℝ} (h : Dom f F) (hq : 2 ≤ q) (Y : SLab n) (g : Fin n) :
    |partSum q Y g f - f ∅ * restProd q Y g| ≤ restProd q Y g * (F (univ \ Y.fib g) - F ∅) := by
  have hH : 0 ≤ restProd q Y g := prod_nonneg fun k _ => (weight_bounds hq Y k).1
  induction h with
  | up S =>
    change |partSum q Y g (fun A => if S ⊆ A then 1 else 0) - (if S ⊆ ∅ then (1 : ℝ) else 0) * restProd q Y g| ≤
      restProd q Y g * ((if S ⊆ univ \ Y.fib g then (1 : ℝ) else 0) - if S ⊆ ∅ then (1 : ℝ) else 0)
    by_cases hS : S = ∅
    · have h1 : ∀ B : Finset (Fin n), (if S ⊆ B then (1 : ℝ) else 0) = 1 := fun B =>
        ite_eq_left (by rw [hS]; exact empty_subset B)
      have h2 : partSum q Y g (fun A => if S ⊆ A then 1 else 0) = restProd q Y g := by
        unfold partSum restProd
        rw [prod_one_add]
        exact sum_congr rfl fun D _ => (congrArg (fun z => (∏ k ∈ D, spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) * z)
          (h1 (D.biUnion Y.fib))).trans (mul_one _)
      exact le_of_eq (by rw [h2, h1, h1, one_mul, sub_self, sub_self, abs_zero, mul_zero])
    · have h0 : (if S ⊆ ∅ then (1 : ℝ) else 0) = 0 := ite_eq_right fun h => hS (subset_empty.1 h)
      rw [h0, zero_mul, sub_zero, sub_zero]
      by_cases hg : ∀ x ∈ S, Y.l x ≠ g
      · have h1 : S ⊆ univ \ Y.fib g := fun x hx =>
          mem_sdiff.2 ⟨mem_univ x, fun h => hg x hx (mem_filter.1 h).2⟩
        rw [ite_eq_left h1, mul_one]
        exact abs_partSum_up_le hq Y g hg
      · push Not at hg
        obtain ⟨x, hx, hxg⟩ := hg
        have h1 : partSum q Y g (fun A => if S ⊆ A then 1 else 0) = 0 := sum_eq_zero fun D hD => by
          have h2 : ¬ S ⊆ D.biUnion Y.fib := fun h => by
            have h3 := (subset_biUnion_fib_iff Y S D).1 h x hx
            rw [hxg] at h3
            exact (mem_erase.1 (mem_powerset.1 hD h3)).1 rfl
          exact mul_eq_zero_of_right _ (ite_eq_right h2)
        rw [h1, abs_zero]
        exact mul_nonneg hH (by split_ifs <;> norm_num)
  | @add f₁ F₁ f₂ F₂ _ _ ih1 ih2 =>
    calc |partSum q Y g (fun A => f₁ A + f₂ A) - (f₁ ∅ + f₂ ∅) * restProd q Y g|
        = |(partSum q Y g f₁ - f₁ ∅ * restProd q Y g) + (partSum q Y g f₂ - f₂ ∅ * restProd q Y g)| := by
          rw [partSum_add]
          congr 1
          ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ restProd q Y g * (F₁ (univ \ Y.fib g) - F₁ ∅) + restProd q Y g * (F₂ (univ \ Y.fib g) - F₂ ∅) :=
          add_le_add ih1 ih2
      _ = restProd q Y g * ((F₁ (univ \ Y.fib g) + F₂ (univ \ Y.fib g)) - (F₁ ∅ + F₂ ∅)) := by ring
  | @smul f₁ F₁ c C hc _ ih =>
    calc |partSum q Y g (fun A => c * f₁ A) - c * f₁ ∅ * restProd q Y g|
        = |c * (partSum q Y g f₁ - f₁ ∅ * restProd q Y g)| := by
          rw [partSum_const_mul]
          congr 1
          ring
      _ = |c| * |partSum q Y g f₁ - f₁ ∅ * restProd q Y g| := abs_mul _ _
      _ ≤ C * (restProd q Y g * (F₁ (univ \ Y.fib g) - F₁ ∅)) :=
          mul_le_mul hc ih (abs_nonneg _) ((abs_nonneg c).trans hc)
      _ = restProd q Y g * (C * F₁ (univ \ Y.fib g) - C * F₁ ∅) := by ring

/-- **The remaining parts.** The sum over the sets `D` of labels without `g` for a dominated function `f`. -/
theorem Dom.abs_sum_sub_le {f F : Finset (Fin n) → ℝ} (h : Dom f F) (hq : 2 ≤ q) (Y : SLab n) (g : Fin n) :
    |∑ D ∈ (univ.erase g).powerset, (∏ k ∈ D, spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) * f (D.biUnion Y.fib) -
        f ∅ * ∏ k ∈ univ.erase g, (1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card)| ≤
      (∏ k ∈ univ.erase g, (1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card)) * (F (univ \ Y.fib g) - F ∅) :=
  abs_partSum_sub_le h hq Y g

/-! ## A partition with a giant part -/

/-- On its sector, `g` of a partition is twice the product over the labels other than one, expanded in characters. -/
private theorem g_eq_two_mul (Y : SLab n) (g : Fin n) {y : Config n} (hy : parity y = Y.sgn) :
    Y.g y = 2 * ∑ D ∈ (univ.erase g).powerset, (∏ k ∈ D, spin (Y.t k)) * charF (D.biUnion Y.fib) y := by
  have hexp : ∏ k ∈ univ.erase g, (1 + spin (Y.t k) * charF (Y.fib k) y) =
      ∑ D ∈ (univ.erase g).powerset, (∏ k ∈ D, spin (Y.t k)) * charF (D.biUnion Y.fib) y := by
    rw [prod_one_add]
    refine sum_congr rfl fun D _ => ?_
    have h1 : charF (D.biUnion Y.fib) y = ∏ k ∈ D, charF (Y.fib k) y :=
      prod_biUnion fun _ _ _ _ hab => fib_disjoint Y hab
    rw [h1, prod_mul_distrib]
  have hs : ∀ k, spin (Y.t k) * charF (Y.fib k) y = 1 ∨ spin (Y.t k) * charF (Y.fib k) y = -1 := fun k => by
    rcases spin_cases (Y.t k) with h | h <;> rcases charF_cases (Y.fib k) y with h' | h' <;> rw [h, h'] <;> norm_num
  have hall : ∏ k, spin (Y.t k) * charF (Y.fib k) y = 1 := by
    have h1 : ∏ k, charF (Y.fib k) y = parity y := prod_fiberwise univ Y.l fun i => spin (y i)
    have h2 : ∏ k, spin (Y.t k) = Y.sgn := rfl
    rw [prod_mul_distrib, h1, h2, hy]
    rcases Y.sgn_cases with h | h <;> rw [h] <;> norm_num
  have h3 : spin (Y.t g) * charF (Y.fib g) y * ∏ k ∈ univ.erase g, spin (Y.t k) * charF (Y.fib k) y = 1 :=
    (mul_prod_erase univ (fun k => spin (Y.t k) * charF (Y.fib k) y) (mem_univ g)).trans hall
  have h4 : Y.g y = (1 + spin (Y.t g) * charF (Y.fib g) y) *
      ∏ k ∈ univ.erase g, (1 + spin (Y.t k) * charF (Y.fib k) y) :=
    (mul_prod_erase univ (fun k => 1 + spin (Y.t k) * charF (Y.fib k) y) (mem_univ g)).symm
  have h5 : (∏ k ∈ univ.erase g, (1 + spin (Y.t k) * charF (Y.fib k) y)) *
      ∏ k ∈ univ.erase g, spin (Y.t k) * charF (Y.fib k) y =
        ∏ k ∈ univ.erase g, (1 + spin (Y.t k) * charF (Y.fib k) y) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rcases hs k with h | h <;> rw [h] <;> norm_num
  rw [← hexp, h4]
  linear_combination (∏ k ∈ univ.erase g, (1 + spin (Y.t k) * charF (Y.fib k) y)) * h3 -
    spin (Y.t g) * charF (Y.fib g) y * h5

/-- The kernel of a circuit on `g` of a partition, at a configuration of the same sector. -/
private theorem mulVec_g_eq (hq : 1 < q) (Y : SLab n) (g : Fin n) {σ : Config n} (hσ : parity σ = Y.sgn)
    (S : List (Edge n)) :
    (schedKernel q (S.map toGate).reverse).mulVec Y.g σ =
      2 * partSum q Y g (setRun q (siteProd fun i => q * spin (σ i)) S) := by
  have h2 : ∀ A : Finset (Fin n), (schedKernel q (S.map toGate).reverse).mulVec (charF A) σ =
      (q ^ A.card)⁻¹ * setRun q (siteProd fun i => q * spin (σ i)) S A := fun A => by
    rw [← pow_mul_schedKernel_mulVec_charF hq σ S A, inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans hq).ne')]
  have h3 : ∀ y, schedKernel q (S.map toGate).reverse σ y * Y.g y =
      ∑ D ∈ (univ.erase g).powerset, 2 * ((∏ k ∈ D, spin (Y.t k)) *
        (schedKernel q (S.map toGate).reverse σ y * charF (D.biUnion Y.fib) y)) := fun y => by
    by_cases hy : parity σ = parity y
    · rw [g_eq_two_mul Y g (hy.symm.trans hσ), mul_sum, mul_sum]
      exact sum_congr rfl fun D _ => by ring
    · have h0 : schedKernel q (S.map toGate).reverse σ y = 0 := sched_parity hq _ hy
      rw [h0, zero_mul]
      exact (sum_eq_zero fun D _ => by rw [zero_mul, mul_zero, mul_zero]).symm
  calc (schedKernel q (S.map toGate).reverse).mulVec Y.g σ
      = ∑ y, schedKernel q (S.map toGate).reverse σ y * Y.g y := rfl
    _ = ∑ y, ∑ D ∈ (univ.erase g).powerset, 2 * ((∏ k ∈ D, spin (Y.t k)) *
          (schedKernel q (S.map toGate).reverse σ y * charF (D.biUnion Y.fib) y)) := sum_congr rfl fun y _ => h3 y
    _ = ∑ D ∈ (univ.erase g).powerset, ∑ y, 2 * ((∏ k ∈ D, spin (Y.t k)) *
          (schedKernel q (S.map toGate).reverse σ y * charF (D.biUnion Y.fib) y)) := sum_comm
    _ = ∑ D ∈ (univ.erase g).powerset, 2 * ((∏ k ∈ D, spin (Y.t k)) *
          (schedKernel q (S.map toGate).reverse).mulVec (charF (D.biUnion Y.fib)) σ) :=
        sum_congr rfl fun D _ => by
          rw [← mul_sum, ← mul_sum]
          rfl
    _ = 2 * partSum q Y g (setRun q (siteProd fun i => q * spin (σ i)) S) := by
        unfold partSum
        rw [mul_sum]
        refine sum_congr rfl fun D _ => ?_
        have hc : (D.biUnion Y.fib).card = ∑ k ∈ D, (Y.fib k).card :=
          card_biUnion fun _ _ _ _ hab => fib_disjoint Y hab
        rw [h2, prod_mul_distrib, prod_pow_eq_pow_sum, inv_pow, hc]
        ring

private theorem matchAvg_partSum (q : ℝ) (t : ℕ) (Y : SLab n) (g : Fin n)
    (φ : List (Edge n) → Finset (Fin n) → ℝ) :
    matchAvg n t (fun S => partSum q Y g (φ S)) = partSum q Y g fun A => matchAvg n t fun S => φ S A := by
  unfold partSum
  rw [matchAvg_sum]
  exact sum_congr rfl fun _ _ => matchAvg_const_mul _ _

private theorem giant_arith {X H a b p δ : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hp : p ≤ 1 / 2) (ha : |a| ≤ p) (hb : |b| ≤ p)
    (hX : |X - H| ≤ H * δ) : |(1 + a) * X - (1 + b) * H| ≤ 4 * (δ + p) * ((1 + b) * H) := by
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hp0 : 0 ≤ p := (abs_nonneg a).trans ha
  have h1 : |1 + a| ≤ 2 := abs_le.2 ⟨by linarith only [ha1, hp], by linarith only [ha2, hp]⟩
  have h2 : |a - b| ≤ 2 * p := abs_le.2 ⟨by linarith only [ha1, hb2], by linarith only [ha2, hb1]⟩
  have h3 : 0 ≤ H * (1 / 2 + b) := mul_nonneg hH (by linarith only [hb1, hp])
  have h4 : H ≤ 2 * ((1 + b) * H) := by nlinarith only [h3]
  calc |(1 + a) * X - (1 + b) * H| = |(1 + a) * (X - H) + (a - b) * H| := by
        congr 1
        ring
    _ ≤ |(1 + a) * (X - H)| + |(a - b) * H| := abs_add_le _ _
    _ = |1 + a| * |X - H| + |a - b| * H := by rw [abs_mul, abs_mul, abs_of_nonneg hH]
    _ ≤ 2 * (H * δ) + 2 * p * H :=
        add_le_add (mul_le_mul h1 hX (abs_nonneg _) zero_le_two) (mul_le_mul_of_nonneg_right h2 hH)
    _ = 2 * (δ + p) * H := by ring
    _ ≤ 2 * (δ + p) * (2 * ((1 + b) * H)) := mul_le_mul_of_nonneg_left h4 (by linarith only [hδ, hp0])
    _ = 4 * (δ + p) * ((1 + b) * H) := by ring

/-- **A partition with a giant part.** If part `g` contains all but at most `r` sites, the mean of `g` of the partition
after `t` random matching layers from `σ` differs from `h` by at most the relative error `4 (Φ(U) - 1 + q^(-(n - r)))`,
where `U` is the set of sites outside part `g` and `Φ` dominates the averaged set chain. -/
theorem matchAvg_kernel_giant_le (hq : 2 ≤ q) {t r : ℕ} (hr : r < n) (Y : SLab n) (g : Fin n)
    (hg : n - r ≤ (Y.fib g).card) (σ : Config n) (hσ : parity σ = Y.sgn) {Φ : Finset (Fin n) → ℝ}
    (h : Dom (fun A => matchAvg n t fun S => setRun q (siteProd fun i => q * spin (σ i)) S A) Φ) (h0 : Φ ∅ = 1) :
    |matchAvg n t (fun S => sectorMass n q Y.sgn * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ) - Y.h q| ≤
      4 * (Φ (univ \ Y.fib g) - 1 + q⁻¹ ^ (n - r)) * Y.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨hi0, hi2, hi1⟩ := inv_mem hq
  obtain ⟨φ, hφ⟩ : ∃ φ : Finset (Fin n) → ℝ,
      φ = fun A => matchAvg n t fun S => setRun q (siteProd fun i => q * spin (σ i)) S A := ⟨_, rfl⟩
  rw [← hφ] at h
  have hφ0 : φ ∅ = 1 := by
    have h1 : ∀ S : List (Edge n), setRun q (siteProd fun i => q * spin (σ i)) S ∅ = 1 := fun S =>
      (setRun_empty q _ S).trans prod_empty
    simp only [hφ, h1]
    exact matchAvg_const 1
  have hM : matchAvg n t (fun S => sectorMass n q Y.sgn * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ) =
      (1 + Y.sgn * q⁻¹ ^ n) * partSum q Y g φ := by
    have h1 : ∀ S : List (Edge n),
        sectorMass n q Y.sgn * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ =
          (1 + Y.sgn * q⁻¹ ^ n) * partSum q Y g (setRun q (siteProd fun i => q * spin (σ i)) S) := fun S => by
      rw [mulVec_g_eq hq1 Y g hσ S, SLab.sectorMass_eq hq1 Y.sgn_cases]
      ring
    simp only [h1]
    rw [matchAvg_const_mul, matchAvg_partSum, hφ]
  have hh : Y.h q = (1 + spin (Y.t g) * q⁻¹ ^ (Y.fib g).card) * restProd q Y g :=
    (mul_prod_erase univ (fun k => 1 + spin (Y.t k) * q⁻¹ ^ (Y.fib k).card) (mem_univ g)).symm
  have hX := abs_partSum_sub_le h hq Y g
  rw [hφ0, one_mul, h0] at hX
  have hδ : 0 ≤ Φ (univ \ Y.fib g) - 1 := by
    have h1 := (h.apply_empty_le (univ \ Y.fib g)).2
    rw [h0] at h1
    exact sub_nonneg.2 h1
  have hp : q⁻¹ ^ (n - r) ≤ 1 / 2 := (pow_le_of_le_one hi0 hi1 (by omega)).trans hi2
  have ha : |Y.sgn * q⁻¹ ^ n| ≤ q⁻¹ ^ (n - r) := by
    rw [abs_sign_mul Y.sgn_cases, abs_of_nonneg (pow_nonneg hi0 _)]
    exact pow_le_pow_of_le_one hi0 hi1 (Nat.sub_le n r)
  have hb : |spin (Y.t g) * q⁻¹ ^ (Y.fib g).card| ≤ q⁻¹ ^ (n - r) := by
    rw [abs_sign_mul (spin_cases _), abs_of_nonneg (pow_nonneg hi0 _)]
    exact pow_le_pow_of_le_one hi0 hi1 hg
  rw [hM, hh]
  exact giant_arith (prod_nonneg fun k _ => (weight_bounds hq Y k).1) hδ hp ha hb hX

end StrongDesign

end
