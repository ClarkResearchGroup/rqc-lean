import Designs.Strong.Additive.HigherMoments.Matchings.OneLayer
import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.KCopies.Step5OneUnitaryOrTwo.Defect
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Averages.Region
import Designs.KCopies.Step7CloseRecursion.Count

/-!
# Relabelling the sites of a matching layer, and the source bound on a uniform set

The average over all relabellings `π` of the sites turns a statement about a fixed set into one about a uniform set of
the same size. This file has that average, the probability that a random matching layer crosses a set, the data
processing of the independent twirl through gates of a layer, and the bound of a uniform `u`-set by a uniform pair.

## Main results

* `symAvg_congr_card`, `symAvg_eq_powersetCard`: `symAvg A F` is the average of `F` over the sets of size `|A|`.
* `relabAvg_pow_crossCount_le`: a random matching layer has `E λ^{#gates crossing A} ≤ (1 + λ)/2`, `0 < |A| < n`.
* `Drel_latIndepCE_chanList_le`: gates inside or outside `U` do not increase `D(·‖F_U ·)`.
* **`symAvg_Drel_latIndepCE_le`**: `E D(τ‖F_U τ) ≤ C k |U|(|U| − 1)/2 · E D(τ‖F_E τ)` for uniform `u`-sets `U` and
  uniform pairs `E`.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n : ℕ}

/-! ## The average over relabellings -/

/-- The average over all permutations of the sites. -/
def relabAvg (n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, F π

theorem card_perm_pos' : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos

theorem relabAvg_const (c : ℝ) : relabAvg n (fun _ => c) = c := by
  unfold relabAvg
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ card_perm_pos'.ne']

theorem relabAvg_add (F G : Equiv.Perm (Fin n) → ℝ) :
    relabAvg n (fun π => F π + G π) = relabAvg n F + relabAvg n G := by
  unfold relabAvg
  rw [sum_add_distrib, mul_add]

theorem relabAvg_const_mul (c : ℝ) (F : Equiv.Perm (Fin n) → ℝ) : relabAvg n (fun π => c * F π) = c * relabAvg n F := by
  unfold relabAvg
  rw [← mul_sum]
  ring

theorem relabAvg_sum {ι : Type*} (s : Finset ι) (F : ι → Equiv.Perm (Fin n) → ℝ) :
    relabAvg n (fun π => ∑ i ∈ s, F i π) = ∑ i ∈ s, relabAvg n (F i) := by
  unfold relabAvg
  rw [sum_comm, mul_sum]

theorem relabAvg_mono {F G : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, F π ≤ G π) : relabAvg n F ≤ relabAvg n G :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => h π) (by positivity)

theorem relabAvg_nonneg {F : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, 0 ≤ F π) : 0 ≤ relabAvg n F :=
  mul_nonneg (by positivity) (sum_nonneg fun π _ => h π)

theorem relabAvg_mul_right (F : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    relabAvg n (fun π => F (π * σ)) = relabAvg n F := by
  unfold relabAvg
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight σ) F

theorem relabAvg_mul_left (F : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    relabAvg n (fun π => F (σ * π)) = relabAvg n F := by
  unfold relabAvg
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) F

theorem relabAvg_comm (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    relabAvg n (fun π => relabAvg n (F π)) = relabAvg n (fun σ => relabAvg n fun π => F π σ) := by
  unfold relabAvg
  rw [← mul_sum, ← mul_sum, sum_comm]

/-- The average of `F` over the relabelled copies of `A`: the mean of `F` over a uniform set of size `|A|`. -/
def symAvg (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ℝ := relabAvg n fun π => F (A.image π)

theorem image_image_perm (A : Finset (Fin n)) (σ π : Equiv.Perm (Fin n)) :
    (A.image σ).image π = A.image ⇑(π * σ) := by
  rw [image_image]
  rfl

theorem symAvg_image (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (F : Finset (Fin n) → ℝ) :
    symAvg (A.image σ) F = symAvg A F := by
  unfold symAvg
  simp only [image_image_perm]
  exact relabAvg_mul_right (fun π => F (A.image π)) σ

theorem symAvg_congr_card {A B : Finset (Fin n)} (h : A.card = B.card) (F : Finset (Fin n) → ℝ) :
    symAvg A F = symAvg B F := by
  have e : {x // x ∈ A} ≃ {x // x ∈ B} := equivOfCardEq h
  have hB : A.image e.extendSubtype = B := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact e.extendSubtype_mem x hx
    · rw [card_image_of_injective _ e.extendSubtype.injective, h]
  rw [← hB, symAvg_image]

/-- `symAvg A F` is the average of `F` over all sets of size `|A|`. -/
theorem symAvg_eq_powersetCard (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    symAvg A F = (((univ : Finset (Fin n)).powersetCard A.card).card : ℝ)⁻¹ *
      ∑ V ∈ (univ : Finset (Fin n)).powersetCard A.card, F V := by
  set P := (univ : Finset (Fin n)).powersetCard A.card with hP
  have hA : A ∈ P := mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  have hc : (0 : ℝ) < P.card := by exact_mod_cast card_pos.2 ⟨A, hA⟩
  have h1 : ∑ V ∈ P, symAvg V F = P.card * symAvg A F := by
    rw [sum_congr rfl fun V hV => symAvg_congr_card (mem_powersetCard.1 hV).2 F, sum_const, nsmul_eq_mul]
  have h2 : ∑ V ∈ P, symAvg V F = ∑ V ∈ P, F V := by
    unfold symAvg
    rw [← relabAvg_sum]
    have h3 : ∀ π : Equiv.Perm (Fin n), ∑ V ∈ P, F (V.image π) = ∑ V ∈ P, F V := by
      intro π
      have hmem : ∀ (τ : Equiv.Perm (Fin n)), ∀ V ∈ P, V.image τ ∈ P := fun τ V hV =>
        mem_powersetCard.2 ⟨subset_univ _, by
          rw [card_image_of_injective _ τ.injective]; exact (mem_powersetCard.1 hV).2⟩
      refine sum_bij' (fun V _ => V.image π) (fun V _ => V.image π.symm) (hmem π) (hmem π.symm)
        (fun V _ => ?_) (fun V _ => ?_) (fun _ _ => rfl)
      · simp [image_image]
      · simp [image_image]
    simp only [h3]
    exact relabAvg_const _
  rw [← h2, h1, inv_mul_cancel_left₀ hc.ne']

/-! ## The partner of a site -/

/-- The position map that swaps the two positions of each pair `(2i, 2i + 1)`, `i < n/2`. -/
def pairSwapFun (n : ℕ) (x : Fin n) : Fin n :=
  if h : x.val < 2 * (n / 2) then ⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩ else x

theorem pairSwapFun_involutive (n : ℕ) : Function.Involutive (pairSwapFun n) := by
  intro x
  apply Fin.ext
  by_cases h : x.val < 2 * (n / 2)
  · have h' : 2 * (x.val / 2) + (1 - x.val % 2) < 2 * (n / 2) := by omega
    simp only [pairSwapFun, h, h', dite_eq_left]
    omega
  · simp only [pairSwapFun, h, dite_eq_right, not_false_eq_true]

theorem pairSwapFun_eq_self {x : Fin n} (h : pairSwapFun n x = x) : ¬ x.val < 2 * (n / 2) := by
  intro hx
  have := congrArg Fin.val h
  simp only [pairSwapFun, hx, dite_eq_left] at this
  omega

/-- The site matched to `v` in the layer of `σ`; `v` itself if `v` is idle. -/
def partner (σ : Equiv.Perm (Fin n)) (v : Fin n) : Fin n := σ (pairSwapFun n (σ.symm v))

theorem partner_partner (σ : Equiv.Perm (Fin n)) (v : Fin n) : partner σ (partner σ v) = v := by
  unfold partner
  rw [σ.symm_apply_apply, pairSwapFun_involutive n (σ.symm v), σ.apply_symm_apply]

theorem partner_mul (π σ : Equiv.Perm (Fin n)) (v : Fin n) : partner (π * σ) (π v) = π (partner σ v) := by
  unfold partner
  have h : (π * σ).symm (π v) = σ.symm v := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, σ.apply_symm_apply]
  rw [h, Equiv.Perm.mul_apply]

theorem partner_matchGate (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) :
    partner σ (matchGate σ i).1.1 = (matchGate σ i).1.2 := by
  have hi := i.isLt
  have h : 2 * i.val < 2 * (n / 2) := by omega
  show σ (pairSwapFun n (σ.symm (σ _))) = σ _
  rw [σ.symm_apply_apply]
  congr 1
  apply Fin.ext
  simp only [pairSwapFun, h, dite_eq_left]
  omega

/-- A matched site and its partner are the two ends of a gate. -/
theorem exists_matchGate_partner (σ : Equiv.Perm (Fin n)) {v : Fin n} (h : partner σ v ≠ v) :
    ∃ i : Fin (n / 2), ((matchGate σ i).1.1 = v ∧ (matchGate σ i).1.2 = partner σ v) ∨
      ((matchGate σ i).1.1 = partner σ v ∧ (matchGate σ i).1.2 = v) := by
  have hx : (σ.symm v).val < 2 * (n / 2) := by
    by_contra hc
    refine h ?_
    unfold partner pairSwapFun
    rw [dite_eq_right hc, σ.apply_symm_apply]
  have hi : (σ.symm v).val / 2 < n / 2 := by omega
  refine ⟨⟨(σ.symm v).val / 2, hi⟩, ?_⟩
  have hv : σ (σ.symm v) = v := σ.apply_symm_apply v
  rcases Nat.mod_two_eq_zero_or_one (σ.symm v).val with h0 | h1
  · have e1 : (matchGate σ ⟨(σ.symm v).val / 2, hi⟩).1.1 = v := by
      refine (congrArg σ (Fin.ext ?_)).trans hv
      simp only
      omega
    refine Or.inl ⟨e1, ?_⟩
    rw [← partner_matchGate, e1]
  · have e1 : (matchGate σ ⟨(σ.symm v).val / 2, hi⟩).1.2 = v := by
      refine (congrArg σ (Fin.ext ?_)).trans hv
      simp only
      omega
    refine Or.inr ⟨?_, e1⟩
    have := congrArg (partner σ) (partner_matchGate σ ⟨(σ.symm v).val / 2, hi⟩)
    rw [partner_partner, e1] at this
    exact this

/-! ## A random layer crosses a set with probability at least one half -/

/-- The number of gates of the layer of `σ` with exactly one end in `A`. -/
def crossCount (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (univ.filter fun i : Fin (n / 2) => SetChain.Cross (matchGate σ i).1.1 (matchGate σ i).1.2 A).card

/-- The probability that the partner of `v` is `w`. -/
theorem relabAvg_partner_eq {v w w' : Fin n} (hw : w ≠ v) (hw' : w' ≠ v) :
    relabAvg n (fun σ => if partner σ v = w then (1 : ℝ) else 0) =
      relabAvg n (fun σ => if partner σ v = w' then (1 : ℝ) else 0) := by
  set π := Equiv.swap w w' with hπ
  have hv : π v = v := Equiv.swap_apply_of_ne_of_ne hw.symm hw'.symm
  rw [← relabAvg_mul_left (fun σ => if partner σ v = w' then (1 : ℝ) else 0) π]
  congr 1
  funext σ
  have h : partner (π * σ) v = π (partner σ v) := by
    conv_lhs => rw [← hv]
    exact partner_mul π σ v
  have hw2 : π w = w' := Equiv.swap_apply_left w w'
  refine if_congr ?_ rfl rfl
  rw [h, ← hw2, π.injective.eq_iff]

/-- A site is idle with probability at most `1/n`. -/
theorem card_mul_relabAvg_idle_le (v : Fin n) :
    (n : ℝ) * relabAvg n (fun σ => if partner σ v = v then (1 : ℝ) else 0) ≤ 1 := by
  have h1 : ∀ u : Fin n, relabAvg n (fun σ => if partner σ u = u then (1 : ℝ) else 0) =
      relabAvg n (fun σ => if partner σ v = v then (1 : ℝ) else 0) := by
    intro u
    set π := Equiv.swap u v with hπ
    have hu : π u = v := Equiv.swap_apply_left u v
    rw [← relabAvg_mul_left (fun σ => if partner σ v = v then (1 : ℝ) else 0) π]
    congr 1
    funext σ
    have h : partner (π * σ) v = π (partner σ u) := by
      conv_lhs => rw [← hu]
      exact partner_mul π σ u
    refine if_congr ?_ rfl rfl
    rw [h]
    conv_rhs => rw [← hu]
    rw [π.injective.eq_iff]
  have h2 : ∑ u : Fin n, relabAvg n (fun σ => if partner σ u = u then (1 : ℝ) else 0) ≤ 1 := by
    rw [← relabAvg_sum]
    refine (relabAvg_mono (G := fun _ => 1) fun σ => ?_).trans_eq (relabAvg_const 1)
    rw [sum_boole]
    have hle : (univ.filter fun u => partner σ u = u).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have key : ∀ c, partner σ c = c → (σ.symm c).val = n - 1 := by
        intro c hc
        have hc' : pairSwapFun n (σ.symm c) = σ.symm c := by
          apply σ.injective
          rw [σ.apply_symm_apply]
          exact hc
        have := pairSwapFun_eq_self hc'
        have := (σ.symm c).isLt
        omega
      apply σ.symm.injective
      apply Fin.ext
      rw [key a (mem_filter.1 ha).2, key b (mem_filter.1 hb).2]
    exact_mod_cast hle
  rw [sum_congr rfl fun u _ => h1 u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  exact h2

/-- The partner of `v` is a given other site with probability at least `1/n`. -/
theorem inv_le_relabAvg_partner (hn : 2 ≤ n) {v w : Fin n} (hw : w ≠ v) :
    (n : ℝ)⁻¹ ≤ relabAvg n (fun σ => if partner σ v = w then (1 : ℝ) else 0) := by
  set P := relabAvg n (fun σ => if partner σ v = w then (1 : ℝ) else 0) with hP
  set Q := relabAvg n (fun σ => if partner σ v = v then (1 : ℝ) else 0) with hQ
  have h1 : ∑ u : Fin n, relabAvg n (fun σ => if partner σ v = u then (1 : ℝ) else 0) = 1 := by
    rw [← relabAvg_sum]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact relabAvg_const 1
  rw [← sum_erase_add _ _ (mem_univ v), sum_congr rfl fun u hu => relabAvg_partner_eq (ne_of_mem_erase hu) hw,
    sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
    Nat.cast_one, ← hP, ← hQ] at h1
  have h2 : (n : ℝ) * Q ≤ 1 := card_mul_relabAvg_idle_le v
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [inv_eq_one_div, div_le_iff₀ hn0]
  by_contra hc
  rw [not_le] at hc
  have h3 := mul_lt_mul_of_pos_left hc hn1
  have h4 := congrArg (fun x => (n : ℝ) * x) h1
  simp only [mul_one] at h4
  nlinarith only [h2, h3, h4]

theorem cross_compl (x y : Fin n) (A : Finset (Fin n)) : SetChain.Cross x y Aᶜ ↔ SetChain.Cross x y A := by
  unfold SetChain.Cross
  simp only [mem_compl]
  tauto

/-- **A random matching layer crosses a proper nonempty set with probability at least one half**, in the form used by
the discount. -/
theorem relabAvg_pow_crossCount_le {A : Finset (Fin n)} (hA : 1 ≤ A.card) (hAn : A.card < n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    relabAvg n (fun σ => lam ^ crossCount σ A) ≤ (1 + lam) / 2 := by
  have hn : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the smaller side
  obtain ⟨S, hS1, hS2, hcross⟩ : ∃ S : Finset (Fin n), 1 ≤ S.card ∧ 2 * S.card ≤ n ∧
      ∀ x y, SetChain.Cross x y S ↔ SetChain.Cross x y A := by
    rcases le_or_gt (2 * A.card) n with h | h
    · exact ⟨A, hA, h, fun _ _ => Iff.rfl⟩
    · refine ⟨Aᶜ, ?_, ?_, fun x y => cross_compl x y A⟩
      · rw [card_compl, Fintype.card_fin]; omega
      · rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨v, hv⟩ := card_pos.1 hS1
  have hpt : ∀ σ : Equiv.Perm (Fin n), lam ^ crossCount σ A ≤
      1 + (-(1 - lam)) * ∑ w ∈ Sᶜ, (if partner σ v = w then (1 : ℝ) else 0) := by
    intro σ
    rw [sum_ite_eq]
    split_ifs with h
    · have hne : partner σ v ≠ v := fun e => mem_compl.1 h (e.symm ▸ hv)
      obtain ⟨i, hi⟩ := exists_matchGate_partner σ hne
      have hc : SetChain.Cross (matchGate σ i).1.1 (matchGate σ i).1.2 A := by
        rw [← hcross]
        unfold SetChain.Cross
        have hw := mem_compl.1 h
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; tauto
        · rw [h1, h2]; tauto
      have h1 : 1 ≤ crossCount σ A := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hc⟩⟩
      refine (pow_le_pow_of_le_one hlam0 hlam1 h1).trans (le_of_eq ?_)
      ring
    · rw [mul_zero, add_zero]
      exact pow_le_one₀ hlam0 hlam1
  refine (relabAvg_mono hpt).trans ?_
  rw [relabAvg_add, relabAvg_const, relabAvg_const_mul, relabAvg_sum]
  have h1 : (Sᶜ.card : ℝ) * (n : ℝ)⁻¹ ≤
      ∑ w ∈ Sᶜ, relabAvg n (fun σ => if partner σ v = w then (1 : ℝ) else 0) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun w hw => inv_le_relabAvg_partner hn fun e => ?_
    exact mem_compl.1 hw (e.symm ▸ hv)
  have h2 : (1 : ℝ) / 2 ≤ (Sᶜ.card : ℝ) * (n : ℝ)⁻¹ := by
    have h3 : n ≤ 2 * Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    have h4 : (n : ℝ) ≤ 2 * (Sᶜ.card : ℝ) := by exact_mod_cast h3
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hn0]
    linarith
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith : 0 ≤ 1 - lam)
  linarith

/-! ## Gates inside or outside a set -/

section Gates

variable {q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

theorem gateCE_latIndepCE_of_mem (e : Edge n) {U : Finset (Fin n)} (h₁ : e.1.1 ∈ U) (h₂ : e.1.2 ∈ U) (X : LatM) :
    gateCE p p' α e (latIndepCE p p' α U X) = latIndepCE p p' α U X := by
  conv_lhs => rw [← regionCE_latIndepCE p p' α U X]
  rw [gateCE_regionCE p p' α e h₁ h₂, regionCE_latIndepCE]

theorem latIndepCE_gateCE_of_mem (e : Edge n) {U : Finset (Fin n)} (h₁ : e.1.1 ∈ U) (h₂ : e.1.2 ∈ U) (X : LatM) :
    latIndepCE p p' α U (gateCE p p' α e X) = latIndepCE p p' α U X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_latIndepCE (q := q) p p' α U).trace_mul, (isCondExp_gateCE p p' α e).trace_mul,
    gateCE_latIndepCE_of_mem e h₁ h₂, ← (isCondExp_latIndepCE (q := q) p p' α U).trace_mul]

/-- A gate inside or outside `U` does not increase `D(·‖F_U ·)`. -/
theorem Drel_latIndepCE_gateCE_le (e : Edge n) {U : Finset (Fin n)} (h : e.1.1 ∈ U ↔ e.1.2 ∈ U) {τ : LatM}
    (hτ : τ.PosDef) :
    Rqc.Drel (gateCE p p' α e τ) (latIndepCE p p' α U (gateCE p p' α e τ)) ≤
      Rqc.Drel τ (latIndepCE p p' α U τ) := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  have hF := isCondExp_latIndepCE (q := q) p p' α U
  have hc : latIndepCE p p' α U (gateCE p p' α e τ) = gateCE p p' α e (latIndepCE p p' α U τ) := by
    by_cases h1 : e.1.1 ∈ U
    · rw [latIndepCE_gateCE_of_mem e h1 (h.1 h1), gateCE_latIndepCE_of_mem e h1 (h.1 h1)]
    · refine (gateCE_latIndepCE_comm p p' α e ?_ τ).symm
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨h1, fun h2 => h1 (h.2 h2)⟩
  rw [hc]
  exact hE.Drel_le hτ (hF.posDef hτ)

theorem Drel_latIndepCE_chanList_le {U : Finset (Fin n)} (l : List (Edge n))
    (h : ∀ e ∈ l, e.1.1 ∈ U ↔ e.1.2 ∈ U) {τ : LatM} (hτ : τ.PosDef) :
    Rqc.Drel (chanList p p' α l τ) (latIndepCE p p' α U (chanList p p' α l τ)) ≤
      Rqc.Drel τ (latIndepCE p p' α U τ) := by
  induction l generalizing τ with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [chanList_cons]
    refine (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) ?_).trans
      (Drel_latIndepCE_gateCE_le e (h e List.mem_cons_self) hτ)
    exact (isCondExp_gateCE (q := q) p p' α e).posDef hτ

/-! ## The source bound on a uniform set -/

theorem connOn_starEdges {U : Finset (Fin n)} {u0 : Fin n} (hu0 : u0 ∈ U) (h2 : 2 ≤ U.card) :
    ConnOn ((U.erase u0).image fun u => s(u0, u)) U := by
  have hne : (U.erase u0).Nonempty := card_pos.1 (by rw [card_erase_of_mem hu0]; omega)
  refine ⟨fun z hz => ?_, fun x => ⟨fun hx => ?_, fun ⟨z, hz, hxz⟩ => ?_⟩, fun x hx y hy => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    simpa using (ne_of_mem_erase hu).symm
  · by_cases h : x = u0
    · obtain ⟨u, hu⟩ := hne
      exact ⟨s(u0, u), mem_image_of_mem _ hu, h ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨s(u0, x), mem_image_of_mem _ (mem_erase.2 ⟨h, hx⟩), Sym2.mem_mk_right _ _⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    rcases Sym2.mem_iff.1 hxz with rfl | rfl
    · exact hu0
    · exact mem_of_mem_erase hu
  · have key : ∀ z ∈ U, (SimpleGraph.fromEdgeSet
        (((U.erase u0).image fun u => s(u0, u) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Reachable u0 z := by
      intro z hz
      by_cases h : u0 = z
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨mem_coe.2 (mem_image_of_mem _ (mem_erase.2 ⟨Ne.symm h, hz⟩)), h⟩
    exact (key x hx).symm.trans (key y hy)

/-- **The source bound on a uniform set.** `E D(τ‖F_U τ) ≤ C k |U| (|U| − 1)/2 · E D(τ‖F_E τ)` for uniform sets `U`
of a given size and uniform pairs `E`. -/
theorem symAvg_Drel_latIndepCE_le {k : ℕ} {γ : ℝ} (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {τ : LatM} (hτ : τ.PosDef) {U E : Finset (Fin n)}
    (hU : 2 ≤ U.card) (hE : E.card = 2) :
    symAvg U (fun V => Rqc.Drel τ (latIndepCE p p' α V τ)) ≤
      locC q γ * k * U.card * (((U.card : ℝ) - 1) / 2) *
        symAvg E (fun V => Rqc.Drel τ (latIndepCE p p' α V τ)) := by
  set D : Finset (Fin n) → ℝ := fun V => Rqc.Drel τ (latIndepCE p p' α V τ) with hD
  obtain ⟨u0, hu0⟩ := card_pos.1 (by omega : 0 < U.card)
  have hK : 0 ≤ locC q γ * k * U.card := by
    have := locC_nonneg hq γ
    positivity
  have hpt : ∀ π : Equiv.Perm (Fin n), D (U.image π) ≤
      locC q γ * k * U.card * ∑ u ∈ U.erase u0, 1 / 2 * D (({u0, u} : Finset (Fin n)).image π) := by
    intro π
    have hπ0 : π u0 ∈ U.image π := mem_image_of_mem _ hu0
    have hcard : (U.image π).card = U.card := card_image_of_injective _ π.injective
    have herase : (U.image π).erase (π u0) = (U.erase u0).image π := (image_erase π.injective U u0).symm
    have hc := connOn_starEdges hπ0 (by omega : 2 ≤ (U.image π).card)
    have hne : (((U.image π).erase (π u0)).image fun u => s(π u0, u)).Nonempty :=
      (card_pos.1 (by rw [card_erase_of_mem hπ0]; omega)).image _
    have h := Drel_latIndepCE_le_sum_qjs p p' α hq hγ hgap hp hp' hpk hc hne hτ
    rw [hcard, herase, image_image, sum_image] at h
    · refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) hK)
      have e : (s(π u0, π u)).toFinset = ({u0, u} : Finset (Fin n)).image π := by
        rw [Sym2.toFinset_mk_eq, image_insert, image_singleton]
      show Rqc.qjs τ (latIndepCE p p' α (s(π u0, π u)).toFinset τ) ≤ _
      rw [e]
      have hF := isCondExp_latIndepCE (q := q) p p' α (({u0, u} : Finset (Fin n)).image π)
      have h2 := Rqc.two_mul_qjs_le_Drel hτ (hF.posDef hτ) (by rw [hF.trace])
      show _ ≤ 1 / 2 * Rqc.Drel τ _
      linarith
    · intro a _ b _ hab
      exact π.injective (Sym2.congr_right.1 hab)
  refine (relabAvg_mono hpt).trans (le_of_eq ?_)
  rw [relabAvg_const_mul, relabAvg_sum, mul_assoc (locC q γ * k * U.card)]
  congr 1
  have h1 : ∀ u ∈ U.erase u0, relabAvg n (fun π => 1 / 2 * D (({u0, u} : Finset (Fin n)).image π)) =
      1 / 2 * symAvg E D := by
    intro u hu
    rw [relabAvg_const_mul]
    exact congrArg (1 / 2 * ·) (symAvg_congr_card (by rw [card_pair (ne_of_mem_erase hu).symm, hE]) D)
  rw [sum_congr rfl h1, sum_const, card_erase_of_mem hu0, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  ring

end Gates

end StrongKDesign

end
