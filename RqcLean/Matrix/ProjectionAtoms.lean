import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import RqcLean.Matrix.Basic

/-!
# Atoms of a commuting family of projections, and gentle measurement

Generic facts used by the site colouring (`ColourLemma.lean`).

* `IsProj`: orthogonal projections;
* `atom`: for idempotents `y x` of a commutative ring, `atom y t = ∏ x, (if t x then y x else 1 - y x)`; the atoms are
  orthogonal, sum to `1`, and the atoms with `t = true` on `F` sum to `∏ x ∈ F, y x`;
* `exists_reject_proj`: the rejection projection of the site colouring, in an abstract form;
* `gentle_average`: if `σ` is the normalized average of `P_c ρ P_c` over a finite family of projections, with total
  acceptance probability `s`, then every effect has probabilities in `ρ` and `σ` that differ by at most `√(1 - s)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

/-! ## Projections -/

section Proj

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- An orthogonal projection. -/
def IsProj (P : Matrix m m ℂ) : Prop := Pᴴ = P ∧ P * P = P

omit [DecidableEq m] in
theorem IsProj.posSemidef {P : Matrix m m ℂ} (h : IsProj P) : P.PosSemidef := by
  have h' := posSemidef_conjTranspose_mul_self P
  rwa [h.1, h.2] at h'

theorem isProj_one : IsProj (1 : Matrix m m ℂ) := ⟨conjTranspose_one, Matrix.one_mul _⟩

omit [DecidableEq m] in
theorem isProj_zero : IsProj (0 : Matrix m m ℂ) := ⟨conjTranspose_zero, Matrix.zero_mul _⟩

theorem IsProj.one_sub {P : Matrix m m ℂ} (h : IsProj P) : IsProj (1 - P) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, h.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.2, sub_self, sub_zero]

omit [DecidableEq m] in
theorem IsProj.mul {P Q : Matrix m m ℂ} (hP : IsProj P) (hQ : IsProj Q) (hc : P * Q = Q * P) : IsProj (P * Q) := by
  refine ⟨by rw [conjTranspose_mul, hP.1, hQ.1, hc], ?_⟩
  calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
    _ = P * P * (Q * Q) := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = P * Q := by rw [hP.2, hQ.2]

end Proj

/-! ## Atoms in a commutative ring -/

section Atoms

variable {T : Type*} [CommRing T] {X : Type*} [Fintype X] [DecidableEq X]

/-- The atom of the string `t`: `∏ x, (y x` if `t x`, else `1 - y x)`. -/
def atom (y : X → T) (t : X → Bool) : T := ∏ x, if t x then y x else 1 - y x

theorem sum_atom (y : X → T) : ∑ t, atom y t = 1 := by
  have h := Fintype.prod_sum (fun x (b : Bool) => if b then y x else 1 - y x)
  unfold atom
  rw [← h]
  refine Finset.prod_eq_one fun x _ => ?_
  simp

theorem prod_mul_atom {y : X → T} (hy : ∀ x, y x * y x = y x) (F : Finset X) (t : X → Bool) :
    (∏ x ∈ F, y x) * atom y t = if ∀ x ∈ F, t x = true then atom y t else 0 := by
  split_ifs with h
  · have e : (∏ x ∈ F, y x) = ∏ x, if x ∈ F then y x else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [e]
    unfold atom
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F
    · simp [hx, h x hx, hy]
    · simp [hx]
  · push Not at h
    obtain ⟨x, hx, ht⟩ := h
    have h1 : y x * atom y t = 0 := by
      unfold atom
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← mul_assoc]
      have : t x = false := by simpa using ht
      rw [this]
      simp [mul_sub, hy]
    rw [← Finset.prod_erase_mul _ _ hx, mul_assoc, h1, mul_zero]

omit [DecidableEq X] in
theorem atom_mul_atom {y : X → T} (hy : ∀ x, y x * y x = y x) (t t' : X → Bool) :
    atom y t * atom y t' = if t = t' then atom y t else 0 := by
  unfold atom
  rw [← Finset.prod_mul_distrib]
  split_ifs with h
  · subst h
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs
    · exact hy x
    · rw [mul_sub, mul_one, sub_mul, one_mul, hy, sub_self, sub_zero]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    cases ht : t x <;> cases ht' : t' x <;> simp [ht, ht'] at hx ⊢ <;> simp [mul_sub, sub_mul, hy]

theorem sum_atom_filter {y : X → T} (hy : ∀ x, y x * y x = y x) (F : Finset X) :
    ∑ t ∈ Finset.univ.filter (fun t : X → Bool => ∀ x ∈ F, t x = true), atom y t = ∏ x ∈ F, y x := by
  rw [Finset.sum_filter]
  calc _ = ∑ t, (∏ x ∈ F, y x) * atom y t := Finset.sum_congr rfl fun t _ => (prod_mul_atom hy F t).symm
    _ = _ := by rw [← Finset.mul_sum, sum_atom, mul_one]

omit [DecidableEq X] in
theorem atom_true (y : X → T) : atom y (fun _ => true) = ∏ x, y x := by simp [atom]

omit [DecidableEq X] in
/-- A sum of atoms is idempotent. -/
theorem sum_atom_idem {y : X → T} (hy : ∀ x, y x * y x = y x) (s : Finset (X → Bool)) :
    (∑ t ∈ s, atom y t) * (∑ t ∈ s, atom y t) = ∑ t ∈ s, atom y t := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp_rw [atom_mul_atom hy]
  simp [ht]

end Atoms

/-! ## The rejection projection -/

section Reject

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A product of elements that map to projections maps to a projection. -/
theorem isProj_map_prod {T : Type*} [CommRing T] [Algebra ℂ T] (v : T →ₐ[ℂ] Matrix m m ℂ) {ι : Type*}
    (s : Finset ι) (f : ι → T) (h : ∀ k ∈ s, IsProj (v (f k))) : IsProj (v (∏ k ∈ s, f k)) := by
  refine Finset.prod_induction f (fun a => IsProj (v a)) (fun a b ha hb => ?_) ?_ h
  · rw [map_mul]; exact ha.mul hb (by rw [← map_mul, ← map_mul, mul_comm a b])
  · rw [map_one]; exact isProj_one

/-- **Rejecting unlikely strings.** Commuting single-site tests `v (y k x)`, grouped into families `k ∈ κ`. `p` is the
law of the string of family `k` in `ρ`, `w k` a reference law with `p ≤ w + z` on every event and all-true events on
`F` of weight at most `u^{|F|}`. Keeping the strings with `p ≤ 2 w` other than the all-true one, in every family,
gives a projection `v P` that kills all `∏ x, y k x`, rejects little, and after which the all-true events have
weight at most `2 u^{|F|}`. -/
theorem exists_reject_proj {T : Type*} [CommRing T] [Algebra ℂ T] (v : T →ₐ[ℂ] Matrix m m ℂ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] {X : κ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] (y : ∀ k, X k → T)
    (hy : ∀ k x, y k x * y k x = y k x) (hyh : ∀ k x, (v (y k x))ᴴ = v (y k x)) {ρ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (w : ∀ k, (X k → Bool) → ℝ) (w0 : ∀ k t, 0 ≤ w k t) {z u : ℝ} (hu : 0 ≤ u)
    (h1 : ∀ k (s : Finset (X k → Bool)),
      ∑ t ∈ s, (v (atom (y k) t) * ρ).trace.re ≤ ∑ t ∈ s, w k t + z)
    (h2 : ∀ k (F : Finset (X k)),
      ∑ t ∈ Finset.univ.filter (fun t : X k → Bool => ∀ x ∈ F, t x = true), w k t ≤ u ^ F.card) :
    ∃ P : T, IsProj (v P) ∧ (∀ k, (∏ x, y k x) * P = 0) ∧
      ((1 - v P) * ρ).trace.re ≤ ∑ k, (2 * z + 2 * u ^ Fintype.card (X k)) ∧
      ∀ k (F : Finset (X k)),
        (v (∏ x ∈ F, y k x) * (v P * ρ * v P)).trace.re ≤ 2 * u ^ F.card := by
  have vcomm : ∀ a b : T, v a * v b = v b * v a := fun a b => by
    rw [← map_mul, ← map_mul, mul_comm a b]
  have vmul : ∀ a b : T, IsProj (v a) → IsProj (v b) → IsProj (v (a * b)) := fun a b ha hb => by
    rw [map_mul]; exact ha.mul hb (vcomm a b)
  have vone : IsProj (v 1) := by rw [map_one]; exact isProj_one
  have vsub : ∀ a : T, IsProj (v a) → IsProj (v (1 - a)) := fun a ha => by
    rw [map_sub, map_one]; exact ha.one_sub
  have htr : ∀ a b : T, IsProj (v a) → IsProj (v b) → 0 ≤ (v (a * b) * ρ).trace.re := fun a b ha hb =>
    Rqc.re_trace_mul_nonneg (vmul a b ha hb).posSemidef hρ
  have yproj : ∀ k x, IsProj (v (y k x)) := fun k x => ⟨hyh k x, by rw [← map_mul, hy]⟩
  have aproj : ∀ k t, IsProj (v (atom (y k) t)) := fun k t =>
    isProj_map_prod v _ _ fun x _ => by
      split_ifs
      · exact yproj k x
      · exact vsub _ (yproj k x)
  have asum : ∀ k (s : Finset (X k → Bool)), IsProj (v (∑ t ∈ s, atom (y k) t)) := by
    intro k s
    refine ⟨?_, ?_⟩
    · rw [map_sum, conjTranspose_sum]
      exact Finset.sum_congr rfl fun t _ => (aproj k t).1
    · rw [← map_mul, sum_atom_idem (hy k)]
  have psum : ∀ k (s : Finset (X k → Bool)),
      (v (∑ t ∈ s, atom (y k) t) * ρ).trace.re = ∑ t ∈ s, (v (atom (y k) t) * ρ).trace.re := fun k s => by
    rw [map_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  set p : ∀ k, (X k → Bool) → ℝ := fun k t => (v (atom (y k) t) * ρ).trace.re with hp
  have p0 : ∀ k t, 0 ≤ p k t := fun k t => Rqc.re_trace_mul_nonneg (aproj k t).posSemidef hρ
  set Acc : ∀ k, Finset (X k → Bool) := fun k =>
    Finset.univ.filter fun t => t ≠ (fun _ => true) ∧ p k t ≤ 2 * w k t with hAcc
  set Pk : κ → T := fun k => ∑ t ∈ Acc k, atom (y k) t with hPk
  have Pproj : ∀ k, IsProj (v (Pk k)) := fun k => asum k _
  set P : T := ∏ k, Pk k with hPdef
  have PP : IsProj (v P) := by
    rw [hPdef]; exact isProj_map_prod v Finset.univ Pk fun k _ => Pproj k
  refine ⟨P, PP, fun k => ?_, ?_, fun k F => ?_⟩
  · have hkill : (∏ x, y k x) * Pk k = 0 := by
      rw [hPk]
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [prod_mul_atom (hy k), ite_eq_right]
      intro h
      exact (Finset.mem_filter.1 ht).2.1 (funext fun x => h x (Finset.mem_univ x))
    have e : P = Pk k * ∏ k' ∈ Finset.univ.erase k, Pk k' :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    rw [e, ← mul_assoc, hkill, zero_mul]
  · have union : ∀ s : Finset κ,
        (v (1 - ∏ k ∈ s, Pk k) * ρ).trace.re ≤ ∑ k ∈ s, (v (1 - Pk k) * ρ).trace.re := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        have h := htr (1 - Pk k) (1 - ∏ k ∈ s, Pk k) (vsub _ (Pproj k))
          (vsub _ (isProj_map_prod v s Pk fun k _ => Pproj k))
        have e : (1 - Pk k) * (1 - ∏ k ∈ s, Pk k) =
            (1 - Pk k) + (1 - ∏ k ∈ s, Pk k) - (1 - Pk k * ∏ k ∈ s, Pk k) := by ring
        rw [e, map_sub, map_add, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, Complex.sub_re,
          Complex.add_re] at h
        linarith
    have one : ∀ k, (v (1 - Pk k) * ρ).trace.re ≤ 2 * z + 2 * u ^ Fintype.card (X k) := by
      intro k
      have e : 1 - Pk k = ∑ t ∈ Finset.univ \ Acc k, atom (y k) t := by
        rw [← sum_atom (y k), ← Finset.sum_sdiff (Finset.subset_univ (Acc k))]
        simp only [hPk]
        abel
      rw [e, psum]
      set B := Finset.univ.filter (fun t : X k → Bool => 2 * w k t < p k t) with hB
      set t₀ : X k → Bool := fun _ => true with ht₀
      have hBsum : ∑ t ∈ B, p k t ≤ 2 * z := by
        have h := h1 k B
        have h' : ∑ t ∈ B, 2 * w k t ≤ ∑ t ∈ B, p k t :=
          Finset.sum_le_sum fun t ht => (Finset.mem_filter.1 ht).2.le
        rw [← Finset.mul_sum] at h'
        have h'' : ∑ t ∈ B, p k t ≤ ∑ t ∈ B, w k t + z := h
        linarith
      have ht0 : t₀ ∉ B → p k t₀ ≤ 2 * u ^ Fintype.card (X k) := by
        intro h
        have h3 : p k t₀ ≤ 2 * w k t₀ := by simpa [hB] using h
        have h4 := h2 k Finset.univ
        have e1 : Finset.univ.filter (fun t : X k → Bool => ∀ x ∈ Finset.univ, t x = true) = {t₀} := by
          ext t
          simp [ht₀, funext_iff]
        rw [e1, Finset.sum_singleton, Finset.card_univ] at h4
        linarith
      have hsub : Finset.univ \ Acc k ⊆ insert t₀ B := by
        intro t ht
        rw [Finset.mem_sdiff] at ht
        rw [Finset.mem_insert]
        by_cases h : t = t₀
        · exact Or.inl h
        · refine Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
          by_contra hc
          exact ht.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, not_lt.1 hc⟩)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => p0 k t).trans ?_
      have hu' : (0 : ℝ) ≤ u ^ Fintype.card (X k) := pow_nonneg hu _
      by_cases h : t₀ ∈ B
      · rw [Finset.insert_eq_of_mem h]; linarith
      · rw [Finset.sum_insert h]
        have := ht0 h
        linarith
    have e : (1 : Matrix m m ℂ) - v P = v (1 - P) := by rw [map_sub, map_one]
    rw [e]
    exact (union Finset.univ).trans (Finset.sum_le_sum fun k _ => one k)
  · set G : T := ∏ x ∈ F, y k x with hG
    have Gproj : IsProj (v G) := isProj_map_prod v _ _ fun x _ => yproj k x
    have h3 : (v G * (v P * ρ * v P)).trace = (v (G * P) * ρ).trace := by
      have e1 : v G * (v P * ρ * v P) = (v G * v P * ρ) * v P := by simp only [Matrix.mul_assoc]
      have e2 : v P * (v G * v P * ρ) = v (G * P) * ρ := by
        rw [map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, vcomm P G, Matrix.mul_assoc (v G), PP.2]
      rw [e1, Matrix.trace_mul_comm, e2]
    have h4 : (v (G * P) * ρ).trace.re ≤ (v (G * Pk k) * ρ).trace.re := by
      set R : T := ∏ k' ∈ Finset.univ.erase k, Pk k' with hR
      have hPR : P = Pk k * R := (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
      have Rproj : IsProj (v R) := by
        rw [hR]; exact isProj_map_prod v (Finset.univ.erase k) Pk fun k _ => Pproj k
      have h := htr (G * Pk k) (1 - R) (vmul _ _ Gproj (Pproj _)) (vsub _ Rproj)
      have e : G * Pk k * (1 - R) = G * Pk k - G * P := by rw [hPR]; ring
      rw [e, map_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
      linarith
    have h5 : G * Pk k = ∑ t ∈ (Acc k).filter (fun t => ∀ x ∈ F, t x = true), atom (y k) t := by
      rw [hPk]
      simp only
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ => prod_mul_atom (hy k) F t
    have h6 : ∑ t ∈ (Acc k).filter (fun t => ∀ x ∈ F, t x = true), p k t ≤ 2 * u ^ F.card := by
      refine (Finset.sum_le_sum (g := fun t => 2 * w k t) fun t ht => ?_).trans ?_
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2.2
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (h2 k F)) (by norm_num)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => w0 k t
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩
    rw [h5, psum] at h4
    rw [h3]
    exact h4.trans h6

end Reject

/-! ## Gentle measurement -/

section Gentle

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem re_trace_cross {M ρ P : Matrix m m ℂ} (hM : Mᴴ = M) (hρ : ρᴴ = ρ) (hP : Pᴴ = P) :
    (M * (ρ * P)).trace.re = (M * (P * ρ)).trace.re := by
  have h : (M * (ρ * P))ᴴ = P * ρ * M := by rw [conjTranspose_mul, conjTranspose_mul, hM, hρ, hP]
  have h1 : (M * (P * ρ)).trace = (P * ρ * M).trace := Matrix.trace_mul_comm _ _
  rw [h1, ← h, trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- The Cauchy–Schwarz step: the average of `re tr(M P_c ρ)` is controlled by `tr(M ρ)` and `tr(M Φ)`. -/
theorem sq_sum_cross_le {Ω : Type*} [Fintype Ω] {P : Ω → Matrix m m ℂ} (hP : ∀ c, (P c)ᴴ = P c)
    {ρ M : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    (∑ c, (M * (P c * ρ)).trace.re) ^ 2 ≤
      ((Fintype.card Ω : ℝ) * (M * ρ).trace.re) * ∑ c, (M * (P c * ρ * P c)).trace.re := by
  have key : ∀ x : ℝ, 0 ≤ ((Fintype.card Ω : ℝ) * (M * ρ).trace.re) * (x * x) +
      (-2 * ∑ c, (M * (P c * ρ)).trace.re) * x + ∑ c, (M * (P c * ρ * P c)).trace.re := by
    intro x
    have h1 : ∀ c, 0 ≤ (M * ρ).trace.re * (x * x) - 2 * (M * (P c * ρ)).trace.re * x +
        (M * (P c * ρ * P c)).trace.re := by
      intro c
      have hpsd := hρ.mul_mul_conjTranspose_same ((x : ℂ) • (1 : Matrix m m ℂ) - P c)
      have h := Rqc.re_trace_mul_nonneg hM hpsd
      have hH : ((x : ℂ) • (1 : Matrix m m ℂ) - P c)ᴴ = (x : ℂ) • 1 - P c := by
        rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP, Complex.star_def, Complex.conj_ofReal]
      have e : M * (((x : ℂ) • (1 : Matrix m m ℂ) - P c) * ρ * ((x : ℂ) • 1 - P c)ᴴ) =
          ((x : ℂ) * x) • (M * ρ) - (x : ℂ) • (M * (ρ * P c)) - (x : ℂ) • (M * (P c * ρ)) +
            M * (P c * ρ * P c) := by
        rw [hH]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_sub, smul_smul, Matrix.mul_assoc]
        abel
      rw [e, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, Complex.add_re, Complex.sub_re,
        Complex.sub_re, ← Complex.ofReal_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        re_trace_cross hM.isHermitian.eq hρ.isHermitian.eq (hP c)] at h
      linarith
    have h2 := Finset.sum_nonneg (s := Finset.univ) fun c _ => h1 c
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum] at h2
    linarith
  have h := discrim_le_zero key
  rw [discrim] at h
  nlinarith only [h]

/-- The two-outcome inequality: `s ≤ √(a b) + √((1 - a)(s - b))` forces `(a - b/s)² ≤ 1 - s`. -/
theorem sq_sub_le_of_overlap {a b c₁ c₂ s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hbs : b ≤ s)
    (hs : 0 < s) (h1 : c₁ ^ 2 ≤ a * b) (h2 : c₂ ^ 2 ≤ (1 - a) * (s - b)) (hc : c₁ + c₂ = s) :
    (a - b / s) ^ 2 ≤ 1 - s := by
  set t := b / s with ht
  have htb : b = t * s := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg hb0 hs.le
  have ht1 : t ≤ 1 := (div_le_one hs).2 hbs
  set u := Real.sqrt (a * t) with hu
  set v := Real.sqrt ((1 - a) * (1 - t)) with hv
  have hu2 : u ^ 2 = a * t := Real.sq_sqrt (mul_nonneg ha0 ht0)
  have hv2 : v ^ 2 = (1 - a) * (1 - t) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hrs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hr0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have k1 : c₁ ≤ u * Real.sqrt s := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hu0 hr0.le)
    rw [mul_pow, hu2, hrs]
    rw [htb] at h1; linarith
  have k2 : c₂ ≤ v * Real.sqrt s := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hv0 hr0.le)
    rw [mul_pow, hv2, hrs]
    rw [htb] at h2; linarith
  have k3 : Real.sqrt s ≤ u + v := by
    have : Real.sqrt s * Real.sqrt s ≤ (u + v) * Real.sqrt s := by
      rw [← sq, hrs, add_mul]; linarith
    exact le_of_mul_le_mul_right this hr0
  have k4 : s ≤ (u + v) ^ 2 := by
    rw [← hrs]; exact pow_le_pow_left₀ hr0.le k3 2
  have k5 : 2 * (u * v) ≤ a * (1 - a) + t * (1 - t) := by
    have huv : u * v = Real.sqrt (a * (1 - a)) * Real.sqrt (t * (1 - t)) := by
      rw [hu, hv, ← Real.sqrt_mul (mul_nonneg ha0 ht0), ← Real.sqrt_mul (mul_nonneg ha0 (by linarith))]
      congr 1; ring
    have e1 := Real.sq_sqrt (mul_nonneg ha0 (show (0 : ℝ) ≤ 1 - a by linarith))
    have e2 := Real.sq_sqrt (mul_nonneg ht0 (show (0 : ℝ) ≤ 1 - t by linarith))
    rw [huv]
    nlinarith only [e1, e2, sq_nonneg (Real.sqrt (a * (1 - a)) - Real.sqrt (t * (1 - t)))]
  nlinarith only [k4, k5, hu2, hv2]

/-- **Gentle measurement for an average of projections.** `P_c` projections, `ρ` a state, `s` the average acceptance
probability, `σ = s⁻¹ avg_c P_c ρ P_c`. Then `|tr(M ρ) - tr(M σ)| ≤ √(1 - s)` for every effect `M`. -/
theorem gentle_average {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → Matrix m m ℂ} (hP : ∀ c, IsProj (P c))
    {ρ M : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {s : ℝ} (hs : 0 < s) (hsdef : s = (Fintype.card Ω : ℝ)⁻¹ * ∑ c, (P c * ρ).trace.re) :
    |(M * ρ).trace.re -
        (M * (s⁻¹ • (Fintype.card Ω : ℝ)⁻¹ • ∑ c, P c * ρ * P c)).trace.re| ≤ Real.sqrt (1 - s) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card Ω : ℝ) with hNdef
  have htrP : ∀ c, (P c * ρ * P c).trace = (P c * ρ).trace := fun c => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hP c).2]
  set B := ∑ c, (M * (P c * ρ * P c)).trace.re with hB
  set B' := ∑ c, ((1 - M) * (P c * ρ * P c)).trace.re with hB'
  have hpsd : ∀ c, (P c * ρ * P c).PosSemidef := fun c => by
    have h := hρ.mul_mul_conjTranspose_same (P c)
    rwa [(hP c).1] at h
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun c _ => Rqc.re_trace_mul_nonneg hM (hpsd c)
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun c _ => Rqc.re_trace_mul_nonneg hM1 (hpsd c)
  have hsum : B + B' = N * s := by
    rw [hsdef, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, hB, hB', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htrP]
    ring
  set C := ∑ c, (M * (P c * ρ)).trace.re with hC
  set C' := ∑ c, ((1 - M) * (P c * ρ)).trace.re with hC'
  have hCC : C + C' = N * s := by
    rw [hsdef, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, hC, hC', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    ring
  have h1 := sq_sum_cross_le (fun c => (hP c).1) hρ hM
  have h2 := sq_sum_cross_le (fun c => (hP c).1) hρ hM1
  rw [← hC, ← hB] at h1
  rw [← hC', ← hB'] at h2
  set a := (M * ρ).trace.re with ha
  have ha' : ((1 - M) * ρ).trace.re = 1 - a := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr]
  rw [ha'] at h2
  have ha0 : 0 ≤ a := Rqc.re_trace_mul_nonneg hM hρ
  have ha1 : a ≤ 1 := by
    have := Rqc.re_trace_mul_nonneg hM1 hρ
    rw [ha'] at this; linarith
  have key := sq_sub_le_of_overlap (a := a) (b := N⁻¹ * B) (c₁ := N⁻¹ * C) (c₂ := N⁻¹ * C') (s := s) ha0 ha1
    (mul_nonneg (inv_nonneg.2 hN.le) hB0) (by
      rw [inv_mul_le_iff₀ hN]; linarith) hs
    (by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg N⁻¹)
      have e : N⁻¹ ^ 2 * (N * a * B) = a * (N⁻¹ * B) := by field_simp
      rw [mul_pow]; linarith)
    (by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg N⁻¹)
      have e : N⁻¹ ^ 2 * (N * (1 - a) * B') = (1 - a) * (s - N⁻¹ * B) := by
        have : B' = N * s - B := by linarith
        rw [this]; field_simp
      rw [mul_pow]; linarith)
    (by rw [← mul_add, hCC, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul])
  have e : (M * (s⁻¹ • N⁻¹ • ∑ c, P c * ρ * P c)).trace.re = N⁻¹ * B / s := by
    rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, Matrix.mul_sum,
      trace_sum, Complex.re_sum, smul_eq_mul, smul_eq_mul, ← hB, div_eq_inv_mul]
  rw [e]
  exact Real.abs_le_sqrt key

end Gentle

end StrongKDesign.SweepColour

end
