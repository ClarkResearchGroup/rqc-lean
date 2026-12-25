import RqcLean.Entropy.Basic
import RqcLean.Matrix.HSNorm
import RqcLean.Matrix.Basic
import RqcLean.Matrix.Factorization

/-!
# From a Hilbert–Schmidt bound to a total-variation bound

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, package 4. A difference of channels `D` on a system `X` with a
reference `β` is tested with POVMs on states. If `D` is *natural in the reference* (it is `D_X ⊗ id`: for every
`V : C^X → C^β`, `D₁ ((1 ⊗ V) Z (1 ⊗ V)ᴴ) = (1 ⊗ V) (D₂ Z) (1 ⊗ V)ᴴ`, `D₂` the same map with reference `X`),
traceless, and contracts the Hilbert–Schmidt norm by `ε` with reference `X`, then for every state `ρ` and POVM `M`

  `½ Σ_o |re tr(M_o D₁ ρ)| ≤ √N · N · ε`,  `N = |X|`.

Proof: write `ρ = Cᴴ C` and `ρ = Σ_κ (1 ⊗ V_κ) Ω (1 ⊗ V_κ)ᴴ` with `Ω = |Φ⟩⟨Φ|`, `Φ = Σ_a e_a ⊗ e_a` (unnormalised),
`(V_κ)_{r a} = conj C_{κ, (a, r)}`. By naturality `D₁ ρ = Σ_κ (1 ⊗ V_κ) Y (1 ⊗ V_κ)ᴴ`, `Y = D₂ Ω`, so
`re tr(M_o D₁ ρ) = re tr(N_o Y)` with `N_o = Σ_κ (1 ⊗ V_κ)ᴴ M_o (1 ⊗ V_κ) ⪰ 0` and
`Σ_o N_o = S = 1 ⊗ G`, `G = Σ_κ V_κᴴ V_κ ⪰ 0`, `tr G = tr ρ = 1`. The outcomes sum to `re tr(D₁ ρ) = 0`, so
`½ Σ_o |x_o| = re tr(P Y)` with `P` the sum of `N_o` over the outcomes with `x_o ≥ 0`, `0 ⪯ P ⪯ S`. Then
`re tr(P Y) ≤ ‖P‖₂ ‖Y‖₂ ≤ ‖S‖₂ ‖Y‖₂`, `‖S‖₂² = N ‖G‖₂² ≤ N (tr G)² = N` and `‖Y‖₂ ≤ ε ‖Ω‖₂ = ε N`.

## Main results

* **`tv_le_of_natural`**: the bound above.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

variable {X β : Type*} [Fintype X] [DecidableEq X] [Fintype β] [DecidableEq β]

omit [DecidableEq X] in
/-- Cauchy–Schwarz for Gram matrices. -/
theorem gram_hs_le {S : Type*} [Fintype S] (u : X → S → ℂ) :
    ∑ i, ∑ j, ‖∑ s, star (u j s) * u i s‖ ^ 2 ≤ (∑ a, ∑ s, ‖u a s‖ ^ 2) ^ 2 := by
  have key : ∀ i j, ‖∑ s, star (u j s) * u i s‖ ^ 2 ≤ (∑ s, ‖u j s‖ ^ 2) * ∑ s, ‖u i s‖ ^ 2 := by
    intro i j
    have h1 : ‖∑ s, star (u j s) * u i s‖ ≤ ∑ s, ‖u j s‖ * ‖u i s‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul, norm_star]
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => ‖u j s‖) (fun s => ‖u i s‖)
    have h3 := h1.trans h2
    calc ‖∑ s, star (u j s) * u i s‖ ^ 2 ≤ (√(∑ s, ‖u j s‖ ^ 2) * √(∑ s, ‖u i s‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ i, ∑ j, ‖∑ s, star (u j s) * u i s‖ ^ 2
      ≤ ∑ i, ∑ j, (∑ s, ‖u j s‖ ^ 2) * ∑ s, ‖u i s‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = _ := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_comm]

theorem hsN_one_kron (G : Matrix X X ℂ) :
    hsN ((1 : Matrix X X ℂ) ⊗ₖ G) = Fintype.card X * hsN G := by
  rw [hsN_eq_sum, hsN_eq_sum]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp

theorem hsN_le_of_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : (Q - P).PosSemidef) : hsN P ≤ hsN Q := by
  have hn : ∀ A : Matrix ι ι ℂ, A.PosSemidef → hsN A = (A * A).trace.re := by
    intro A hA; rw [hsN, hA.isHermitian.eq]
  have h1 := Rqc.re_trace_mul_nonneg hP hPQ
  have h2 := Rqc.re_trace_mul_nonneg hQ hPQ
  have hc : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm _ _
  rw [hn P hP, hn Q hQ]
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1 h2
  rw [hc] at h1
  linarith

/-- The unnormalised maximally entangled projector `|Φ⟩⟨Φ|`, `Φ = Σ_a e_a ⊗ e_a`. -/
def phiMat (X : Type*) [Fintype X] [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

theorem hsN_phiMat : hsN (phiMat X) = (Fintype.card X : ℝ) ^ 2 := by
  have h : ∀ i j : X × X, ‖phiMat X j i‖ ^ 2 =
      (if i.1 = i.2 then (1 : ℝ) else 0) * (if j.1 = j.2 then 1 else 0) := by
    intro i j
    simp only [phiMat, Matrix.of_apply]
    split_ifs <;> simp_all
  have h2 : ∑ i : X × X, (if i.1 = i.2 then (1 : ℝ) else 0) = Fintype.card X := by
    rw [Fintype.sum_prod_type]
    simp
  rw [hsN_eq_sum]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, h2, sq]

/-- The matrix `V_κ` with `(V_κ)_{r a} = conj C_{κ,(a,r)}`. -/
def gramV (C : Matrix (X × β) (X × β) ℂ) (κ : X × β) : Matrix β X ℂ :=
  Matrix.of fun r a => star (C κ (a, r))

omit [DecidableEq β] in
theorem sum_kron_phi (C : Matrix (X × β) (X × β) ℂ) :
    ∑ κ, ((1 : Matrix X X ℂ) ⊗ₖ gramV C κ) * phiMat X * ((1 : Matrix X X ℂ) ⊗ₖ gramV C κ)ᴴ = Cᴴ * C := by
  ext ⟨a, r⟩ ⟨a', r'⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, phiMat, gramV, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, ite_and, Finset.sum_ite_eq,
    apply_ite (starRingEnd ℂ)]

omit [DecidableEq X] [DecidableEq β] in
theorem gram_hsN_le (C : Matrix (X × β) (X × β) ℂ) :
    hsN (∑ κ, (gramV C κ)ᴴ * gramV C κ) ≤ hsN C ^ 2 := by
  set u : X → (X × β) × β → ℂ := fun a s => star (C s.1 (a, s.2)) with hu
  have hG : ∀ i j, (∑ κ, (gramV C κ)ᴴ * gramV C κ) j i = ∑ s, star (u j s) * u i s := by
    intro i j
    simp [Matrix.sum_apply, Matrix.mul_apply, gramV, hu, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply]
  have hC : hsN C = ∑ a, ∑ s, ‖u a s‖ ^ 2 := by
    rw [hsN_eq_sum]
    simp only [hu, norm_star, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
  rw [hC, hsN_eq_sum]
  simp only [hG]
  exact gram_hs_le u

omit [Fintype X] in
theorem sum_kron_one_right {K : Type*} [Fintype K] (A : K → Matrix X X ℂ) :
    ∑ κ, (1 : Matrix X X ℂ) ⊗ₖ A κ = (1 : Matrix X X ℂ) ⊗ₖ ∑ κ, A κ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- **Hilbert–Schmidt to total variation for a map natural in the reference.** -/
theorem tv_le_of_natural (D₁ : Matrix (X × β) (X × β) ℂ →ₗ[ℂ] Matrix (X × β) (X × β) ℂ)
    (D₂ : Matrix (X × X) (X × X) ℂ →ₗ[ℂ] Matrix (X × X) (X × X) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hnat : ∀ (V : Matrix β X ℂ) (Z : Matrix (X × X) (X × X) ℂ),
      D₁ (((1 : Matrix X X ℂ) ⊗ₖ V) * Z * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) =
        ((1 : Matrix X X ℂ) ⊗ₖ V) * D₂ Z * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ)
    (hhs : ∀ Z, hsN (D₂ Z) ≤ ε ^ 2 * hsN Z) (htr : ∀ Z, (D₁ Z).trace = 0)
    {ρ : Matrix (X × β) (X × β) ℂ} (hρ : ρ ∈ Rqc.stateSet (X × β))
    (Ω : Type) [Fintype Ω] (M : Ω → Matrix (X × β) (X × β) ℂ) (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    (1 / 2 : ℝ) * ∑ o, |(M o * D₁ ρ).trace.re| ≤
      Real.sqrt (Fintype.card X) * Fintype.card X * ε := by
  classical
  obtain ⟨hρpsd, hρtr⟩ := hρ
  obtain ⟨C, hC⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hρpsd
  set Ψ : X × β → Matrix (X × β) (X × X) ℂ := fun κ => (1 : Matrix X X ℂ) ⊗ₖ gramV C κ with hΨ
  set Y := D₂ (phiMat X) with hY
  have hD : D₁ ρ = ∑ κ, Ψ κ * Y * (Ψ κ)ᴴ := by
    have hdec : ρ = ∑ κ, Ψ κ * phiMat X * (Ψ κ)ᴴ := by rw [hC]; exact (sum_kron_phi C).symm
    rw [hdec, map_sum]
    exact Finset.sum_congr rfl fun κ _ => hnat _ _
  set N : Ω → Matrix (X × X) (X × X) ℂ := fun o => ∑ κ, (Ψ κ)ᴴ * M o * Ψ κ with hN
  have hx : ∀ o, (M o * D₁ ρ).trace = (N o * Y).trace := by
    intro o
    rw [hD, hN]
    simp only [Finset.mul_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [show M o * (Ψ κ * Y * (Ψ κ)ᴴ) = (M o * Ψ κ * Y) * (Ψ κ)ᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hNpsd : ∀ o, (N o).PosSemidef := fun o =>
    Matrix.posSemidef_sum _ fun κ _ => (hM o).conjTranspose_mul_mul_same (Ψ κ)
  set G : Matrix X X ℂ := ∑ κ, (gramV C κ)ᴴ * gramV C κ with hG
  have hS : ∑ o, N o = (1 : Matrix X X ℂ) ⊗ₖ G := by
    have h1 : ∑ o, N o = ∑ κ, (Ψ κ)ᴴ * Ψ κ := by
      simp only [hN]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    rw [h1, hG, ← sum_kron_one_right]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [hΨ, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hCn : hsN C = 1 := by rw [hsN, ← hC]; exact hρtr
  have hSN : hsN (∑ o, N o) ≤ Fintype.card X := by
    rw [hS, hsN_one_kron]
    have := gram_hsN_le C
    rw [hCn] at this
    have h0 : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
    nlinarith
  set x : Ω → ℝ := fun o => (M o * D₁ ρ).trace.re with hxdef
  have hxN : ∀ o, x o = (N o * Y).trace.re := fun o => by simp only [hxdef, hx]
  have hsumx : ∑ o, x o = 0 := by
    simp only [hxdef]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul, htr, Complex.zero_re]
  set pos := Finset.univ.filter fun o => 0 ≤ x o with hpos
  set neg := Finset.univ.filter fun o => ¬ 0 ≤ x o with hneg
  have hsplit : ∑ o ∈ pos, x o + ∑ o ∈ neg, x o = 0 := by
    rw [hpos, hneg, Finset.sum_filter_add_sum_filter_not]; exact hsumx
  have habs : ∑ o, |x o| = 2 * ∑ o ∈ pos, x o := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ x o)]
    have h1 : ∑ o ∈ pos, |x o| = ∑ o ∈ pos, x o :=
      Finset.sum_congr rfl fun o ho => abs_of_nonneg (Finset.mem_filter.1 ho).2
    have h2 : ∑ o ∈ neg, |x o| = -∑ o ∈ neg, x o := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun o ho => abs_of_neg (not_le.1 (Finset.mem_filter.1 ho).2)
    rw [hpos, hneg] at *
    linarith
  set P := ∑ o ∈ pos, N o with hP
  have hPpsd : P.PosSemidef := Matrix.posSemidef_sum _ fun o _ => hNpsd o
  have hSpsd : (∑ o, N o).PosSemidef := Matrix.posSemidef_sum _ fun o _ => hNpsd o
  have hSP : (∑ o, N o) - P = ∑ o ∈ neg, N o := by
    rw [hP, hneg, hpos, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ x o)]
    abel
  have hSPpsd : ((∑ o, N o) - P).PosSemidef := by
    rw [hSP]; exact Matrix.posSemidef_sum _ fun o _ => hNpsd o
  have hPS : hsNorm P ≤ Real.sqrt (Fintype.card X) :=
    Real.sqrt_le_sqrt ((hsN_le_of_sub hPpsd hSpsd hSPpsd).trans hSN)
  have hYn : hsNorm Y ≤ ε * Fintype.card X := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hε (Nat.cast_nonneg _), ?_⟩
    have := hhs (phiMat X)
    rw [hsN_phiMat] at this
    nlinarith
  have hpx : ∑ o ∈ pos, x o = (P * Y).trace.re := by
    simp only [hP, Finset.sum_mul, trace_sum, Complex.re_sum, hxN]
  have hcs : ∑ o ∈ pos, x o ≤ hsNorm P * hsNorm Y := by
    rw [hpx]
    have := abs_re_trace_le P Y
    rw [hPpsd.isHermitian.eq] at this
    exact (le_abs_self _).trans this
  have h0 : 0 ≤ hsNorm Y := hsNorm_nonneg _
  change (1 / 2 : ℝ) * ∑ o, |x o| ≤ _
  rw [habs]
  calc (1 / 2 : ℝ) * (2 * ∑ o ∈ pos, x o) = ∑ o ∈ pos, x o := by ring
    _ ≤ hsNorm P * hsNorm Y := hcs
    _ ≤ Real.sqrt (Fintype.card X) * (ε * Fintype.card X) :=
        mul_le_mul hPS hYn h0 (Real.sqrt_nonneg _)
    _ = _ := by ring

end StrongKDesign
