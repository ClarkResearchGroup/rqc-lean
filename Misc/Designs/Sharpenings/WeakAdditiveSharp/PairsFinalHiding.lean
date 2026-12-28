import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsDefs

/-!
# The identity on a small random set of sites is hidden

`Z` is a random set of at most `n/4` sites, and `U` is the identity on `Z` and Haar on the other sites. Two queries to `U`,
adaptive or not, cannot tell it from a Haar unitary on all sites.

## Main results

* `val x E J`: the value of the effect `E` as a linear function of the Choi matrix `J` of the two-copy channel, and
  `val_sq_le`: the Cauchy-Schwarz inequality `(val x E J)² ≤ q^(2n) val x 1 (J²)` for Hermitian `J`.
* `extId s J`: the Choi matrix `J` on the sites `s`, extended by the identity on the other sites.
* `offMat q Z`: an explicit matrix close to the Choi matrix of the unitary above, and the product formula `offMat_mul`:
  `offMat Z * offMat Z' = 2 q^(4 |Z ∩ Z'| - 2n) offMat (Z ∪ Z')`.
* `offMat_eq`: `offMat q Z` is the extension of a measure-and-prepare matrix `mp Xchoi (w₀ q)` on the other sites.
* **`identityHiding : IdentityHiding`**.

## Proof

By Cauchy-Schwarz, the square of the averaged difference is at most the value of the effect `1` at the square of the averaged
difference of the matrices `offMat`. By the product formula it is the mean of `2 (q^(4 |Z ∩ Z'|) - 1)` over two independent
copies `Z, Z'` of the set, up to small errors.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

open private qCoeff_Xchoi from Designs.TwoCopies.Criteria.SameKernel

variable {n N q : ℕ}

/-- The index of the Choi matrices: the outputs of the two copies, and their inputs. -/
abbrev KIdx (n q : ℕ) := (Reg n q × Reg n q) × (Reg n q × Reg n q)

/-! ## Indicators -/

private theorem ind_mul {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : R ↔ P ∧ Q) :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if R then 1 else 0 := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (h.2 ⟨hP, hQ⟩), mul_one]
    · rw [ite_eq_right hQ, ite_eq_right fun hR : R => hQ (h.1 hR).2, mul_zero]
  · rw [ite_eq_right hP, ite_eq_right fun hR : R => hP (h.1 hR).1, zero_mul]

private theorem of_ind_ne_zero {P : Prop} [Decidable P] (h : (if P then (1 : ℂ) else 0) ≠ 0) : P := by
  by_contra hP
  exact h (ite_eq_right hP)

/-! ## The value of an effect as a function of the Choi matrix -/

section Value

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The value of the effect `E` in the experiment `x` with two queries `U`, as a function of the Choi matrix. -/
def val (x : Experiment n q α) (E : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    Matrix (KIdx n q) (KIdx n q) ℂ →ₗ[ℝ] ℝ where
  toFun J := (E * outMap (Nfam x.V) x.ρ true (kap (n := n) (q := q) Query.fwd Query.fwd) J).trace.re
  map_add' u v := by simp only [map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c u := by
    simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, RingHom.id_apply]

theorem val_nonneg (x : Experiment n q α) {E : Matrix (Reg n q × α) (Reg n q × α) ℂ} (hE : E.PosSemidef)
    {J : Matrix (KIdx n q) (KIdx n q) ℂ} (hJ : J.PosSemidef) : 0 ≤ val x E J :=
  re_trace_mul_nonneg hE
    (outMap_posSemidef (Nfam x.V) x.ρ_psd true (kap (n := n) (q := q) Query.fwd Query.fwd) hJ)

theorem val_le_one (x : Experiment n q α) {J : Matrix (KIdx n q) (KIdx n q) ℂ} (hJ : J.PosSemidef) :
    val x x.E J ≤ val x 1 J := by
  have h := val_nonneg x x.E_le_one hJ
  have e : val x (1 - x.E) J = val x 1 J - val x x.E J := by
    change (_ : Matrix (Reg n q × α) (Reg n q × α) ℂ).trace.re = _ - _
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rfl
  rw [e] at h
  exact sub_nonneg.1 h

/-- The averaged acceptance probability is the value of the Choi matrix. -/
theorem integral_accept_eq_val {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (x : Experiment n q α)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    ∫ g, accept Query.fwd Query.fwd x (Ψ g) ∂μ =
      val x x.E (choi2 (n := n) (q := q) fun F => ∫ g, F (Ψ g) ∂μ) := by
  have h1 := integral_re_trace_mul μ x.E (fun g => output Query.fwd Query.fwd x (Ψ g)) fun i j =>
    Rqc.integrable_of_continuous μ (continuous_output_entry Query.fwd Query.fwd x hΨ i j)
  have h2 := avg_output μ Query.fwd Query.fwd rfl x hΨ
  exact h1.trans (congrArg (fun M => (x.E * M).trace.re) h2)

/-! ## Measure-and-prepare matrices at `Xchoi` -/

/-- The index with the two copies exchanged. -/
def exchK (b : KIdx n q) : KIdx n q := ((b.1.2, b.1.1), (b.2.2, b.2.1))

private theorem mp_Xchoi_apply (hq : 2 ≤ q) (c : Config n → Config n → ℝ) (a b : KIdx n q) :
    mp (Xchoi (n := n) (q := q)) (fun σ τ => c σ τ * piWeight (q : ℝ) τ) a b =
      ((q : ℂ) ^ (2 * n))⁻¹ * ∑ τ, ∑ σ, (c σ τ : ℂ) * Qop (q := q) τ (dblEquiv b.2) (dblEquiv a.2) *
        Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have e : ∀ c p d A B : ℂ, p ≠ 0 → c * p * (A / (d * p)) * B = d⁻¹ * (c * A * B) := by
    intro c p d A B hp
    calc c * p * (A / (d * p)) * B = d⁻¹ * (c * A * B) * (p * p⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
          ring
      _ = d⁻¹ * (c * A * B) := by rw [mul_inv_cancel₀ hp, mul_one]
  simp only [mp, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (piWeight (q : ℝ) τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (piWeight_pos hq' τ).ne'
  rw [qCoeff_Xchoi, Qop_trace, Complex.ofReal_mul]
  exact e _ _ _ _ _ h1

private theorem sum_split {ι : Type*} [Fintype ι] (A B p : ι → ℂ) (d e : ℂ) :
    ∑ τ, ∑ σ, (d + e * (p σ * p τ)) * A τ * B σ =
      d * ((∑ τ, A τ) * ∑ σ, B σ) + e * ((∑ τ, p τ * A τ) * ∑ σ, p σ * B σ) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem sum_Qop_apply (f g : W n q) :
    ∑ x : Config n, Qop (q := q) x f g = if f = g then 1 else 0 := by
  have h := congrFun (congrFun (sum_Qop (n := n) (q := q)) f) g
  rw [Matrix.sum_apply] at h
  exact h.trans Matrix.one_apply

private theorem sum_parity_Qop_apply (f g : W n q) :
    ∑ x : Config n, (parity x : ℂ) * Qop (q := q) x f g =
      if ∀ v, (f v).1 = (g v).2 ∧ (f v).2 = (g v).1 then 1 else 0 := by
  have h := congrFun (congrFun (sum_parity_Qop (n := n) (q := q)) f) g
  rw [Matrix.sum_apply] at h
  have h' : ∑ x : Config n, (parity x : ℂ) * Qop (q := q) x f g =
      ∏ v, (if (f v).1 = (g v).2 ∧ (f v).2 = (g v).1 then (1 : ℂ) else 0) := h
  rw [h']
  by_cases hP : ∀ v, (f v).1 = (g v).2 ∧ (f v).2 = (g v).1
  · rw [ite_eq_left hP]
    exact Finset.prod_eq_one fun v _ => ite_eq_left (hP v)
  · rw [ite_eq_right hP]
    obtain ⟨v, hv⟩ := not_forall.1 hP
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

/-- The matrices with weights `(d + e χ(σ) χ(τ)) π(τ)`. -/
theorem mp_Xchoi_affine (hq : 2 ≤ q) (d e : ℝ) (a b : KIdx n q) :
    mp (Xchoi (n := n) (q := q)) (fun σ τ => (d + e * (parity σ * parity τ)) * piWeight (q : ℝ) τ) a b =
      ((q : ℂ) ^ (2 * n))⁻¹ * ((d : ℂ) * (if a = b then 1 else 0) + (e : ℂ) * (if a = exchK b then 1 else 0)) := by
  refine (mp_Xchoi_apply hq (fun σ τ => d + e * (parity σ * parity τ)) a b).trans ?_
  have h1 : ∑ τ : Config n, ∑ σ : Config n, ((d : ℂ) + (e : ℂ) * ((parity σ : ℂ) * (parity τ : ℂ))) *
        Qop (q := q) τ (dblEquiv b.2) (dblEquiv a.2) * Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1) =
      (d : ℂ) * ((∑ τ : Config n, Qop (q := q) τ (dblEquiv b.2) (dblEquiv a.2)) *
        ∑ σ : Config n, Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)) +
      (e : ℂ) * ((∑ τ : Config n, (parity τ : ℂ) * Qop (q := q) τ (dblEquiv b.2) (dblEquiv a.2)) *
        ∑ σ : Config n, (parity σ : ℂ) * Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)) :=
    sum_split (fun τ : Config n => Qop (q := q) τ (dblEquiv b.2) (dblEquiv a.2))
      (fun σ : Config n => Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)) (fun σ => (parity σ : ℂ)) (d : ℂ) (e : ℂ)
  have e1 : (if dblEquiv b.2 = dblEquiv a.2 then (1 : ℂ) else 0) *
      (if dblEquiv a.1 = dblEquiv b.1 then 1 else 0) = if a = b then 1 else 0 :=
    ind_mul ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h =>
      Prod.ext (dblEquiv.injective h.2) (dblEquiv.injective h.1).symm⟩
  have e2 : (if ∀ v, ((dblEquiv b.2 : W n q) v).1 = ((dblEquiv a.2 : W n q) v).2 ∧
        ((dblEquiv b.2 : W n q) v).2 = ((dblEquiv a.2 : W n q) v).1 then (1 : ℂ) else 0) *
      (if ∀ v, ((dblEquiv a.1 : W n q) v).1 = ((dblEquiv b.1 : W n q) v).2 ∧
        ((dblEquiv a.1 : W n q) v).2 = ((dblEquiv b.1 : W n q) v).1 then 1 else 0) =
      if a = exchK b then 1 else 0 := by
    refine ind_mul ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact ⟨fun v => ⟨rfl, rfl⟩, fun v => ⟨rfl, rfl⟩⟩
    · exact Prod.ext (Prod.ext (funext fun v => (h.2 v).1) (funext fun v => (h.2 v).2))
        (Prod.ext (funext fun v => (h.1 v).2.symm) (funext fun v => (h.1 v).1.symm))
  rw [sum_Qop_apply, sum_Qop_apply, sum_parity_Qop_apply, sum_parity_Qop_apply, e1, e2] at h1
  rw [← h1]
  refine congrArg (fun z => ((q : ℂ) ^ (2 * n))⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Complex.ofReal_add, Complex.ofReal_mul]

/-- The value of the effect `1` at the identity matrix. -/
theorem val_one_one_le (hn : 2 ≤ n) (hq : 2 ≤ q) (x : Experiment n q α) :
    val x 1 (1 : Matrix (KIdx n q) (KIdx n q) ℂ) ≤ (q : ℝ) ^ (2 * n) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : mp (Xchoi (n := n) (q := q)) (fun σ τ =>
      ((q : ℝ) ^ (2 * n) + 0 * (parity σ * parity τ)) * piWeight (q : ℝ) τ) =
      (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
    ext a b
    rw [mp_Xchoi_affine hq, Matrix.one_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]
  have h := kernelVal_one_le_cols hn hq Query.fwd Query.fwd rfl (fun _ => rfl) x
    (fun σ τ => ((q : ℝ) ^ (2 * n) + 0 * (parity σ * parity τ)) * piWeight (q : ℝ) τ) (F := (q : ℝ) ^ (2 * n))
    fun τ => by
      have hq1 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      refine le_of_eq ?_
      simp only [zero_mul, add_zero]
      rw [← Finset.sum_mul, SLab.sum_piWeight (q : ℝ) hq1, one_mul]
  have h' : val x 1 (mp (Xchoi (n := n) (q := q)) (fun σ τ =>
      ((q : ℝ) ^ (2 * n) + 0 * (parity σ * parity τ)) * piWeight (q : ℝ) τ)) ≤ (q : ℝ) ^ (2 * n) := h
  rwa [e] at h'

/-! ## Cauchy-Schwarz -/

/-- **The Cauchy-Schwarz inequality** for the value of an effect at a Hermitian matrix. -/
theorem val_sq_le (hn : 2 ≤ n) (hq : 2 ≤ q) (x : Experiment n q α) {J : Matrix (KIdx n q) (KIdx n q) ℂ}
    (hJ : Jᴴ = J) : val x x.E J ^ 2 ≤ (q : ℝ) ^ (2 * n) * val x 1 (J * J) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hD : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq0 _
  have hJJ : (J * J).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self J
    rwa [hJ] at h
  have h1 : ∀ s : ℝ, 0 ≤ val x x.E (J * J) - 2 * s * val x x.E J + s * s * val x x.E 1 := by
    intro s
    have hc : (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ))ᴴ = J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hJ, star_trivial]
    have h := Matrix.posSemidef_conjTranspose_mul_self (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ))
    rw [hc] at h
    have e : (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ)) * (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ)) =
        J * J - (2 * s) • J + (s * s) • (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_sub, smul_smul]
      rw [two_mul, add_smul]
      abel
    rw [e] at h
    have h2 := val_nonneg x x.E_psd h
    rwa [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have h2 : val x x.E 1 ≤ (q : ℝ) ^ (2 * n) := (val_le_one x Matrix.PosSemidef.one).trans (val_one_one_le hn hq x)
  have h3 := val_le_one x hJJ
  have h4 := h1 (val x x.E J / (q : ℝ) ^ (2 * n))
  generalize val x x.E J = v at h4 ⊢
  generalize val x x.E 1 = v₁ at h2 h4
  generalize val x x.E (J * J) = w at h3 h4
  generalize val x 1 (J * J) = w' at h3 ⊢
  generalize (q : ℝ) ^ (2 * n) = D at hD h2 h4 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = v / D := ⟨_, rfl⟩
  have hsD : s * D = v := by rw [hs, div_mul_cancel₀ _ hD.ne']
  rw [← hs] at h4
  have h5 : s * s * v₁ ≤ s * s * D := mul_le_mul_of_nonneg_left h2 (mul_self_nonneg s)
  have h6 : 0 ≤ w' - s * v := by
    have h7 : s * s * D = s * v := by rw [mul_assoc, hsD]
    linarith only [h3, h4, h5, h7]
  have h8 := mul_nonneg hD.le h6
  have h9 : D * (w' - s * v) = D * w' - v ^ 2 := by
    rw [← hsD]
    ring
  rw [h9] at h8
  exact sub_nonneg.1 h8

end Value

/-! ## Site matrices and their products -/

/-- The index of the Choi matrices at one site: the two outputs, and the two inputs. -/
abbrev SV (q : ℕ) := (Fin q × Fin q) × (Fin q × Fin q)

/-- The index of the Choi matrices, site by site. -/
def siteK : KIdx n q ≃ (Fin n → SV q) where
  toFun k v := ((k.1.1 v, k.1.2 v), (k.2.1 v, k.2.2 v))
  invFun f := ((fun v => (f v).1.1, fun v => (f v).1.2), (fun v => (f v).2.1, fun v => (f v).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Choi matrix of the identity at one site. -/
def jS (q : ℕ) : Matrix (SV q) (SV q) ℂ := Matrix.of fun t u => if t.1 = t.2 ∧ u.1 = u.2 then 1 else 0

/-- The exchange of the two copies at one site. -/
def exchV (t : SV q) : SV q := (t.1.swap, t.2.swap)

/-- The matrix of `exchV`. -/
def sS (q : ℕ) : Matrix (SV q) (SV q) ℂ := Matrix.of fun t u => if t = exchV u then 1 else 0

private theorem exchV_exchV (t : SV q) : exchV (exchV t) = t := rfl

private theorem jS_apply (t u : SV q) : jS q t u = if t.1 = t.2 ∧ u.1 = u.2 then 1 else 0 := rfl

private theorem sS_apply (t u : SV q) : sS q t u = if t = exchV u then 1 else 0 := rfl

private theorem jS_conj : (jS q)ᴴ = jS q := by
  ext t u
  rw [Matrix.conjTranspose_apply, jS_apply, jS_apply, apply_ite star, star_one, star_zero]
  exact if_congr and_comm rfl rfl

private theorem sS_conj : (sS q)ᴴ = sS q := by
  ext t u
  rw [Matrix.conjTranspose_apply, sS_apply, sS_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, exchV_exchV]
  · rw [h, exchV_exchV]

private theorem jS_mul_jS : jS q * jS q = ((q : ℝ) ^ 2) • jS q := by
  ext t u
  have h : ∀ w : SV q, jS q t w * jS q w u = (if w.1 = w.2 then (1 : ℂ) else 0) * jS q t u := by
    intro w
    rw [jS_apply, jS_apply, jS_apply]
    by_cases hw : w.1 = w.2
    · rw [ite_eq_left hw, one_mul]
      exact ind_mul ⟨fun h => ⟨⟨h.1, hw⟩, ⟨hw, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
    · rw [ite_eq_right hw, zero_mul, ite_eq_right fun h : t.1 = t.2 ∧ w.1 = w.2 => hw h.2, zero_mul]
  have h2 : ∑ w : SV q, (if w.1 = w.2 then (1 : ℂ) else 0) = (q : ℂ) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun w _ => h w, ← Finset.sum_mul, h2]
  change (q : ℂ) ^ 2 * jS q t u = ((q : ℝ) ^ 2) • jS q t u
  rw [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]

private theorem mul_sS_apply (M : Matrix (SV q) (SV q) ℂ) (t u : SV q) : (M * sS q) t u = M t (exchV u) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (exchV u)]
  · rw [sS_apply, ite_eq_left (rfl : exchV u = exchV u), mul_one]
  · intro w _ hw
    rw [sS_apply, ite_eq_right hw, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem jS_mul_sS : jS q * sS q = jS q := by
  ext t u
  rw [mul_sS_apply, jS_apply, jS_apply]
  exact if_congr (and_congr_right fun _ => Prod.swap_injective.eq_iff (a := u.1) (b := u.2)) rfl rfl

private theorem sS_mul_jS : sS q * jS q = jS q := by
  have h := congrArg Matrix.conjTranspose (jS_mul_sS (q := q))
  rwa [Matrix.conjTranspose_mul, jS_conj, sS_conj] at h

private theorem sS_mul_sS : sS q * sS q = 1 := by
  ext t u
  rw [mul_sS_apply, sS_apply, exchV_exchV, Matrix.one_apply]

/-- The product over the sites of site matrices. -/
def prodK (X : Fin n → Matrix (SV q) (SV q) ℂ) : Matrix (KIdx n q) (KIdx n q) ℂ :=
  Matrix.of fun k l => ∏ v, X v (siteK k v) (siteK l v)

private theorem prodK_mul (X Y : Fin n → Matrix (SV q) (SV q) ℂ) :
    prodK X * prodK Y = prodK fun v => X v * Y v := by
  ext k l
  have h1 := Equiv.sum_comp (siteK (n := n) (q := q)).symm fun m =>
    (∏ v, X v (siteK k v) (siteK m v)) * ∏ v, Y v (siteK m v) (siteK l v)
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (SV q)))
    (fun v w => X v (siteK k v) w * Y v w (siteK l v))
  rw [Fintype.piFinset_univ] at h2
  rw [Matrix.mul_apply]
  change ∑ m, (∏ v, X v (siteK k v) (siteK m v)) * (∏ v, Y v (siteK m v) (siteK l v)) =
    ∏ v, ∑ w, X v (siteK k v) w * Y v w (siteK l v)
  rw [← h1, h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]

private theorem prodK_smul (c : Fin n → ℝ) (X : Fin n → Matrix (SV q) (SV q) ℂ) :
    prodK (fun v => c v • X v) = (∏ v, c v) • prodK X := by
  ext k l
  change ∏ v, (c v • X v (siteK k v) (siteK l v)) = (∏ v, c v) • ∏ v, X v (siteK k v) (siteK l v)
  simp only [Complex.real_smul, Complex.ofReal_prod, Finset.prod_mul_distrib]

private theorem prodK_conj (X : Fin n → Matrix (SV q) (SV q) ℂ) : (prodK X)ᴴ = prodK fun v => (X v)ᴴ := by
  ext k l
  change star (∏ v, X v (siteK l v) (siteK k v)) = ∏ v, star (X v (siteK l v) (siteK k v))
  rw [star_prod]

/-! ## The matrices `offMat` -/

/-- The site matrices of the first term of `offMat`. -/
def aS (q : ℕ) (Z : Finset (Fin n)) (v : Fin n) : Matrix (SV q) (SV q) ℂ := if v ∈ Z then jS q else 1

/-- The site matrices of the second term of `offMat`. -/
def bS (q : ℕ) (Z : Finset (Fin n)) (v : Fin n) : Matrix (SV q) (SV q) ℂ := if v ∈ Z then jS q else sS q

/-- The explicit matrix close to the Choi matrix of the identity on `Z` and Haar on the other sites. -/
def offMat (q : ℕ) (Z : Finset (Fin n)) : Matrix (KIdx n q) (KIdx n q) ℂ :=
  ((q : ℝ) ^ (2 * Z.card) / (q : ℝ) ^ (2 * n)) • (prodK (aS q Z) + prodK (bS q Z))

private theorem offMat_conj (Z : Finset (Fin n)) : (offMat q Z)ᴴ = offMat q Z := by
  have ha : (fun v => (aS q Z v)ᴴ) = aS q Z := funext fun v => by
    unfold aS
    split_ifs
    · exact jS_conj
    · exact Matrix.conjTranspose_one
  have hb : (fun v => (bS q Z v)ᴴ) = bS q Z := funext fun v => by
    unfold bS
    split_ifs
    · exact jS_conj
    · exact sS_conj
  unfold offMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, prodK_conj, prodK_conj, ha, hb, star_trivial]

private def wt (q : ℕ) (Z Z' : Finset (Fin n)) (v : Fin n) : ℝ := if v ∈ Z ∩ Z' then (q : ℝ) ^ 2 else 1

private theorem prodK_mul_of {Z Z' : Finset (Fin n)} {X Y W : Fin n → Matrix (SV q) (SV q) ℂ}
    (h1 : ∀ v, v ∈ Z → v ∈ Z' → X v * Y v = ((q : ℝ) ^ 2) • W v)
    (h2 : ∀ v, ¬(v ∈ Z ∧ v ∈ Z') → X v * Y v = W v) :
    prodK X * prodK Y = ((q : ℝ) ^ (2 * (Z ∩ Z').card)) • prodK W := by
  have h : (fun v => X v * Y v) = fun v => wt q Z Z' v • W v := funext fun v => by
    unfold wt
    by_cases hv : v ∈ Z ∧ v ∈ Z'
    · rw [ite_eq_left (Finset.mem_inter.2 hv)]
      exact h1 v hv.1 hv.2
    · rw [ite_eq_right fun h : v ∈ Z ∩ Z' => hv (Finset.mem_inter.1 h), one_smul]
      exact h2 v hv
  have hw : ∏ v, wt q Z Z' v = (q : ℝ) ^ (2 * (Z ∩ Z').card) := by
    unfold wt
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    exact (pow_mul (q : ℝ) 2 _).symm
  rw [prodK_mul, h, prodK_smul, hw]

private theorem aS_mul_aS (Z Z' : Finset (Fin n)) :
    prodK (aS q Z) * prodK (aS q Z') = ((q : ℝ) ^ (2 * (Z ∩ Z').card)) • prodK (aS q (Z ∪ Z')) := by
  refine prodK_mul_of (fun v h h' => ?_) fun v hv => ?_
  · simp only [aS, h, h', Finset.mem_union, or_self, ite_true, jS_mul_jS]
  · by_cases h : v ∈ Z
    · have h' : v ∉ Z' := fun h' => hv ⟨h, h'⟩
      simp only [aS, h, h', Finset.mem_union, or_false, ite_true, ite_false, Matrix.mul_one]
    · simp only [aS, h, Finset.mem_union, false_or, ite_false, Matrix.one_mul]

private theorem aS_mul_bS (Z Z' : Finset (Fin n)) :
    prodK (aS q Z) * prodK (bS q Z') = ((q : ℝ) ^ (2 * (Z ∩ Z').card)) • prodK (bS q (Z ∪ Z')) := by
  refine prodK_mul_of (fun v h h' => ?_) fun v hv => ?_
  · simp only [aS, bS, h, h', Finset.mem_union, or_self, ite_true, jS_mul_jS]
  · by_cases h : v ∈ Z
    · have h' : v ∉ Z' := fun h' => hv ⟨h, h'⟩
      simp only [aS, bS, h, h', Finset.mem_union, or_false, ite_true, ite_false, jS_mul_sS]
    · simp only [aS, bS, h, Finset.mem_union, false_or, ite_false, Matrix.one_mul]

private theorem bS_mul_aS (Z Z' : Finset (Fin n)) :
    prodK (bS q Z) * prodK (aS q Z') = ((q : ℝ) ^ (2 * (Z ∩ Z').card)) • prodK (bS q (Z ∪ Z')) := by
  refine prodK_mul_of (fun v h h' => ?_) fun v hv => ?_
  · simp only [aS, bS, h, h', Finset.mem_union, or_self, ite_true, jS_mul_jS]
  · by_cases h' : v ∈ Z'
    · have h : v ∉ Z := fun h => hv ⟨h, h'⟩
      simp only [aS, bS, h, h', Finset.mem_union, false_or, ite_true, ite_false, sS_mul_jS]
    · simp only [aS, bS, h', Finset.mem_union, or_false, ite_false, Matrix.mul_one]

private theorem bS_mul_bS (Z Z' : Finset (Fin n)) :
    prodK (bS q Z) * prodK (bS q Z') = ((q : ℝ) ^ (2 * (Z ∩ Z').card)) • prodK (aS q (Z ∪ Z')) := by
  refine prodK_mul_of (fun v h h' => ?_) fun v hv => ?_
  · simp only [aS, bS, h, h', Finset.mem_union, or_self, ite_true, jS_mul_jS]
  · by_cases h : v ∈ Z
    · have h' : v ∉ Z' := fun h' => hv ⟨h, h'⟩
      simp only [aS, bS, h, h', Finset.mem_union, or_false, ite_true, ite_false, jS_mul_sS]
    · by_cases h' : v ∈ Z'
      · simp only [aS, bS, h, h', Finset.mem_union, or_true, ite_true, ite_false, sS_mul_jS]
      · simp only [aS, bS, h, h', Finset.mem_union, or_self, ite_false, sS_mul_sS]

/-- **The product formula.** -/
theorem offMat_mul (Z Z' : Finset (Fin n)) :
    offMat q Z * offMat q Z' =
      (2 * (q : ℝ) ^ (4 * (Z ∩ Z').card) / (q : ℝ) ^ (2 * n)) • offMat q (Z ∪ Z') := by
  have hs : ∀ (g : ℝ) (A B : Matrix (KIdx n q) (KIdx n q) ℂ), g • A + g • B + (g • B + g • A) = (2 * g) • (A + B) := by
    intro g A B
    rw [two_mul, add_smul, smul_add]
    abel
  have hr : ∀ a b g k u D : ℝ, a * b * g = k * u → a / D * (b / D) * (2 * g) = 2 * k / D * (u / D) := by
    intro a b g k u D h
    linear_combination (2 * D⁻¹ * D⁻¹) * h
  have hc := Finset.card_union_add_card_inter Z Z'
  have hp : (q : ℝ) ^ (2 * Z.card) * (q : ℝ) ^ (2 * Z'.card) * (q : ℝ) ^ (2 * (Z ∩ Z').card) =
      (q : ℝ) ^ (4 * (Z ∩ Z').card) * (q : ℝ) ^ (2 * (Z ∪ Z').card) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  unfold offMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, aS_mul_aS,
    aS_mul_bS, bS_mul_aS, bS_mul_bS, hs, smul_smul, smul_smul, hr _ _ _ _ _ _ hp]

/-! ## Extension by the identity -/

section Extend

variable (s : Fin N ↪ Fin n)

/-- The restriction of an index to the sites `s`. -/
def resK (k : KIdx n q) : KIdx N q :=
  ((fun j => k.1.1 (s j), fun j => k.1.2 (s j)), (fun j => k.2.1 (s j), fun j => k.2.2 (s j)))

/-- The indicator that outputs and inputs agree outside `s`. -/
def idOff (k : KIdx n q) : ℂ := if ∀ o : OutSite s, (siteK k o.1).1 = (siteK k o.1).2 then 1 else 0

private theorem star_idOff (k : KIdx n q) : star (idOff s k) = idOff s k := by
  unfold idOff
  rw [apply_ite star, star_one, star_zero]

/-- The Choi matrix `J` on the sites `s`, extended by the identity on the other sites. -/
def extId : Matrix (KIdx N q) (KIdx N q) ℂ →ₗ[ℝ] Matrix (KIdx n q) (KIdx n q) ℂ where
  toFun J := Matrix.of fun k l => J (resK s k) (resK s l) * (idOff s k * idOff s l)
  map_add' J J' := by
    ext k l
    exact add_mul (J (resK s k) (resK s l)) (J' (resK s k) (resK s l)) (idOff s k * idOff s l)
  map_smul' c J := by
    ext k l
    exact smul_mul_assoc c (J (resK s k) (resK s l)) (idOff s k * idOff s l)

private theorem extId_apply (J : Matrix (KIdx N q) (KIdx N q) ℂ) (k l : KIdx n q) :
    extId s J k l = J (resK s k) (resK s l) * (idOff s k * idOff s l) := rfl

private theorem extId_posSemidef {J : Matrix (KIdx N q) (KIdx N q) ℂ} (hJ : J.PosSemidef) :
    (extId (n := n) s J).PosSemidef := by
  have e : extId (n := n) s J = Matrix.diagonal (idOff (n := n) (q := q) s) * J.submatrix (resK s) (resK s) *
      (Matrix.diagonal (idOff (n := n) (q := q) s))ᴴ := by
    ext k l
    rw [extId_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    change _ = idOff s k * J (resK s k) (resK s l) * star (idOff s l)
    rw [star_idOff]
    ring
  rw [e]
  exact (hJ.submatrix _).mul_mul_conjTranspose_same _

/-- The entries of two copies of `embedBlock s U`. -/
private theorem embedBlock_kron_apply (U : Matrix (Reg N q) (Reg N q) ℂ) (k : KIdx n q) :
    (embedBlock s U ⊗ₖ embedBlock s U) k.1 k.2 = (U ⊗ₖ U) (resK s k).1 (resK s k).2 * idOff s k := by
  have h : (if ∀ o : OutSite s, k.1.1 o.1 = k.2.1 o.1 then (1 : ℂ) else 0) *
      (if ∀ o : OutSite s, k.1.2 o.1 = k.2.2 o.1 then 1 else 0) = idOff s k :=
    ind_mul ⟨fun h => ⟨fun o => congrArg Prod.fst (h o), fun o => congrArg Prod.snd (h o)⟩,
      fun h o => Prod.ext (h.1 o) (h.2 o)⟩
  change embedBlock s U k.1.1 k.2.1 * embedBlock s U k.1.2 k.2.2 =
    U (fun j => k.1.1 (s j)) (fun j => k.2.1 (s j)) * U (fun j => k.1.2 (s j)) (fun j => k.2.2 (s j)) * idOff s k
  rw [embedBlock_apply', embedBlock_apply', ← h]
  ring

/-- The Choi matrix of a Haar unitary on the sites `s`. -/
private theorem choi2_embedBlock :
    (choi2 (n := n) (q := q) fun F => ∫ U : UG (Reg N q), F (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ))
      ∂haar (Reg N q)) = extId s (choiH (n := N) (q := q)) := by
  ext k l
  rw [extId_apply]
  change ∫ U : UG (Reg N q), (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ
      embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) k.1 k.2 *
        star ((embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ
          embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) l.1 l.2) ∂haar (Reg N q) =
    (∫ U : UG (Reg N q), ((U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ (U : Matrix (Reg N q) (Reg N q) ℂ))
        (resK s k).1 (resK s k).2 *
      star (((U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ (U : Matrix (Reg N q) (Reg N q) ℂ))
        (resK s l).1 (resK s l).2) ∂haar (Reg N q)) * (idOff s k * idOff s l)
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ
      embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) k.1 k.2 *
        star ((embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ
          embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) l.1 l.2) =
    ((U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ (U : Matrix (Reg N q) (Reg N q) ℂ)) (resK s k).1 (resK s k).2 *
      star (((U : Matrix (Reg N q) (Reg N q) ℂ) ⊗ₖ (U : Matrix (Reg N q) (Reg N q) ℂ))
        (resK s l).1 (resK s l).2) * (idOff s k * idOff s l)
  rw [embedBlock_kron_apply, embedBlock_kron_apply, star_mul', star_idOff]
  ring

end Extend

/-! ## `offMat` as an extension by the identity -/

/-- Weights close to `sectorKernel`, for which the measure-and-prepare matrix is explicit. -/
def w₀ (q : ℕ) (σ τ : Config N) : ℝ := (1 + 1 * (parity σ * parity τ)) * piWeight (q : ℝ) τ

private theorem prod_site {s : Fin N ↪ Fin n} {Z : Finset (Fin n)} (hs : ∀ v, (∃ j, s j = v) ↔ v ∉ Z)
    (k l : KIdx n q) (T : Matrix (SV q) (SV q) ℂ) (φ : SV q → SV q) (h1 : ∀ t u, t = φ u → T t u = 1)
    (h0 : ∀ t u, T t u ≠ 0 → t = φ u) (l' : KIdx N q) (hl : ∀ j, siteK l' j = φ (siteK l (s j))) :
    ∏ v, (if v ∈ Z then jS q else T) (siteK k v) (siteK l v) =
      (if resK s k = l' then (1 : ℂ) else 0) * (idOff s k * idOff s l) := by
  have hZ : ∀ o : OutSite s, o.1 ∈ Z := fun o => by
    by_contra h
    obtain ⟨j, hj⟩ := (hs o.1).2 h
    exact o.2 j hj
  have hsZ : ∀ j, s j ∉ Z := fun j => (hs (s j)).1 ⟨j, rfl⟩
  by_cases hR : resK s k = l' ∧ (∀ o : OutSite s, (siteK k o.1).1 = (siteK k o.1).2) ∧
      ∀ o : OutSite s, (siteK l o.1).1 = (siteK l o.1).2
  · obtain ⟨hk, hk', hl'⟩ := hR
    have ek : idOff s k = 1 := ite_eq_left hk'
    have el : idOff s l = 1 := ite_eq_left hl'
    rw [ite_eq_left hk, ek, el, mul_one, mul_one]
    refine Finset.prod_eq_one fun v _ => ?_
    by_cases hv : v ∈ Z
    · rw [ite_eq_left hv, jS_apply]
      have hv' : ∀ j, s j ≠ v := fun j hj => (hs v).1 ⟨j, hj⟩ hv
      exact ite_eq_left ⟨hk' ⟨v, hv'⟩, hl' ⟨v, hv'⟩⟩
    · rw [ite_eq_right hv]
      obtain ⟨j, rfl⟩ := (hs v).2 hv
      exact h1 _ _ ((congrArg (fun m => siteK m j) hk).trans (hl j))
  · have hr : (if resK s k = l' then (1 : ℂ) else 0) * (idOff s k * idOff s l) = 0 := by
      by_contra hne
      have a1 := right_ne_zero_of_mul hne
      exact hR ⟨of_ind_ne_zero (left_ne_zero_of_mul hne), of_ind_ne_zero (left_ne_zero_of_mul a1),
        of_ind_ne_zero (right_ne_zero_of_mul a1)⟩
    rw [hr]
    by_contra hne
    have h2 : ∀ v, (if v ∈ Z then jS q else T) (siteK k v) (siteK l v) ≠ 0 := fun v =>
      Finset.prod_ne_zero_iff.1 hne v (Finset.mem_univ v)
    have h3 : ∀ o : OutSite s, (siteK k o.1).1 = (siteK k o.1).2 ∧ (siteK l o.1).1 = (siteK l o.1).2 := fun o => by
      have h := h2 o.1
      rw [ite_eq_left (hZ o), jS_apply] at h
      exact of_ind_ne_zero h
    refine hR ⟨siteK.injective (funext fun j => ?_), fun o => (h3 o).1, fun o => (h3 o).2⟩
    have h := h2 (s j)
    rw [ite_eq_right (hsZ j)] at h
    rw [hl]
    exact h0 _ _ h

/-- **`offMat q Z` is the extension by the identity** of a measure-and-prepare matrix on the sites outside `Z`. -/
theorem offMat_eq (hq : 2 ≤ q) {s : Fin N ↪ Fin n} {Z : Finset (Fin n)} (hs : ∀ v, (∃ j, s j = v) ↔ v ∉ Z)
    (hc : Z.card + N = n) : offMat q Z = extId s (mp (Xchoi (n := N) (q := q)) (w₀ q)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr : (q : ℝ) ^ (2 * Z.card) / (q : ℝ) ^ (2 * n) = ((q : ℝ) ^ (2 * N))⁻¹ := by
    have h : 2 * n = 2 * Z.card + 2 * N := by omega
    rw [h, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0), one_div]
  ext k l
  have hA : ∏ v, aS q Z v (siteK k v) (siteK l v) =
      (if resK s k = resK s l then (1 : ℂ) else 0) * (idOff s k * idOff s l) :=
    prod_site hs k l 1 (fun t => t) (fun t u h => by
        have h' : t = u := h
        rw [h', Matrix.one_apply_eq])
      (fun t u h => by
        have h' : t = u := by
          by_contra hne
          exact h (Matrix.one_apply_ne hne)
        exact h') (resK s l) fun j => rfl
  have hB : ∏ v, bS q Z v (siteK k v) (siteK l v) =
      (if resK s k = exchK (resK s l) then (1 : ℂ) else 0) * (idOff s k * idOff s l) :=
    prod_site hs k l (sS q) exchV (fun t u h => ite_eq_left h) (fun t u h => of_ind_ne_zero h) (exchK (resK s l))
      fun j => rfl
  have hM : mp (Xchoi (n := N) (q := q)) (w₀ q) (resK s k) (resK s l) = _ :=
    mp_Xchoi_affine hq 1 1 (resK s k) (resK s l)
  rw [extId_apply, hM]
  change ((q : ℝ) ^ (2 * Z.card) / (q : ℝ) ^ (2 * n)) •
    (∏ v, aS q Z v (siteK k v) (siteK l v) + ∏ v, bS q Z v (siteK k v) (siteK l v)) = _
  rw [hr, hA, hB, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

/-! ## The distance between `offMat` and the Choi matrix -/

private theorem parity_cases (σ : Config N) : parity σ = 1 ∨ parity σ = -1 :=
  prod_pm _ _ fun _ => spin_cases _

private theorem inv_bounds (hq : 2 ≤ q) : 0 ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ < 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  exact ⟨inv_nonneg.2 (by linarith only [hq']), inv_lt_one_of_one_lt₀ hq'⟩

/-- `w₀` is `sectorKernel` up to a factor `1 ± q^(-N)`. -/
private theorem w₀_bounds (hq : 2 ≤ q) (σ τ : Config N) :
    0 ≤ (1 + (q : ℝ)⁻¹ ^ N) * sectorKernel (q : ℝ) σ τ - 1 * w₀ q σ τ ∧
      0 ≤ 1 * w₀ q σ τ - (1 - (q : ℝ)⁻¹ ^ N) * sectorKernel (q : ℝ) σ τ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ N := pow_nonneg (inv_bounds hq).1 N
  by_cases h : parity σ = parity τ
  · have hy0 := (sectorWeight_pos hq' τ).le
    have hS : 0 < sectorMass N (q : ℝ) (parity τ) :=
      Finset.sum_pos (fun y _ => piWeight_pos hq' y) ⟨τ, by simp⟩
    have hy : sectorWeight (q : ℝ) τ * sectorMass N (q : ℝ) (parity τ) = piWeight (q : ℝ) τ := by
      rw [sectorWeight_eq, div_mul_cancel₀ _ hS.ne']
    rw [SLab.sectorMass_eq hq' (parity_cases τ)] at hy
    have hP : sectorKernel (q : ℝ) σ τ = sectorWeight (q : ℝ) τ := ite_eq_left h
    unfold w₀
    rw [hP, h, ← hy]
    generalize sectorWeight (q : ℝ) τ = y at hy0 ⊢
    generalize (q : ℝ)⁻¹ ^ N = r at hr0 ⊢
    have h1 := mul_nonneg hy0 hr0
    rcases parity_cases τ with hp | hp
    · rw [hp]
      constructor <;> nlinarith only [h1]
    · rw [hp]
      constructor <;> nlinarith only [h1]
  · have hP : sectorKernel (q : ℝ) σ τ = 0 := ite_eq_right h
    have hm : parity σ * parity τ = -1 := by
      rcases parity_cases σ with h1 | h1 <;> rcases parity_cases τ with h2 | h2
      · exact absurd (h1.trans h2.symm) h
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) h
    unfold w₀
    rw [hP, hm]
    constructor <;> norm_num

section Near

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem mem_map_iff (s : Fin N ↪ Fin n) (k : Fin n) : k ∈ univ.map s ↔ ∃ j, s j = k := by
  simp

private theorem embedBlock_unitary (s : Fin N ↪ Fin n) (U : UG (Reg N q)) :
    embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [embedBlock_eq_embedRegion s (mem_map_iff s)]
  exact embedRegion_mem_unitary _ (Rqc.reindex_mem_unitary _ U.2)

private theorem continuous_embed (s : Fin N ↪ Fin n) :
    Continuous fun U : UG (Reg N q) => embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) := by
  have h : Continuous fun U : Matrix (Reg N q) (Reg N q) ℂ => embedBlock s U := by
    refine continuous_matrix fun x y => ?_
    change Continuous fun U : Matrix (Reg N q) (Reg N q) ℂ =>
      if ∀ o : OutSite s, x o.1 = y o.1 then U (fun j => x (s j)) (fun j => y (s j)) else 0
    exact Continuous.if_const _ (continuous_id.matrix_elem _ _) continuous_const
  exact h.comp continuous_subtype_val

theorem embAcc_nonneg (x : Experiment n q α) (s : Fin N ↪ Fin n) : 0 ≤ embAcc x s := by
  unfold embAcc
  exact integral_nonneg fun _ => accept_nonneg _ _ x _

theorem embAcc_le_one (x : Experiment n q α) (s : Fin N ↪ Fin n) : embAcc x s ≤ 1 := by
  have h := integral_mono (μ := haar (Reg N q))
    (integrable_haar_of_continuous (continuous_accept Query.fwd Query.fwd x (continuous_embed s)))
    (integrable_const (1 : ℝ)) fun U => accept_le_one Query.fwd Query.fwd x (embedBlock_unitary s U)
  have h1 : ∫ _ : UG (Reg N q), (1 : ℝ) ∂haar (Reg N q) = 1 := by simp
  exact h.trans h1.le

private theorem coe_smul_mat {I J : Type*} (c : ℝ) (M : Matrix I J ℂ) : (c : ℂ) • M = c • M := by
  ext i j
  change (c : ℂ) * M i j = c • M i j
  rw [Complex.real_smul]

/-- A Haar unitary on `N` sites, and the explicit matrix. -/
theorem abs_embAcc_sub_val_le (hq : 2 ≤ q) (hN : 2 ≤ N) (x : Experiment n q α) (s : Fin N ↪ Fin n) :
    |embAcc x s - val x x.E (extId s (mp (Xchoi (n := N) (q := q)) (w₀ q)))| ≤ (q : ℝ)⁻¹ ^ N := by
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ N := pow_nonneg (inv_bounds hq).1 N
  have eH : choiH (n := N) (q := q) = mp (Xchoi (n := N) (q := q)) (sectorKernel (n := N) (q : ℝ)) := by
    unfold choiH
    rw [← haarMoment_Xchoi, BlockEquilibration.haarMoment_eq (by omega) hq]
  have h0 : embAcc x s = val x x.E (extId s (mp (Xchoi (n := N) (q := q)) (sectorKernel (n := N) (q : ℝ)))) := by
    rw [← eH, ← choi2_embedBlock]
    exact integral_accept_eq_val (haar (Reg N q)) x (continuous_embed s)
  have pos : ∀ (c d : ℝ) (u v : Config N → Config N → ℝ), (∀ σ τ, 0 ≤ c * u σ τ - d * v σ τ) →
      0 ≤ c * val x x.E (extId s (mp (Xchoi (n := N) (q := q)) u)) -
        d * val x x.E (extId s (mp (Xchoi (n := N) (q := q)) v)) := by
    intro c d u v h
    have h1 : (mp (Xchoi (n := N) (q := q)) fun σ τ => c * u σ τ - d * v σ τ).PosSemidef :=
      posSemidef_measurePrepare hq _ h Xchoi_posSemidef
    have h2 := val_nonneg x x.E_psd (extId_posSemidef s h1)
    rwa [← mp_lin, coe_smul_mat, coe_smul_mat, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at h2
  have h1 := pos (1 + (q : ℝ)⁻¹ ^ N) 1 (sectorKernel (n := N) (q : ℝ)) (w₀ q) fun σ τ => (w₀_bounds (N := N) hq σ τ).1
  have h2 := pos 1 (1 - (q : ℝ)⁻¹ ^ N) (w₀ q) (sectorKernel (n := N) (q : ℝ)) fun σ τ => (w₀_bounds (N := N) hq σ τ).2
  rw [← h0] at h1 h2
  have h3 := mul_le_of_le_one_right hr0 (embAcc_le_one x s)
  rw [abs_le]
  constructor
  · linarith only [h1, h3]
  · linarith only [h2, h3]

private theorem embedBlock_refl (U : Matrix (Reg n q) (Reg n q) ℂ) :
    embedBlock (Function.Embedding.refl (Fin n)) U = U := by
  ext x y
  have h : ∀ o : OutSite (Function.Embedding.refl (Fin n)), x o.1 = y o.1 := fun o =>
    (o.2 o.1 rfl).elim
  refine (embedBlock_apply' (Function.Embedding.refl (Fin n)) U x y).trans ?_
  rw [ite_eq_left h]
  exact mul_one (U x y)

theorem haarAcc_eq_embAcc (x : Experiment n q α) : haarAcc x = embAcc x (Function.Embedding.refl (Fin n)) := by
  unfold haarAcc embAcc
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    congrArg (accept Query.fwd Query.fwd x) (embedBlock_refl (U : Matrix (Reg n q) (Reg n q) ℂ)).symm)

/-- The error `q^(-N)` for `N ≥ n/2` sites. -/
private theorem pow_inv_le (hq : 2 ≤ q) {m : ℕ} (h : n / 2 ≤ m) : (q : ℝ)⁻¹ ^ m ≤ (q : ℝ)⁻¹ ^ (n / 2) :=
  pow_le_pow_of_le_one (inv_bounds hq).1 (inv_bounds hq).2.le h

theorem abs_offAcc_sub_val_le (hq : 2 ≤ q) (hn : 4 ≤ n) (x : Experiment n q α) {Z : Finset (Fin n)}
    (hZ : 2 * Z.card ≤ n) : |offAcc x Z - val x x.E (offMat q Z)| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  have hc : Z.card + Zᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [offMat_eq hq (s := siteOf Z) (fun v => exists_siteOf) hc]
  exact (abs_embAcc_sub_val_le hq (by omega) x (siteOf Z)).trans (pow_inv_le hq (by omega))

theorem abs_haarAcc_sub_val_le (hq : 2 ≤ q) (hn : 4 ≤ n) (x : Experiment n q α) :
    |haarAcc x - val x x.E (offMat q (∅ : Finset (Fin n)))| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  rw [offMat_eq hq (s := Function.Embedding.refl (Fin n)) (Z := ∅)
    (fun v => ⟨fun _ => Finset.notMem_empty v, fun _ => ⟨v, rfl⟩⟩) (by rw [Finset.card_empty, Nat.zero_add]),
    haarAcc_eq_embAcc]
  exact (abs_embAcc_sub_val_le hq (by omega) x _).trans (pow_inv_le hq (by omega))

/-- The value of the effect `1` at `offMat`. -/
theorem abs_val_one_sub_le (hq : 2 ≤ q) (hn : 4 ≤ n) (x : Experiment n q α) {Z : Finset (Fin n)}
    (hZ : 2 * Z.card ≤ n) : |1 - val x 1 (offMat q Z)| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  let y : Experiment n q α :=
    { x with E := 1, E_psd := Matrix.PosSemidef.one, E_le_one := by simpa using Matrix.PosSemidef.zero }
  have h1 : offAcc y Z = 1 := by
    have h2 : ∀ U : UG (Reg (Zᶜ.card) q), accept Query.fwd Query.fwd y
        (embedBlock (siteOf Z) (U : Matrix (Reg (Zᶜ.card) q) (Reg (Zᶜ.card) q) ℂ)) = 1 := by
      intro U
      change ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) * output Query.fwd Query.fwd y _).trace.re = 1
      rw [Matrix.one_mul, output_trace Query.fwd Query.fwd y (embedBlock_unitary (siteOf Z) U), Complex.one_re]
    unfold offAcc embAcc
    simp_rw [h2]
    simp
  have h := abs_offAcc_sub_val_le hq hn y hZ
  rw [h1] at h
  exact h

/-! ## The second moment -/

private theorem val_one_mul (x : Experiment n q α) (Z Z' : Finset (Fin n)) :
    val x 1 ((offMat q Z - offMat q ∅) * (offMat q Z' - offMat q ∅)) =
      ((q : ℝ) ^ (2 * n))⁻¹ * (2 * (q : ℝ) ^ (4 * (Z ∩ Z').card) * val x 1 (offMat q (Z ∪ Z')) -
        2 * val x 1 (offMat q Z) - 2 * val x 1 (offMat q Z') + 2 * val x 1 (offMat q ∅)) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, offMat_mul, map_sub, map_smul, smul_eq_mul, Finset.inter_empty,
    Finset.empty_inter, Finset.union_empty, Finset.empty_union, Finset.card_empty, Nat.mul_zero, pow_zero]
  ring

/-- The bracket of the second moment. -/
private theorem bracket_le {X r a b c d : ℝ} (hX : 1 ≤ X) (ha : |1 - a| ≤ r) (hb : |1 - b| ≤ r) (hc : |1 - c| ≤ r)
    (hd : |1 - d| ≤ r) : 2 * X * a - 2 * b - 2 * c + 2 * d ≤ (2 + 2 * r) * (X - 1) + 8 * r := by
  have ha' := (abs_le.1 ha).1
  have hb' := (abs_le.1 hb).2
  have hc' := (abs_le.1 hc).2
  have hd' := (abs_le.1 hd).1
  have h := mul_le_mul_of_nonneg_left (show a ≤ 1 + r by linarith only [ha']) (show 0 ≤ 2 * X by linarith only [hX])
  linarith only [h, hb', hc', hd']

/-- **The square of the averaged difference** of the explicit matrices. -/
private theorem sq_sum_val_le (hq : 2 ≤ q) (hn : 4 ≤ n) {ι : Type} [Fintype ι] (p : ι → ℝ) (Z : ι → Finset (Fin n))
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hZ : ∀ i, 4 * (Z i).card ≤ n) {V : ℝ}
    (hV : ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V) (x : Experiment n q α) :
    (∑ i, p i * (val x x.E (offMat q (Z i)) - val x x.E (offMat q ∅))) ^ 2 ≤
      2 * V + (2 * V + 8) * (q : ℝ)⁻¹ ^ (n / 2) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hD : (q : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ (n / 2) := pow_nonneg (inv_bounds hq).1 _
  obtain ⟨r, hr⟩ : ∃ r, r = (q : ℝ)⁻¹ ^ (n / 2) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ i, p i • (offMat q (Z i) - offMat q (∅ : Finset (Fin n))) := ⟨_, rfl⟩
  have e1 : val x x.E J = ∑ i, p i * (val x x.E (offMat q (Z i)) - val x x.E (offMat q ∅)) := by
    rw [hJ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_sub, smul_eq_mul]
  have hJJ : Jᴴ = J := by
    rw [hJ, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, offMat_conj, offMat_conj, star_trivial]
  have e2 : val x 1 (J * J) = ∑ i, ∑ j, p i * (p j *
      val x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅))) := by
    rw [hJ, Matrix.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, map_smul, smul_eq_mul, Matrix.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, map_smul, smul_eq_mul]
  have h1 := val_sq_le (by omega) hq x hJJ
  rw [e1, e2] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  have h2 : ∀ i j, (q : ℝ) ^ (2 * n) * (p i * (p j *
      val x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅)))) ≤
      (2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j) := by
    intro i j
    have hi := hZ i
    have hj := hZ j
    have hu : 2 * (Z i ∪ Z j).card ≤ n := by
      have := Finset.card_union_le (Z i) (Z j)
      omega
    have hb := bracket_le (X := (q : ℝ) ^ (4 * (Z i ∩ Z j).card)) (one_le_pow₀ hq1)
      (abs_val_one_sub_le hq hn x hu) (abs_val_one_sub_le hq hn x (Z := Z i) (by omega))
      (abs_val_one_sub_le hq hn x (Z := Z j) (by omega))
      (abs_val_one_sub_le hq hn x (Z := (∅ : Finset (Fin n))) (by rw [Finset.card_empty]; omega))
    rw [← hr] at hb
    have hpp : 0 ≤ p i * p j := mul_nonneg (hp i) (hp j)
    have h3 := mul_le_mul_of_nonneg_left hb hpp
    rw [val_one_mul]
    have h4 : ∀ B : ℝ, (q : ℝ) ^ (2 * n) * (p i * (p j * (((q : ℝ) ^ (2 * n))⁻¹ * B))) = p i * p j * B := by
      intro B
      calc (q : ℝ) ^ (2 * n) * (p i * (p j * (((q : ℝ) ^ (2 * n))⁻¹ * B)))
          = p i * p j * B * ((q : ℝ) ^ (2 * n) * ((q : ℝ) ^ (2 * n))⁻¹) := by ring
        _ = p i * p j * B := by rw [mul_inv_cancel₀ hD, mul_one]
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    ring
  have h5 : ∑ i, (q : ℝ) ^ (2 * n) * ∑ j, p i * (p j *
      val x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅))) ≤
      ∑ i, ∑ j, ((2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j)) :=
    Finset.sum_le_sum fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => h2 i j
  refine h5.trans ?_
  have h6 : ∑ i, ∑ j, ((2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j)) =
      (2 + 2 * r) * (∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) +
        8 * r * ((∑ i, p i) * ∑ j, p j) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [h6, ← hr]
  rw [← hr] at hr0
  have hs0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  have h7 : (∑ i, p i) * ∑ j, p j ≤ 1 := (mul_le_mul hp1 hp1 hs0 zero_le_one).trans_eq (one_mul 1)
  have h8 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 + 2 * r by linarith only [hr0])
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 8 * r by linarith only [hr0])
  linarith only [h8, h9]

end Near

/-- **The identity on a small random set is hidden.** -/
theorem identityHiding : IdentityHiding := by
  intro n q hq hn ι _ p Z hp hp1 hZ V hV α _ _ x
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ (n / 2) := pow_nonneg (inv_bounds hq).1 _
  have h1 := Real.abs_le_sqrt (sq_sum_val_le hq hn p Z hp hp1 hZ hV x)
  have e : ∑ i, p i * (offAcc x (Z i) - haarAcc x) =
      ∑ i, p i * ((offAcc x (Z i) - val x x.E (offMat q (Z i))) - (haarAcc x - val x x.E (offMat q ∅))) +
        ∑ i, p i * (val x x.E (offMat q (Z i)) - val x x.E (offMat q ∅)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : |∑ i, p i * ((offAcc x (Z i) - val x x.E (offMat q (Z i))) -
      (haarAcc x - val x x.E (offMat q ∅)))| ≤ 2 * (q : ℝ)⁻¹ ^ (n / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ i, |p i * ((offAcc x (Z i) - val x x.E (offMat q (Z i))) -
        (haarAcc x - val x x.E (offMat q ∅)))| ≤ p i * (2 * (q : ℝ)⁻¹ ^ (n / 2)) := by
      intro i
      rw [abs_mul, abs_of_nonneg (hp i)]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      have hi := hZ i
      have a1 := abs_le.1 (abs_offAcc_sub_val_le hq hn x (Z := Z i) (by omega))
      have a2 := abs_le.1 (abs_haarAcc_sub_val_le hq hn x)
      rw [abs_le]
      constructor
      · linarith only [a1.1, a2.2]
      · linarith only [a1.2, a2.1]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by linarith only [hr0]) hp1
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h2 h1)

end StrongDesign.WeakPairs

end
