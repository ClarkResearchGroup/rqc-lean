import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.TwoCopies.Criteria.SameKernel
import Designs.Weak.Relative.SecondMoments.CriterionStatement

/-!
# Relative error: from the sign chain to the two-copy channel

The two-copy channel of a random circuit is compared with the Haar one in the completely positive order, given bounds on
the sign kernel `BlockEquilibration.schedKernel`. A schedule that touches every site has a measure-and-prepare channel
whose weights are the sign kernel. Sites that a schedule leaves untouched cost a factor `λ = q²(q²+1)/2` each.

## Main definitions

* `gateList S = (S.map toGate).reverse`: the gates of `S` in the order of `BlockEquilibration` (head = leftmost factor).
* `untouched S`: the sites that no gate of `S` touches.
* `IsCPMap L`: the linear map `L` on two copies stays positive with every finite ancilla.
* `RandomSchedule.channel q X`, `haarMap n q`: the two-copy channels as linear maps on two copies.
* `mpMap w`: the measure-and-prepare map with weights `w`; `allTwirl n q`: the Haar twirl of every single site.
* `twirlConst q = q²(q²+1)/2`.

## Main results

* `IsCPMap.add`, `IsCPMap.smul`, `isCPMap_sum`: the completely positive order is closed under nonnegative combinations.
* `isCPMap_mpMap`, `mpMap_sub`, `mpMap_smul`, `mpMap_sum`: `mpMap w` is linear in `w` and completely positive if
  `w ≥ 0`.
* `moment_eq_sum_circuitMoment`, `haarMoment_eq_haarMoment`: the channels are those of `BlockEquilibration`.
* `moment_fixed_eq_mp`, `haarMoment_eq_mp`: measure-and-prepare form.
* `isCPMap_siteE_sub_id`: `id ≤ λ · (twirl of one site)`; `isCPMap_twirl_sub`: `Φ_S ≤ λ^|U| (twirl of all sites) ∘ Φ_S`,
  with `U` the untouched sites.
* `momentLe_append_of_kernel`, `momentGe_of_kernel`: bounds on the sign kernel give `MomentLe` and `MomentGe`.
* `RandomSchedule.MomentLe.append_left`, `append_right`, and the same for `MomentGe`: a further independent circuit
  before or after preserves the bounds.
* `mean_twirlConst_pow_untouched_le`: `E λ^|U| ≤ exp(n μ ρ) + μ² ρ` with `μ = λ - 1`, `ρ = (1-κ)^R₀`, for circuits with
  `R₀` blocks that satisfy `CrossesJointly κ`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

open BlockEquilibration (Config Gate Op W SiteOp Dbl Qop qCoeff dbl dblEquiv block mp prodOp siteE siteCE siteSwap
  siteProj spin parity piWeight sectorWeight sectorKernel schedKernel schedMoment gateMoment onPair gateCoeffA)

variable {n q : ℕ}

/-! ## Maps on two copies and the completely positive order -/

/-- Linear maps on the operators of two copies of the register. -/
abbrev OpMap (n q : ℕ) := Op n q →ₗ[ℂ] Op n q

/-- `L ⊗ id` on two copies and an ancilla. -/
def ancillaExt {R : Type} (L : OpMap n q) (X : TwoCopyOp n q R) : TwoCopyOp n q R :=
  Matrix.of fun a b => L (block X a.2 b.2) (dblEquiv a.1) (dblEquiv b.1)

/-- The map stays positive with every finite ancilla. -/
def IsCPMap (L : OpMap n q) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : TwoCopyOp n q R), X.PosSemidef → (ancillaExt L X).PosSemidef

private theorem ancillaExt_comp {R : Type} (L M : OpMap n q) (X : TwoCopyOp n q R) :
    ancillaExt (L ∘ₗ M) X = ancillaExt L (ancillaExt M X) := rfl

private theorem ancillaExt_add {R : Type} (L M : OpMap n q) (X : TwoCopyOp n q R) :
    ancillaExt (L + M) X = ancillaExt L X + ancillaExt M X := rfl

private theorem ancillaExt_sub {R : Type} (L M : OpMap n q) (X : TwoCopyOp n q R) :
    ancillaExt (L - M) X = ancillaExt L X - ancillaExt M X := rfl

private theorem ancillaExt_smul {R : Type} (c : ℂ) (L : OpMap n q) (X : TwoCopyOp n q R) :
    ancillaExt (c • L) X = c • ancillaExt L X := rfl

private theorem IsCPMap.comp {L M : OpMap n q} (hL : IsCPMap L) (hM : IsCPMap M) : IsCPMap (L ∘ₗ M) := by
  intro R _ _ X hX
  rw [ancillaExt_comp]
  exact hL R _ (hM R X hX)

theorem IsCPMap.add {L M : OpMap n q} (hL : IsCPMap L) (hM : IsCPMap M) : IsCPMap (L + M) := by
  intro R _ _ X hX
  rw [ancillaExt_add]
  exact (hL R X hX).add (hM R X hX)

theorem IsCPMap.smul {L : OpMap n q} (hL : IsCPMap L) {c : ℝ} (hc : 0 ≤ c) : IsCPMap ((c : ℂ) • L) := by
  intro R _ _ X hX
  rw [ancillaExt_smul]
  exact (hL R X hX).smul (by exact_mod_cast hc)

theorem isCPMap_zero : IsCPMap (0 : OpMap n q) := by
  intro R _ _ X _
  have h : ancillaExt (0 : OpMap n q) X = 0 := rfl
  rw [h]
  exact Matrix.PosSemidef.zero

theorem isCPMap_sum {ι : Type*} (s : Finset ι) {L : ι → OpMap n q} (h : ∀ i ∈ s, IsCPMap (L i)) :
    IsCPMap (∑ i ∈ s, L i) :=
  Finset.sum_induction _ _ (fun _ _ => IsCPMap.add) isCPMap_zero h

/-- `Z ↦ K Z Kᴴ`. -/
private def conjMap (K : Op n q) : OpMap n q := LinearMap.mulRight ℂ Kᴴ ∘ₗ LinearMap.mulLeft ℂ K

private theorem conjMap_apply (K Z : Op n q) : conjMap K Z = K * Z * Kᴴ := rfl

private theorem ancillaExt_conjMap {R : Type} [Fintype R] [DecidableEq R] (K : Op n q) (X : TwoCopyOp n q R) :
    ancillaExt (conjMap K) X = ((K.submatrix dblEquiv dblEquiv) ⊗ₖ (1 : Matrix R R ℂ)) * X *
      ((K.submatrix dblEquiv dblEquiv) ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext a b
  rw [BlockEquilibration.conj_kron_one]
  have hb : (Matrix.of fun s s' => X (s, a.2) (s', b.2)) = (block X a.2 b.2).submatrix dblEquiv dblEquiv := rfl
  rw [hb, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

private theorem isCPMap_conjMap (K : Op n q) : IsCPMap (conjMap K) := by
  intro R _ _ X hX
  rw [ancillaExt_conjMap]
  exact hX.mul_mul_conjTranspose_same _

/-- `twoCopyConj C` is conjugation by `C ⊗ C` on the two copies. -/
theorem twoCopyConj_apply {R : Type} [Fintype R] [DecidableEq R] (C : Matrix (Reg n q) (Reg n q) ℂ)
    (X : TwoCopyOp n q R) (a b : (Reg n q × Reg n q) × R) :
    twoCopyConj C X a b = (dbl C * block X a.2 b.2 * (dbl C)ᴴ) (dblEquiv a.1) (dblEquiv b.1) :=
  (congrFun (congrFun (ancillaExt_conjMap (dbl C) X) a) b).symm

/-! ## The gate lists of the two libraries -/

/-- The gates of `S` for `BlockEquilibration`, where the head of the list is the leftmost factor: reversed order. -/
def gateList (S : List (Edge n)) : List (Gate n) := (S.map toGate).reverse

private theorem gateList_eq (S : List (Edge n)) : gateList S = toGateList S.get := (toGateList_get S).symm

private theorem gateList_append (S T : List (Edge n)) : gateList (S ++ T) = gateList T ++ gateList S := by
  simp [gateList]

/-- The sites that no gate of `S` touches. -/
def untouched (S : List (Edge n)) : Finset (Fin n) := {k | ∀ e ∈ S, e.1.1 ≠ k ∧ e.1.2 ≠ k}

theorem mem_untouched {S : List (Edge n)} {k : Fin n} : k ∈ untouched S ↔ ∀ e ∈ S, e.1.1 ≠ k ∧ e.1.2 ≠ k := by
  simp [untouched]

theorem touched_gateList {S : List (Edge n)} {k : Fin n} (h : k ∉ untouched S) :
    ∃ e ∈ gateList S, k = e.fst ∨ k = e.snd := by
  rw [mem_untouched] at h
  push Not at h
  obtain ⟨e, he, h⟩ := h
  refine ⟨toGate e, by simpa [gateList] using ⟨e.1.1, e.1.2, e.2, he, rfl⟩, ?_⟩
  by_cases h1 : e.1.1 = k
  · exact Or.inl h1.symm
  · exact Or.inr (h h1).symm

private theorem schedMoment_append (S T : List (Gate n)) :
    (schedMoment (S ++ T) : OpMap n q) = schedMoment S ∘ₗ schedMoment T := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    change gateMoment e ∘ₗ schedMoment (S ++ T) = (gateMoment e ∘ₗ schedMoment S) ∘ₗ schedMoment T
    rw [ih, LinearMap.comp_assoc]

/-! ## The channels as linear maps -/

/-- The gate average of a fixed schedule is `schedMoment` of its gate list. -/
theorem fixed_channel_apply {R : Type} [Fintype R] [DecidableEq R] (S : List (Edge n)) (X : TwoCopyOp n q R)
    (a b : (Reg n q × Reg n q) × R) :
    ∫ g, twoCopyConj (circuit S.get g) X a b ∂gateMeasure q S.length =
      ancillaExt (schedMoment (gateList S)) X a b := by
  have h := integral_circuit_toGateList (q := q) S.get fun C => twoCopyConj C X a b
  rw [← h, ← gateList_eq]
  simp only [twoCopyConj_apply]
  exact BlockEquilibration.circuit_moment_eq (gateList S) _ _ _

private theorem posSemidef_integral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    {F : Ω → Matrix ι ι ℂ} (hF : ∀ ω, (F ω).PosSemidef) (hi : ∀ a b, Integrable (fun ω => F ω a b) μ) :
    (Matrix.of fun a b => ∫ ω, F ω a b ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (hF ω).isHermitian.apply a b
  · have h : star x ⬝ᵥ (Matrix.of fun a b => ∫ ω, F ω a b ∂μ) *ᵥ x = ∫ ω, star x ⬝ᵥ (F ω) *ᵥ x ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ => (hi a b).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun b _ => (hi a b).mul_const _]
      simp only [integral_mul_const]
    rw [h]
    exact integral_nonneg fun ω => (hF ω).dotProduct_mulVec_nonneg x

/-- The channel of a list of Haar gates is completely positive. -/
theorem isCPMap_schedMoment (S : List (Gate n)) : IsCPMap (schedMoment S : OpMap n q) := by
  intro R _ _ X hX
  have h : ancillaExt (schedMoment S) X = Matrix.of fun a b =>
      ∫ u, twoCopyConj (BlockEquilibration.circuit S u) X a b
        ∂(Measure.pi fun _ : Fin S.length =>
          (ExactEntropyStatement.haar : Measure (ExactEntropyStatement.U (q * q)))) := by
    ext a b
    simp only [Matrix.of_apply, twoCopyConj_apply]
    exact (BlockEquilibration.circuit_moment_eq S _ _ _).symm
  rw [h]
  refine posSemidef_integral _ (fun u => hX.mul_mul_conjTranspose_same _) fun a b => ?_
  simp only [twoCopyConj_apply]
  exact BlockEquilibration.circuit_moment_integrable S _ _ _

/-- The two-copy channel of the random circuit, as a linear map on two copies. -/
def RandomSchedule.channel (q : ℕ) (X : RandomSchedule n) : OpMap n q :=
  ∑ ω, (X.prob ω : ℂ) • schedMoment (gateList (X.sched ω))

/-- `RandomSchedule.moment` is the map `RandomSchedule.channel` tensored with the identity on the ancilla. -/
theorem RandomSchedule.moment_eq (X : RandomSchedule n) {R : Type} [Fintype R] [DecidableEq R]
    (ρ : TwoCopyOp n q R) : X.moment ρ = ancillaExt (X.channel q) ρ := by
  ext a b
  simp only [RandomSchedule.moment, Matrix.of_apply, fixed_channel_apply, ancillaExt, RandomSchedule.channel,
    LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The channel of a fixed schedule. -/
theorem RandomSchedule.channel_fixed (S : List (Edge n)) :
    (RandomSchedule.fixed S).channel q = schedMoment (gateList S) := by
  change ∑ _ω : Unit, ((1 : ℝ) : ℂ) • schedMoment (gateList S) = _
  simp

/-- The channel of `X` followed by `Y` is the composition. -/
theorem RandomSchedule.channel_append (X Y : RandomSchedule n) :
    (X.append Y).channel q = Y.channel q ∘ₗ X.channel q := by
  change ∑ ω : X.Ω × Y.Ω, ((X.prob ω.1 * Y.prob ω.2 : ℝ) : ℂ) •
    schedMoment (gateList (X.sched ω.1 ++ Y.sched ω.2)) = _
  ext1 Z
  simp only [gateList_append, schedMoment_append, RandomSchedule.channel, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  push_cast
  rw [mul_comm]

private theorem RandomSchedule.isCPMap_channel (X : RandomSchedule n) : IsCPMap (X.channel q) :=
  isCPMap_sum _ fun ω _ => (isCPMap_schedMoment _).smul (X.prob_nonneg ω)

/-! ## Measure-and-prepare maps -/

/-- `Z ↦ ∑_{σ,τ} w(σ,τ) tr(Q_τ Z)/tr(Q_τ) Q_σ`. -/
def mpMap (w : Config n → Config n → ℝ) : OpMap n q where
  toFun Z := ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ Z) • Qop σ
  map_add' Y Z := by
    simp only [qCoeff, mul_add, Matrix.trace_add, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [qCoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    ring

theorem mpMap_apply (w : Config n → Config n → ℝ) (Z : Op n q) :
    mpMap w Z = ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ Z) • Qop σ := rfl

theorem ancillaExt_mpMap {R : Type} (w : Config n → Config n → ℝ) (X : TwoCopyOp n q R) :
    ancillaExt (mpMap w) X = mp X w := by
  ext a b
  simp only [ancillaExt, mpMap_apply, mp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]

theorem isCPMap_mpMap (hq : 2 ≤ q) {w : Config n → Config n → ℝ} (hw : ∀ σ τ, 0 ≤ w σ τ) :
    IsCPMap (mpMap w : OpMap n q) := by
  intro R _ _ X hX
  rw [ancillaExt_mpMap]
  exact BlockEquilibration.posSemidef_measurePrepare hq w hw hX

theorem mpMap_sub (u v : Config n → Config n → ℝ) :
    (mpMap u - mpMap v : OpMap n q) = mpMap fun σ τ => u σ τ - v σ τ := by
  ext1 Z
  simp only [LinearMap.sub_apply, mpMap_apply, ← Finset.sum_sub_distrib, ← sub_smul, ← sub_mul]
  push_cast
  rfl

theorem mpMap_smul (c : ℝ) (u : Config n → Config n → ℝ) :
    ((c : ℂ) • mpMap u : OpMap n q) = mpMap fun σ τ => c * u σ τ := by
  ext1 Z
  simp only [LinearMap.smul_apply, mpMap_apply, Finset.smul_sum, smul_smul]
  push_cast
  simp only [mul_assoc]

theorem mpMap_sum {ι : Type*} (s : Finset ι) (u : ι → Config n → Config n → ℝ) :
    (∑ i ∈ s, mpMap (u i) : OpMap n q) = mpMap fun σ τ => ∑ i ∈ s, u i σ τ := by
  ext1 Z
  simp only [LinearMap.sum_apply, mpMap_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

/-- A list that touches every site is the measure-and-prepare map with weights `schedKernel`. -/
theorem schedMoment_eq_mpMap (hq : 2 ≤ q) {S : List (Edge n)} (h : untouched S = ∅) :
    (schedMoment (gateList S) : OpMap n q) = mpMap fun σ τ => schedKernel q (gateList S) σ τ := by
  ext1 Z
  rw [mpMap_apply]
  exact BlockEquilibration.schedMoment_expansion hq (fun k => touched_gateList (by simp [h])) Z

/-- **Fixed schedule touching every site.** Its two-copy channel is the measure-and-prepare map with weights
`schedKernel` of the reversed gate list. -/
theorem moment_fixed_eq_mp (hq : 2 ≤ q) {S : List (Edge n)} (h : untouched S = ∅) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : TwoCopyOp n q R) :
    (RandomSchedule.fixed S).moment ρ = mp ρ fun σ τ => schedKernel q (gateList S) σ τ := by
  rw [RandomSchedule.moment_eq, RandomSchedule.channel_fixed, schedMoment_eq_mpMap hq h, ancillaExt_mpMap]

/-- The two-copy channel of a random schedule is the average of the `BlockEquilibration` channels of its gate lists. -/
theorem moment_eq_sum_circuitMoment (X : RandomSchedule n) {R : Type} [Fintype R] [DecidableEq R]
    (ρ : TwoCopyOp n q R) :
    X.moment ρ = ∑ ω, (X.prob ω : ℂ) • BlockEquilibration.circuitMoment (gateList (X.sched ω)) ρ := by
  ext a b
  simp only [RandomSchedule.moment, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [gateList_eq]
  congr 1
  exact (integral_circuit_toGateList (X.sched ω).get fun C => twoCopyConj C ρ a b).symm

/-- The two Haar channels agree. -/
theorem haarMoment_eq_haarMoment {R : Type} [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R) :
    haarMoment ρ = BlockEquilibration.haarMoment ρ := by
  ext a b
  exact (integral_globalUnitary fun C => twoCopyConj C ρ a b).symm

/-- The Haar channel is the measure-and-prepare map with weights `sectorKernel`. -/
theorem haarMoment_eq_mp (hn : 1 ≤ n) (hq : 2 ≤ q) {R : Type} [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R) :
    haarMoment ρ = mp ρ (sectorKernel q) := by
  rw [haarMoment_eq_haarMoment, BlockEquilibration.haarMoment_eq hn hq]

/-- The two-copy channel of a Haar unitary, as a linear map on two copies. -/
def haarMap (n q : ℕ) : OpMap n q := mpMap (sectorKernel q)

/-- `MomentLe` as complete positivity of a difference of maps. -/
theorem momentLe_iff (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) (b : ℝ) :
    X.MomentLe q b ↔ IsCPMap ((b : ℂ) • haarMap n q - X.channel q) := by
  refine forall_congr' fun R => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun ρ => ?_
  rw [ancillaExt_sub, ancillaExt_smul, haarMap, ancillaExt_mpMap, haarMoment_eq_mp hn hq, X.moment_eq]

/-- `MomentGe` as complete positivity of a difference of maps. -/
theorem momentGe_iff (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) (a : ℝ) :
    X.MomentGe q a ↔ IsCPMap (X.channel q - (a : ℂ) • haarMap n q) := by
  refine forall_congr' fun R => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun ρ => ?_
  rw [ancillaExt_sub, ancillaExt_smul, haarMap, ancillaExt_mpMap, haarMoment_eq_mp hn hq, X.moment_eq]

/-! ## One site: the identity is at most `q²(q²+1)/2` times the twirl -/

/-- `λ = q² (q² + 1)/2`, the least constant with `id ≤ λ · (twirl of one site)` in the completely positive order. -/
def twirlConst (q : ℕ) : ℝ := (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2

/-- If `1 = ∑ w_i \bar e_i K_i`, then `id ≤ (∑ w_i |e_i|²) ∑ w_i K_i · K_iᴴ`. -/
private theorem isCPMap_kraus {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (e : ι → ℂ) (K : ι → Op n q)
    (h1 : ∑ i, ((w i : ℂ) * star (e i)) • K i = 1) :
    IsCPMap (((∑ i, w i * ‖e i‖ ^ 2 : ℝ) : ℂ) • ∑ i, (w i : ℂ) • conjMap (K i) - LinearMap.id) := by
  have key : ((∑ i, w i * ‖e i‖ ^ 2 : ℝ) : ℂ) • ∑ i, (w i : ℂ) • conjMap (K i) - LinearMap.id =
      (((1 / 2 : ℝ) : ℂ)) • ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) • conjMap (e j • K i - e i • K j) := by
    ext1 Z
    have hc : (∑ i, ((w i : ℂ) * star (e i)) • K i) * Z * (∑ i, ((w i : ℂ) * star (e i)) • K i)ᴴ = Z := by
      rw [h1]
      simp
    have hc' : ∑ i, ∑ j, ((w i : ℂ) * star (e i) * (w j * e j)) • (K i * Z * (K j)ᴴ) = Z := by
      refine Eq.trans ?_ hc
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, Finset.smul_sum, smul_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ring
    have hd : ∀ i j, ((w i * w j : ℝ) : ℂ) • ((e j • K i - e i • K j) * Z * (e j • K i - e i • K j)ᴴ) =
        ((w i : ℂ) * (w j * ((‖e j‖ ^ 2 : ℝ) : ℂ))) • (K i * Z * (K i)ᴴ) +
        ((w j : ℂ) * (w i * ((‖e i‖ ^ 2 : ℝ) : ℂ))) • (K j * Z * (K j)ᴴ) -
        ((w i : ℂ) * star (e i) * (w j * e j)) • (K i * Z * (K j)ᴴ) -
        ((w j : ℂ) * star (e j) * (w i * e i)) • (K j * Z * (K i)ᴴ) := by
      intro i j
      have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hn, hn]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub]
      push_cast
      module
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, conjMap_apply, LinearMap.id_apply, hd,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hc', Finset.sum_comm (f := fun i j => ((w j : ℂ) * star (e j) * (w i * e i)) • (K j * Z * (K i)ᴴ)), hc',
      Finset.sum_comm (f := fun i j => ((w j : ℂ) * (w i * ((‖e i‖ ^ 2 : ℝ) : ℂ))) • (K j * Z * (K j)ᴴ))]
    have hs : ∑ i, ∑ j, ((w i : ℂ) * (w j * ((‖e j‖ ^ 2 : ℝ) : ℂ))) • (K i * Z * (K i)ᴴ) =
        ((∑ i, w i * ‖e i‖ ^ 2 : ℝ) : ℂ) • ∑ i, (w i : ℂ) • (K i * Z * (K i)ᴴ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
      push_cast
      rw [mul_comm]
    rw [hs]
    push_cast
    module
  rw [key]
  refine IsCPMap.smul (isCPMap_sum _ fun i _ => isCPMap_sum _ fun j _ => ?_) (by norm_num)
  exact (isCPMap_conjMap _).smul (mul_nonneg (hw i) (hw j))

/-- The operator `K` on site `k`. -/
private def atSite (k : Fin n) (K : SiteOp q) : Op n q := prodOp (Function.update (fun _ => 1) k K)

private theorem prodOp_update_apply (k : Fin n) (X : Fin n → SiteOp q) (K : SiteOp q) (f g : W n q) :
    prodOp (Function.update X k K) f g = K (f k) (g k) * ∏ j ∈ univ.erase k, X j (f j) (g j) := by
  rw [prodOp, ← Finset.mul_prod_erase univ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem prodOp_update_sum {ι : Type*} (s : Finset ι) (k : Fin n) (X : Fin n → SiteOp q) (c : ι → ℂ)
    (K : ι → SiteOp q) : ∑ i ∈ s, c i • prodOp (Function.update X k (K i)) =
      prodOp (Function.update X k (∑ i ∈ s, c i • K i)) := by
  ext f g
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodOp_update_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

private theorem prodOp_conjTranspose (X : Fin n → SiteOp q) : (prodOp X)ᴴ = prodOp fun k => (X k)ᴴ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, prodOp, star_prod]

private theorem conjMap_atSite (k : Fin n) (K : SiteOp q) (X : Fin n → SiteOp q) :
    conjMap (atSite k K) (prodOp X) = prodOp (Function.update X k (K * X k * Kᴴ)) := by
  rw [conjMap_apply, atSite, prodOp_conjTranspose, BlockEquilibration.prodOp_mul, BlockEquilibration.prodOp_mul]
  congr 1
  funext j
  by_cases h : j = k
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, Matrix.conjTranspose_one, one_mul, mul_one]

/-- `d_b = tr Π^b = (q² ± q)/2`. -/
private def projDim (q : ℕ) (b : Bool) : ℝ := ((q : ℝ) ^ 2 + spin b * q) / 2

private theorem projDim_pos (hq : 2 ≤ q) (b : Bool) : 0 < projDim q b := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  cases b <;> simp only [projDim, spin, ite_true, Bool.false_eq_true, ite_false] <;> nlinarith

private theorem trace_siteProj (b : Bool) : (siteProj q b).trace = (projDim q b : ℂ) := by
  simp only [siteProj, projDim, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, BlockEquilibration.siteOne_trace,
    BlockEquilibration.siteSwap_trace]
  push_cast
  ring

private theorem siteProj_sq (b : Bool) : siteProj q b * siteProj q b = siteProj q b := by
  have hS := BlockEquilibration.siteSwap_mul_self (q := q)
  cases b <;>
    simp only [siteProj, spin, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hS, ite_true,
      Bool.false_eq_true, ite_false] <;>
    push_cast <;> module

private theorem siteCE_eq (hq : 2 ≤ q) (X : SiteOp q) :
    siteCE q X = ∑ b, ((projDim q b)⁻¹ : ℂ) • ((siteProj q b * X).trace • siteProj q b) := by
  have h0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have h2 : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : q ≠ 1))
  have ht : (projDim q true : ℂ) = q * (q + 1) / 2 := by
    simp only [projDim, spin, ite_true]; push_cast; ring
  have hf : (projDim q false : ℂ) = q * (q - 1) / 2 := by
    simp only [projDim, spin, Bool.false_eq_true, ite_false]; push_cast; ring
  have h3 : (q : ℂ) ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  rw [Fintype.sum_bool, ht, hf]
  simp only [siteCE, siteProj, spin, ite_true, Bool.false_eq_true, ite_false, smul_mul_assoc, add_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h3]
  generalize X.trace = t
  generalize (siteSwap q * X).trace = s
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private theorem sum_proj_single (P Y : SiteOp q) :
    ∑ s, ∑ s', P * Matrix.single s s' 1 * P * Y * (P * Matrix.single s s' 1 * P)ᴴ = (P * Y * Pᴴ).trace • (P * Pᴴ) := by
  have h : ∀ s s', P * Matrix.single s s' (1 : ℂ) * P * Y * (P * Matrix.single s s' 1 * P)ᴴ =
      (P * Y * Pᴴ) s' s' • (P * Matrix.single s s 1 * Pᴴ) := by
    intro s s'
    have e : Matrix.single s s' (1 : ℂ) * (P * Y * Pᴴ) * Matrix.single s' s 1 =
        (P * Y * Pᴴ) s' s' • Matrix.single s s 1 := by
      rw [Matrix.single_mul_mul_single]
      simp [Matrix.smul_single]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
    calc _ = P * (Matrix.single s s' (1 : ℂ) * (P * Y * Pᴴ) * Matrix.single s' s 1) * Pᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_smul, Matrix.smul_mul]
  simp only [h, ← Finset.sum_smul, ← Finset.smul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, mul_one]
  rfl

private abbrev KrausIdx (q : ℕ) := Bool × Dbl q × Dbl q

private def krausOp (i : KrausIdx q) : SiteOp q := siteProj q i.1 * Matrix.single i.2.1 i.2.2 1 * siteProj q i.1

private theorem siteE_kraus (hq : 2 ≤ q) (k : Fin n) :
    (siteE k : OpMap n q) = ∑ i : KrausIdx q, (((projDim q i.1)⁻¹ : ℝ) : ℂ) • conjMap (atSite k (krausOp i)) := by
  refine BlockEquilibration.linearMap_ext_prodOp fun X => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, conjMap_atSite]
  rw [prodOp_update_sum, BlockEquilibration.siteE_prodOp, siteCE_eq hq]
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := sum_proj_single (siteProj q b) (X k)
  rw [BlockEquilibration.siteProj_conjTranspose, siteProj_sq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    siteProj_sq] at h
  rw [← h, ← Fintype.sum_prod_type']
  simp only [krausOp, ← Finset.smul_sum]
  push_cast
  rfl

/-- **One-site inequality**: `id ≤ λ · (twirl of the site k)` in the completely positive order, `λ = q²(q²+1)/2`. -/
theorem isCPMap_siteE_sub_id (hq : 2 ≤ q) (k : Fin n) :
    IsCPMap ((twirlConst q : ℂ) • siteE k - LinearMap.id : OpMap n q) := by
  let w : KrausIdx q → ℝ := fun i => (projDim q i.1)⁻¹
  let e : KrausIdx q → ℂ := fun i => projDim q i.1 * star (siteProj q i.1 i.2.1 i.2.2)
  have hne : ∀ b, (projDim q b : ℂ) ≠ 0 := fun b => by exact_mod_cast (projDim_pos hq b).ne'
  have h1 : ∑ i, ((w i : ℂ) * star (e i)) • atSite (n := n) k (krausOp i) = 1 := by
    unfold atSite
    rw [prodOp_update_sum]
    have h : ∑ i, ((w i : ℂ) * star (e i)) • krausOp i = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← BlockEquilibration.sum_siteProj, Fintype.sum_bool]
      have hb : ∀ b, ∑ p : Dbl q × Dbl q, ((w (b, p) : ℂ) * star (e (b, p))) • krausOp (b, p) = siteProj q b := by
        intro b
        have hc : ∀ p : Dbl q × Dbl q, ((w (b, p) : ℂ) * star (e (b, p))) • krausOp (b, p) =
            siteProj q b * Matrix.single p.1 p.2 (siteProj q b p.1 p.2) * siteProj q b := by
          intro p
          have h2 : (w (b, p) : ℂ) * star (e (b, p)) = siteProj q b p.1 p.2 := by
            simp only [w, e, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
            push_cast
            rw [← mul_assoc, inv_mul_cancel₀ (hne b), one_mul]
          rw [h2, krausOp, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
        simp only [hc]
        have hm : ∑ p : Dbl q × Dbl q, Matrix.single p.1 p.2 (siteProj q b p.1 p.2) = siteProj q b :=
          (Fintype.sum_prod_type' fun s s' => Matrix.single s s' (siteProj q b s s')).trans
            (Matrix.matrix_eq_sum_single _).symm
        rw [← Finset.sum_mul, ← Finset.mul_sum, hm, siteProj_sq, siteProj_sq]
      rw [hb, hb]
    rw [h, Function.update_eq_self_iff.2 rfl]
    exact BlockEquilibration.prodOp_one
  have h2 : ∑ i, w i * ‖e i‖ ^ 2 = twirlConst q := by
    have hb : ∀ b, ∑ p : Dbl q × Dbl q, w (b, p) * ‖e (b, p)‖ ^ 2 = projDim q b ^ 2 := by
      intro b
      have hs : ∑ p : Dbl q × Dbl q, ‖siteProj q b p.1 p.2‖ ^ 2 = projDim q b := by
        have ht : (siteProj q b * (siteProj q b)ᴴ).trace = (projDim q b : ℂ) := by
          rw [BlockEquilibration.siteProj_conjTranspose, siteProj_sq, trace_siteProj]
        rw [← Complex.ofReal_inj, ← ht, Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        push_cast
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      have hc : ∀ p : Dbl q × Dbl q, w (b, p) * ‖e (b, p)‖ ^ 2 =
          projDim q b * ‖siteProj q b p.1 p.2‖ ^ 2 := by
        intro p
        have := projDim_pos hq b
        simp only [w, e, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos this]
        field_simp
      simp only [hc]
      rw [← Finset.mul_sum, hs, sq]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hb, hb]
    simp only [projDim, twirlConst, spin, ite_true, Bool.false_eq_true, ite_false]
    ring
  have h := isCPMap_kraus w (fun i => (inv_pos.2 (projDim_pos hq i.1)).le) e (fun i => atSite (n := n) k (krausOp i)) h1
  rw [h2] at h
  rw [siteE_kraus hq]
  exact h

private theorem isCPMap_siteE (hq : 2 ≤ q) (k : Fin n) : IsCPMap (siteE k : OpMap n q) := by
  rw [siteE_kraus hq]
  exact isCPMap_sum _ fun i _ => (isCPMap_conjMap _).smul (inv_pos.2 (projDim_pos hq i.1)).le

/-! ## Untouched sites -/

/-- The diagonal coefficient of `siteCE` is one. -/
private theorem siteCE_diag (hq : 2 ≤ q) : ((q : ℂ) * (q : ℂ) ^ 2 - q) / (q * ((q : ℂ) ^ 2 - 1)) = 1 := by
  have h1 : (q : ℂ) ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  rw [show (q : ℂ) * (q : ℂ) ^ 2 - q = q * ((q : ℂ) ^ 2 - 1) by ring, div_self]
  rw [h1]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (mul_ne_zero
    (sub_ne_zero.2 (by exact_mod_cast (by omega : q ≠ 1))) (by exact_mod_cast Nat.succ_ne_zero q))

private theorem siteCE_one (hq : 2 ≤ q) : siteCE q 1 = 1 := by
  rw [siteCE, mul_one, BlockEquilibration.siteOne_trace, BlockEquilibration.siteSwap_trace, siteCE_diag hq,
    show (q : ℂ) * q - (q : ℂ) ^ 2 = 0 by ring, zero_div, one_smul, zero_smul, add_zero]

private theorem siteCE_swap (hq : 2 ≤ q) : siteCE q (siteSwap q) = siteSwap q := by
  rw [siteCE, BlockEquilibration.siteSwap_mul_self, BlockEquilibration.siteOne_trace,
    BlockEquilibration.siteSwap_trace, siteCE_diag hq, show (q : ℂ) * q - (q : ℂ) ^ 2 = 0 by ring, zero_div,
    one_smul, zero_smul, zero_add]

private theorem siteE_gateMoment (hq : 2 ≤ q) (e : Gate n) {k : Fin n} (hk : k = e.fst ∨ k = e.snd) :
    siteE k ∘ₗ gateMoment e = (gateMoment e : OpMap n q) := by
  refine BlockEquilibration.linearMap_ext_prodOp fun X => ?_
  have h : ∀ Y : SiteOp q, siteCE q Y = Y →
      Function.update (onPair e Y X) k (siteCE q (onPair e Y X k)) = onPair e Y X := by
    intro Y hY
    have hk' : onPair e Y X k = Y := by simp only [onPair, hk, ite_true]
    rw [hk', hY, Function.update_eq_self_iff, hk']
  rw [LinearMap.comp_apply, BlockEquilibration.gateMoment_prodOp hq, map_add, map_smul, map_smul,
    BlockEquilibration.siteE_prodOp, BlockEquilibration.siteE_prodOp, h _ (siteCE_one hq), h _ (siteCE_swap hq)]

/-- A list absorbs the twirl of a site that it touches, also on the output side. -/
theorem siteE_schedMoment (hq : 2 ≤ q) {S : List (Gate n)} {k : Fin n} (hk : ∃ e ∈ S, k = e.fst ∨ k = e.snd) :
    siteE k ∘ₗ schedMoment S = (schedMoment S : OpMap n q) := by
  induction S with
  | nil => obtain ⟨e, he, -⟩ := hk; simp at he
  | cons e S ih =>
    change siteE k ∘ₗ gateMoment e ∘ₗ schedMoment S = gateMoment e ∘ₗ schedMoment S
    by_cases h : k = e.fst ∨ k = e.snd
    · rw [← LinearMap.comp_assoc, siteE_gateMoment hq e h]
    · have hS : ∃ e' ∈ S, k = e'.fst ∨ k = e'.snd := by
        obtain ⟨e', he', h'⟩ := hk
        rcases List.mem_cons.1 he' with rfl | he'
        · exact absurd h' h
        · exact ⟨e', he', h'⟩
      rw [← LinearMap.comp_assoc, ← BlockEquilibration.gateMoment_comm_siteE hq e (by simpa using h),
        LinearMap.comp_assoc, ih hS]

/-- The Haar twirl of every single site. -/
def allTwirl (n q : ℕ) : OpMap n q := (List.finRange n).foldr (fun k L => siteE k ∘ₗ L) LinearMap.id

private theorem twirl_list (hq : 2 ≤ q) (S : List (Edge n)) (l : List (Fin n)) :
    IsCPMap ((((l.map fun k => if k ∈ untouched S then twirlConst q else 1).prod : ℝ) : ℂ) •
      (l.foldr (fun k L => siteE k ∘ₗ L) LinearMap.id ∘ₗ schedMoment (gateList S)) -
      schedMoment (gateList S) : OpMap n q) := by
  have hl : 0 ≤ twirlConst q := by unfold twirlConst; positivity
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Complex.ofReal_one, one_smul, List.foldr_nil, LinearMap.id_comp, sub_self]
    exact isCPMap_zero
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    generalize (l.map fun k => if k ∈ untouched S then twirlConst q else 1).prod = c at ih ⊢
    generalize l.foldr (fun k L => siteE k ∘ₗ L) LinearMap.id = T at ih ⊢
    have h1 := (isCPMap_siteE hq k).comp ih
    by_cases hk : k ∈ untouched S
    · have h2 := (h1.smul hl).add ((isCPMap_siteE_sub_id hq k).comp (isCPMap_schedMoment (q := q) (gateList S)))
      convert h2 using 1
      ext1 Z
      simp only [hk, ite_true, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_sub, map_smul, LinearMap.id_apply]
      push_cast
      module
    · have h3 := siteE_schedMoment hq (touched_gateList hk) (q := q)
      convert h1 using 1
      rw [LinearMap.comp_sub, h3, LinearMap.comp_smul, LinearMap.comp_assoc]
      simp [hk]

/-- **Untouched sites**: `Φ_S ≤ λ^|U| (twirl of every site) ∘ Φ_S`, with `U` the sites that `S` does not touch. -/
theorem isCPMap_twirl_sub (hq : 2 ≤ q) (S : List (Edge n)) :
    IsCPMap (((twirlConst q ^ (untouched S).card : ℝ) : ℂ) • (allTwirl n q ∘ₗ schedMoment (gateList S)) -
      schedMoment (gateList S)) := by
  have h := twirl_list hq S (List.finRange n)
  rw [← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at h
  exact h

/-- After the twirl of every site, a list acts as the measure-and-prepare map with weights `schedKernel`. -/
theorem schedMoment_comp_allTwirl (hq : 2 ≤ q) (S : List (Gate n)) :
    schedMoment S ∘ₗ allTwirl n q = mpMap fun σ τ => schedKernel q S σ τ := by
  ext1 Z
  rw [LinearMap.comp_apply, allTwirl, BlockEquilibration.allSites_expansion hq, map_sum, mpMap_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, BlockEquilibration.schedMoment_Qop hq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [smul_smul, mul_comm]

/-! ## The Haar channel absorbs every gate -/

/-- The swap of the two copies. -/
private def allSwap (n q : ℕ) : Op n q := prodOp fun _ => siteSwap q

/-- The symmetric (`s = 1`) or antisymmetric (`s = -1`) projector of the whole register. -/
private def sectorProj (n q : ℕ) (s : ℝ) : Op n q := (1 / 2 : ℂ) • (1 + (s : ℂ) • allSwap n q)

private theorem sum_sector_Qop {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∑ σ : Config n, (if parity σ = s then (1 : ℂ) else 0) • Qop (q := q) σ = sectorProj n q s := by
  rw [sectorProj, allSwap, ← BlockEquilibration.sum_parity_Qop, ← BlockEquilibration.sum_Qop, Finset.smul_sum,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (if parity σ = s then (1 : ℂ) else 0) = 1 / 2 * (1 + s * parity σ) := by
    rcases hs with rfl | rfl <;> rcases BlockEquilibration.parity_cases σ with h | h <;> rw [h] <;> norm_num
  rw [h]
  module

/-- `π_s(τ)/tr Q_τ`, a function of the sector only. -/
private def sectorCoeff (n q : ℕ) (s : ℝ) : ℂ := ((q : ℂ) ^ (2 * n) * (((1 + s / (q : ℝ) ^ n) / 2 : ℝ) : ℂ))⁻¹

private theorem sectorWeight_mul_qCoeff (hq : 2 ≤ q) (τ : Config n) (Z : Op n q) :
    (sectorWeight (q : ℝ) τ : ℂ) * qCoeff τ Z = sectorCoeff n q (parity τ) * (Qop τ * Z).trace := by
  have hp : ((piWeight (q : ℝ) τ : ℝ) : ℂ) ≠ 0 := by
    have := BlockEquilibration.Qop_trace_ne (n := n) hq τ
    rw [BlockEquilibration.Qop_trace] at this
    exact right_ne_zero_of_mul this
  rw [qCoeff, sectorWeight, BlockEquilibration.sector_sum hq, BlockEquilibration.Qop_trace, sectorCoeff,
    Complex.ofReal_div, mul_inv, div_mul_div_comm, mul_comm (piWeight (q : ℝ) τ : ℂ), mul_div_mul_comm]
  generalize (((1 + parity τ / (q : ℝ) ^ n) / 2 : ℝ) : ℂ) = d
  rw [div_mul_cancel_right₀ hp]
  ring

private theorem haarMap_apply (hq : 2 ≤ q) (Z : Op n q) :
    haarMap n q Z = (sectorCoeff n q 1 * (sectorProj n q 1 * Z).trace) • sectorProj n q 1 +
      (sectorCoeff n q (-1) * (sectorProj n q (-1) * Z).trace) • sectorProj n q (-1) := by
  have h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → (sectorCoeff n q s * (sectorProj n q s * Z).trace) • sectorProj n q s =
      ∑ τ : Config n, ∑ σ : Config n, (if parity τ = s then (1 : ℂ) else 0) • (if parity σ = s then (1 : ℂ) else 0) •
        (sectorCoeff n q s * (Qop τ * Z).trace) • Qop (q := q) σ := by
    intro s hs
    have h2 : (sectorProj n q s * Z).trace =
        ∑ τ : Config n, (if parity τ = s then (1 : ℂ) else 0) * (Qop τ * Z).trace := by
      rw [← sum_sector_Qop hs, Finset.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun τ _ => by rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [h2, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    conv_lhs => rw [← sum_sector_Qop hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [smul_smul]
    congr 1
    ring
  rw [h1 1 (Or.inl rfl), h1 (-1) (Or.inr rfl), haarMap, mpMap_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have h3 : ((sectorKernel (q : ℝ) σ τ : ℝ) : ℂ) * qCoeff τ Z =
      (if parity σ = parity τ then 1 else 0) * (sectorCoeff n q (parity τ) * (Qop τ * Z).trace) := by
    rw [← sectorWeight_mul_qCoeff hq, sectorKernel]
    split_ifs <;> simp
  rw [h3]
  rcases BlockEquilibration.parity_cases τ with h | h <;> rw [h] <;> simp [hne, hne.symm, smul_smul]

private theorem prod_onPair (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) (F : SiteOp q → ℂ) :
    ∏ k, F (onPair e Y X k) = F Y * F Y * ∏ k ∈ (univ.erase e.fst).erase e.snd, F (X k) := by
  have h2 : e.snd ∈ univ.erase e.fst := Finset.mem_erase.2 ⟨e.ne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ e.fst), ← Finset.mul_prod_erase _ _ h2, ← mul_assoc]
  congr 1
  · simp only [onPair, true_or, or_true, ite_true]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 := Finset.ne_of_mem_erase hk
    have hk2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp only [onPair, hk1, hk2, or_self, ite_false]

private theorem prod_ends (e : Gate n) (X : Fin n → SiteOp q) (F : SiteOp q → ℂ) :
    ∏ k, F (X k) = F (X e.fst) * F (X e.snd) * ∏ k ∈ (univ.erase e.fst).erase e.snd, F (X k) := by
  have h2 : e.snd ∈ univ.erase e.fst := Finset.mem_erase.2 ⟨e.ne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ e.fst), ← Finset.mul_prod_erase _ _ h2, ← mul_assoc]

private theorem gateCoeff_sum (hq : 2 ≤ q) (a b : ℂ) :
    gateCoeffA a b q * (q : ℂ) ^ 4 + gateCoeffA b a q * (q : ℂ) ^ 2 = a := by
  have h : (q : ℂ) ^ 2 * ((q : ℂ) ^ 4 - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h3 : (q : ℝ) ^ 2 * ((q : ℝ) ^ 4 - 1) ≠ 0 := by
      have : (1 : ℝ) < (q : ℝ) ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
      exact mul_ne_zero (by positivity) (by linarith)
    exact_mod_cast h3
  rw [gateCoeffA, gateCoeffA, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
  ring

private theorem trace_gateMoment (hq : 2 ≤ q) (e : Gate n) (Z : Op n q) : (gateMoment e Z).trace = Z.trace := by
  have h : Matrix.traceLinearMap (W n q) ℂ ℂ ∘ₗ gateMoment e = Matrix.traceLinearMap (W n q) ℂ ℂ := by
    refine BlockEquilibration.linearMap_ext_prodOp fun X => ?_
    simp only [LinearMap.comp_apply, Matrix.traceLinearMap_apply, BlockEquilibration.gateMoment_prodOp hq,
      Matrix.trace_add, Matrix.trace_smul, BlockEquilibration.prodOp_trace, smul_eq_mul]
    rw [prod_onPair e 1 X Matrix.trace, prod_onPair e (siteSwap q) X Matrix.trace, prod_ends e X Matrix.trace,
      BlockEquilibration.siteOne_trace, BlockEquilibration.siteSwap_trace]
    linear_combination (∏ k ∈ (univ.erase e.fst).erase e.snd, (X k).trace) *
      gateCoeff_sum hq ((X e.fst).trace * (X e.snd).trace)
        ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace)
  exact LinearMap.congr_fun h Z

private theorem trace_swap_gateMoment (hq : 2 ≤ q) (e : Gate n) (Z : Op n q) :
    (allSwap n q * gateMoment e Z).trace = (allSwap n q * Z).trace := by
  have h : Matrix.traceLinearMap (W n q) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (allSwap n q) ∘ₗ gateMoment e =
      Matrix.traceLinearMap (W n q) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (allSwap n q) := by
    refine BlockEquilibration.linearMap_ext_prodOp fun X => ?_
    simp only [LinearMap.comp_apply, Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply,
      BlockEquilibration.gateMoment_prodOp hq, mul_add, mul_smul_comm, allSwap, BlockEquilibration.prodOp_mul,
      Matrix.trace_add, Matrix.trace_smul, BlockEquilibration.prodOp_trace, smul_eq_mul]
    rw [prod_onPair e 1 X fun Y => (siteSwap q * Y).trace, prod_onPair e (siteSwap q) X fun Y => (siteSwap q * Y).trace,
      prod_ends e X fun Y => (siteSwap q * Y).trace, mul_one, BlockEquilibration.siteSwap_mul_self,
      BlockEquilibration.siteOne_trace, BlockEquilibration.siteSwap_trace]
    linear_combination (∏ k ∈ (univ.erase e.fst).erase e.snd, (siteSwap q * X k).trace) *
      gateCoeff_sum hq ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace)
        ((X e.fst).trace * (X e.snd).trace)
  exact LinearMap.congr_fun h Z

private theorem gateMoment_const (hq : 2 ≤ q) (e : Gate n) (Y : SiteOp q)
    (h1 : gateCoeffA (Y.trace * Y.trace) ((siteSwap q * Y).trace * (siteSwap q * Y).trace) q •
        prodOp (onPair e 1 fun _ => Y) +
      gateCoeffA ((siteSwap q * Y).trace * (siteSwap q * Y).trace) (Y.trace * Y.trace) q •
        prodOp (onPair e (siteSwap q) fun _ => Y) = (prodOp fun _ => Y : Op n q)) :
    gateMoment e (prodOp fun _ => Y) = (prodOp fun _ => Y : Op n q) := by
  rw [BlockEquilibration.gateMoment_prodOp hq]
  exact h1

private theorem gateCoeff_vals (hq : 2 ≤ q) :
    gateCoeffA ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) (q * q) q = 1 ∧ gateCoeffA (q * q) ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) q = 0 := by
  have h0 : gateCoeffA (q * q) ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) q = 0 := by
    rw [gateCoeffA, show (q : ℂ) ^ 2 * (q * q) - (q : ℂ) ^ 2 * (q : ℂ) ^ 2 = 0 by ring, zero_div]
  have h := gateCoeff_sum hq ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) (q * q)
  rw [h0, zero_mul, add_zero] at h
  have hq0 : (q : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  refine ⟨mul_right_cancel₀ hq0 ?_, h0⟩
  rw [h]
  ring

private theorem gateMoment_one (hq : 2 ≤ q) (e : Gate n) : gateMoment e (1 : Op n q) = 1 := by
  obtain ⟨h1, h2⟩ := gateCoeff_vals hq
  rw [← BlockEquilibration.prodOp_one]
  refine gateMoment_const hq e 1 ?_
  have h : (onPair e 1 fun _ => (1 : SiteOp q)) = fun _ => 1 := by
    funext k
    simp [onPair]
  rw [mul_one, BlockEquilibration.siteOne_trace, BlockEquilibration.siteSwap_trace, h1, h2, one_smul, zero_smul,
    add_zero, h]

private theorem gateMoment_swap (hq : 2 ≤ q) (e : Gate n) : gateMoment e (allSwap n q) = allSwap n q := by
  obtain ⟨h1, h2⟩ := gateCoeff_vals hq
  refine gateMoment_const hq e (siteSwap q) ?_
  have h : (onPair e (siteSwap q) fun _ => siteSwap q) = fun _ => siteSwap q := by
    funext k
    simp [onPair]
  rw [BlockEquilibration.siteSwap_mul_self, BlockEquilibration.siteOne_trace, BlockEquilibration.siteSwap_trace, h1,
    h2, one_smul, zero_smul, zero_add, h]

private theorem haarMap_comp_gateMoment (hq : 2 ≤ q) (e : Gate n) : haarMap n q ∘ₗ gateMoment e = haarMap n q := by
  ext1 Z
  have h : ∀ s : ℝ, (sectorProj n q s * gateMoment e Z).trace = (sectorProj n q s * Z).trace := fun s => by
    simp only [sectorProj, smul_mul_assoc, add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add, trace_gateMoment hq,
      trace_swap_gateMoment hq]
  rw [LinearMap.comp_apply, haarMap_apply hq, haarMap_apply hq, h, h]

private theorem gateMoment_comp_haarMap (hq : 2 ≤ q) (e : Gate n) : gateMoment e ∘ₗ haarMap n q = haarMap n q := by
  ext1 Z
  have h : ∀ s : ℝ, gateMoment e (sectorProj n q s) = sectorProj n q s := fun s => by
    simp only [sectorProj, map_smul, map_add, gateMoment_one hq, gateMoment_swap hq]
  rw [LinearMap.comp_apply, haarMap_apply hq, map_add, map_smul, map_smul, h, h]

private theorem haarMap_comp_schedMoment (hq : 2 ≤ q) (S : List (Gate n)) :
    haarMap n q ∘ₗ schedMoment S = haarMap n q := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    change haarMap n q ∘ₗ gateMoment e ∘ₗ schedMoment S = _
    rw [← LinearMap.comp_assoc, haarMap_comp_gateMoment hq, ih]

private theorem schedMoment_comp_haarMap (hq : 2 ≤ q) (S : List (Gate n)) :
    schedMoment S ∘ₗ haarMap n q = haarMap n q := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    change gateMoment e ∘ₗ schedMoment S ∘ₗ haarMap n q = _
    rw [ih, gateMoment_comp_haarMap hq]

private theorem sum_prob_complex (X : RandomSchedule n) : ∑ ω, (X.prob ω : ℂ) = 1 := by
  exact_mod_cast X.sum_prob

/-- The Haar channel after a random circuit is the Haar channel. -/
theorem haarMap_comp_channel (hq : 2 ≤ q) (X : RandomSchedule n) : haarMap n q ∘ₗ X.channel q = haarMap n q := by
  ext1 Z
  have h : ∀ S : List (Gate n), haarMap n q (schedMoment S Z) = haarMap n q Z := fun S =>
    LinearMap.congr_fun (haarMap_comp_schedMoment hq S) Z
  simp only [LinearMap.comp_apply, RandomSchedule.channel, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    h, ← Finset.sum_smul, sum_prob_complex, one_smul]

/-- A random circuit after the Haar channel is the Haar channel. -/
theorem channel_comp_haarMap (hq : 2 ≤ q) (X : RandomSchedule n) : X.channel q ∘ₗ haarMap n q = haarMap n q := by
  ext1 Z
  have h : ∀ S : List (Gate n), schedMoment S (haarMap n q Z) = haarMap n q Z := fun S =>
    LinearMap.congr_fun (schedMoment_comp_haarMap hq S) Z
  simp only [LinearMap.comp_apply, RandomSchedule.channel, LinearMap.sum_apply, LinearMap.smul_apply,
    h, ← Finset.sum_smul, sum_prob_complex, one_smul]

private theorem isCPMap_haarMap (hq : 2 ≤ q) : IsCPMap (haarMap n q) :=
  isCPMap_mpMap hq (BlockEquilibration.sectorKernel_nonneg (by exact_mod_cast hq))

/-! ## Composition with a further independent circuit -/

/-- The upper bound is preserved by an independent circuit that runs before. -/
theorem RandomSchedule.MomentLe.append_left (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ}
    (h : X.MomentLe q b) (Y : RandomSchedule n) : (Y.append X).MomentLe q b := by
  rw [momentLe_iff hn hq] at h ⊢
  have := h.comp (Y.isCPMap_channel (q := q))
  rwa [LinearMap.sub_comp, LinearMap.smul_comp, haarMap_comp_channel hq, ← channel_append] at this

/-- The upper bound is preserved by an independent circuit that runs after. -/
theorem RandomSchedule.MomentLe.append_right (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ}
    (h : X.MomentLe q b) (Y : RandomSchedule n) : (X.append Y).MomentLe q b := by
  rw [momentLe_iff hn hq] at h ⊢
  have := (Y.isCPMap_channel (q := q)).comp h
  rwa [LinearMap.comp_sub, LinearMap.comp_smul, channel_comp_haarMap hq, ← channel_append] at this

/-- The lower bound is preserved by an independent circuit that runs before. -/
theorem RandomSchedule.MomentGe.append_left (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {a : ℝ}
    (h : X.MomentGe q a) (Y : RandomSchedule n) : (Y.append X).MomentGe q a := by
  rw [momentGe_iff hn hq] at h ⊢
  have := h.comp (Y.isCPMap_channel (q := q))
  rwa [LinearMap.sub_comp, LinearMap.smul_comp, haarMap_comp_channel hq, ← channel_append] at this

/-- The lower bound is preserved by an independent circuit that runs after. -/
theorem RandomSchedule.MomentGe.append_right (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {a : ℝ}
    (h : X.MomentGe q a) (Y : RandomSchedule n) : (X.append Y).MomentGe q a := by
  rw [momentGe_iff hn hq] at h ⊢
  have := (Y.isCPMap_channel (q := q)).comp h
  rwa [LinearMap.comp_sub, LinearMap.comp_smul, channel_comp_haarMap hq, ← channel_append] at this

/-- The upper bound may be weakened. -/
theorem RandomSchedule.MomentLe.mono (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b b' : ℝ}
    (h : X.MomentLe q b) (hb : b ≤ b') : X.MomentLe q b' := by
  rw [momentLe_iff hn hq] at h ⊢
  convert h.add ((isCPMap_haarMap hq).smul (sub_nonneg.2 hb)) using 1
  push_cast
  module

/-- The lower bound may be weakened. -/
theorem RandomSchedule.MomentGe.mono (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {a a' : ℝ}
    (h : X.MomentGe q a) (ha : a' ≤ a) : X.MomentGe q a' := by
  rw [momentGe_iff hn hq] at h ⊢
  convert h.add ((isCPMap_haarMap hq).smul (sub_nonneg.2 ha)) using 1
  push_cast
  module

/-! ## From the sign chain to the circuit -/

private theorem mean_kernel_parity (hq : 2 ≤ q) (X : RandomSchedule n) {σ τ : Config n} (h : parity σ ≠ parity τ) :
    X.mean (fun S => schedKernel q (gateList S) σ τ) = 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  simp only [BlockEquilibration.sched_parity hq' _ h, RandomSchedule.mean_const]

private theorem channel_comp_allTwirl (hq : 2 ≤ q) (X : RandomSchedule n) :
    X.channel q ∘ₗ allTwirl n q = mpMap fun σ τ => X.mean fun S => schedKernel q (gateList S) σ τ := by
  have h : ∀ S : List (Edge n), schedMoment (gateList S) ∘ₗ allTwirl n q =
      mpMap fun σ τ => schedKernel q (gateList S) σ τ := fun S => schedMoment_comp_allTwirl hq _
  calc X.channel q ∘ₗ allTwirl n q
      = ∑ ω, (X.prob ω : ℂ) • (schedMoment (gateList (X.sched ω)) ∘ₗ allTwirl n q) := by
        ext1 Z
        simp only [RandomSchedule.channel, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = _ := by
        simp only [h, mpMap_smul, mpMap_sum, RandomSchedule.mean]

/-- **Upper side.** `X₀` runs first. If the mean sign kernel of `X₁` is at most `(1 + dev) π_s(τ)` and the mean of
`λ^(number of sites untouched by X₀)` is at most `1 + dev'`, then the two-copy channel of `X₀` followed by `X₁` is at
most `(1 + dev)(1 + dev')` times the Haar one. -/
theorem momentLe_append_of_kernel (hn : 1 ≤ n) (hq : 2 ≤ q) (X₀ X₁ : RandomSchedule n) {dev dev' : ℝ}
    (hdev : 0 ≤ dev)
    (h₁ : ∀ σ τ : Config n, parity σ = parity τ →
      X₁.mean (fun S => schedKernel q (gateList S) σ τ) ≤ (1 + dev) * sectorWeight q τ)
    (h₀ : X₀.mean (fun S => twirlConst q ^ (untouched S).card) ≤ 1 + dev') :
    (X₀.append X₁).MomentLe q ((1 + dev) * (1 + dev')) := by
  have hl : 0 ≤ twirlConst q := by unfold twirlConst; positivity
  have hchain : IsCPMap (((1 + dev : ℝ) : ℂ) • haarMap n q - X₁.channel q ∘ₗ allTwirl n q) := by
    rw [channel_comp_allTwirl hq, haarMap, mpMap_smul, mpMap_sub]
    refine isCPMap_mpMap hq fun σ τ => ?_
    unfold sectorKernel
    split_ifs with h
    · exact sub_nonneg.2 (h₁ σ τ h)
    · rw [mean_kernel_parity hq X₁ h]
      simp
  have hω : ∀ S : List (Edge n), IsCPMap (((twirlConst q ^ (untouched S).card * (1 + dev) : ℝ) : ℂ) • haarMap n q -
      X₁.channel q ∘ₗ schedMoment (gateList S)) := by
    intro S
    have a := (X₁.isCPMap_channel (q := q)).comp (isCPMap_twirl_sub hq S)
    have b := (hchain.comp (isCPMap_schedMoment (gateList S))).smul (pow_nonneg hl (untouched S).card)
    convert a.add b using 1
    rw [LinearMap.sub_comp, LinearMap.smul_comp, haarMap_comp_schedMoment hq, LinearMap.comp_sub, LinearMap.comp_smul,
      LinearMap.comp_assoc]
    push_cast
    module
  rw [momentLe_iff hn hq, RandomSchedule.channel_append]
  have hsum := isCPMap_sum Finset.univ fun ω _ => (hω (X₀.sched ω)).smul (X₀.prob_nonneg ω)
  have hrest := (isCPMap_haarMap (n := n) hq).smul
    (mul_nonneg (by linarith : 0 ≤ 1 + dev) (sub_nonneg.2 h₀))
  convert hsum.add hrest using 1
  have hm : ∑ ω, (X₀.prob ω : ℂ) • (((twirlConst q ^ (untouched (X₀.sched ω)).card * (1 + dev) : ℝ) : ℂ) • haarMap n q -
      X₁.channel q ∘ₗ schedMoment (gateList (X₀.sched ω))) =
      ((X₀.mean (fun S => twirlConst q ^ (untouched S).card) * (1 + dev) : ℝ) : ℂ) • haarMap n q -
        X₁.channel q ∘ₗ X₀.channel q := by
    ext1 Z
    have hc : X₀.channel q Z = ∑ ω, (X₀.prob ω : ℂ) • schedMoment (gateList (X₀.sched ω)) Z := by
      simp only [RandomSchedule.channel, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sub,
      Finset.sum_sub_distrib, hc, map_sum, map_smul, smul_smul, ← Finset.sum_smul,
      RandomSchedule.mean]
    congr 2
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hm]
  push_cast
  module

/-- **Lower side.** If the sign kernel of every list `S` is at least `p S τ · π_s(τ)`, with `p S = 0` for lists that
leave a site untouched, and the mean of `p · τ` is at least `1 - dev`, then the two-copy channel is at least `1 - dev`
times the Haar one. -/
theorem momentGe_of_kernel (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) (p : List (Edge n) → Config n → ℝ) {dev : ℝ}
    (hp : ∀ S (σ τ : Config n), parity σ = parity τ → p S τ * sectorWeight q τ ≤ schedKernel q (gateList S) σ τ)
    (hu : ∀ S, (untouched S).Nonempty → ∀ τ, p S τ = 0)
    (hmean : ∀ τ, 1 - dev ≤ X.mean fun S => p S τ) : X.MomentGe q (1 - dev) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hω : ∀ S : List (Edge n), IsCPMap (schedMoment (gateList S) -
      mpMap fun σ τ => p S τ * sectorKernel (q : ℝ) σ τ : OpMap n q) := by
    intro S
    rcases Finset.eq_empty_or_nonempty (untouched S) with h | h
    · rw [schedMoment_eq_mpMap hq h, mpMap_sub]
      refine isCPMap_mpMap hq fun σ τ => sub_nonneg.2 ?_
      unfold sectorKernel
      split_ifs with hst
      · exact hp S σ τ hst
      · rw [BlockEquilibration.sched_parity hq' _ hst, mul_zero]
    · have h0 : (mpMap fun σ τ => p S τ * sectorKernel (q : ℝ) σ τ : OpMap n q) = 0 := by
        ext1 Z
        simp [mpMap_apply, hu S h]
      rw [h0, sub_zero]
      exact isCPMap_schedMoment _
  have hsum := isCPMap_sum Finset.univ fun ω _ => (hω (X.sched ω)).smul (X.prob_nonneg ω)
  have hrest : IsCPMap
      (mpMap (fun σ τ => (X.mean (fun S => p S τ) - (1 - dev)) * sectorKernel (q : ℝ) σ τ) : OpMap n q) :=
    isCPMap_mpMap hq fun σ τ =>
      mul_nonneg (sub_nonneg.2 (hmean τ)) (BlockEquilibration.sectorKernel_nonneg hq' σ τ)
  rw [momentGe_iff hn hq]
  convert hsum.add hrest using 1
  simp only [smul_sub, Finset.sum_sub_distrib, mpMap_smul, mpMap_sum]
  rw [haarMap, mpMap_smul, RandomSchedule.channel, sub_add, mpMap_sub]
  congr 2
  funext σ τ
  simp only [RandomSchedule.mean, sub_mul, Finset.sum_mul, mul_assoc]
  ring

/-! ## The number of untouched sites -/

private theorem untouched_append (S T : List (Edge n)) : untouched (S ++ T) = untouched S ∩ untouched T := by
  ext k
  simp only [mem_untouched, Finset.mem_inter, List.mem_append, or_imp, forall_and]
  tauto

/-- `P(no site of A is touched)`. -/
private def missProb (B : RandomSchedule n) (A : Finset (Fin n)) : ℝ :=
  B.mean fun S => if A ⊆ untouched S then 1 else 0

private theorem missProb_nonneg (B : RandomSchedule n) (A : Finset (Fin n)) : 0 ≤ missProb B A :=
  B.mean_nonneg fun S => by split_ifs <;> norm_num

private theorem missProb_le_one (B : RandomSchedule n) (A : Finset (Fin n)) : missProb B A ≤ 1 := by
  rw [← B.mean_const 1]
  exact B.mean_mono fun S => by split_ifs <;> norm_num

private theorem missProb_concat_cons (B : RandomSchedule n) (Bs : List (RandomSchedule n)) (A : Finset (Fin n)) :
    missProb (RandomSchedule.concat (B :: Bs)) A = missProb B A * missProb (RandomSchedule.concat Bs) A := by
  unfold missProb
  rw [RandomSchedule.mean_concat_cons, mul_comm, ← RandomSchedule.mean_const_mul]
  congr 1
  funext S
  rw [mul_comm, ← RandomSchedule.mean_const_mul]
  congr 1
  funext T
  rw [untouched_append]
  by_cases h1 : A ⊆ untouched S <;> by_cases h2 : A ⊆ untouched T <;> simp [Finset.subset_inter_iff, h1, h2]

private theorem missProb_concat_le {P : RandomSchedule n → Prop} {A : Finset (Fin n)} {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (hP : ∀ B, P B → missProb B A ≤ c) :
    ∀ (Bs : List (RandomSchedule n)) (R : ℕ), R ≤ countBlocks P Bs → missProb (RandomSchedule.concat Bs) A ≤ c ^ R
  | [], R, hR => by
    have : R = 0 := by simpa [countBlocks] using hR
    rw [this, pow_zero]
    exact missProb_le_one _ _
  | B :: Bs, R, hR => by
    rw [missProb_concat_cons]
    by_cases hB : P B
    · cases R with
      | zero =>
        rw [pow_zero]
        rw [← missProb_concat_cons]
        exact missProb_le_one _ _
      | succ R =>
        have hR' : R ≤ countBlocks P Bs := by
          simp only [countBlocks, List.countP_cons, hB, decide_true, ite_true] at hR ⊢
          omega
        rw [pow_succ']
        exact mul_le_mul (hP B hB) (missProb_concat_le h0 h1 hP Bs R hR') (missProb_nonneg _ _) h0
    · have hR' : R ≤ countBlocks P Bs := by
        simpa [countBlocks, List.countP_cons, hB] using hR
      calc missProb B A * missProb (RandomSchedule.concat Bs) A ≤ 1 * c ^ R :=
            mul_le_mul (missProb_le_one _ _) (missProb_concat_le h0 h1 hP Bs R hR') (missProb_nonneg _ _) zero_le_one
        _ = c ^ R := one_mul _

/-- A block with joint crossing rate `κ` leaves a set `A` of sites, not all of them, untouched with probability at most
`(1 - κ)^|A|`. -/
private theorem missProb_le_of_crossesJointly {B : RandomSchedule n} {κ : ℝ} (h : B.CrossesJointly κ)
    {A : Finset (Fin n)} (hA : A ≠ univ) : missProb B A ≤ (1 - κ) ^ A.card := by
  classical
  have hinj : Function.Injective fun k : Fin n => ({k} : Finset (Fin n)) := Finset.singleton_injective
  have h1 := h (A.image fun k => {k}) (by simp) (by
    intro s hs t ht hst
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hs ht
    obtain ⟨a, -, rfl⟩ := hs
    obtain ⟨b, -, rfl⟩ := ht
    simpa [Function.onFun] using fun hab : a = b => hst (by rw [hab])) (by
    rw [Finset.image_biUnion]
    simpa using hA)
  rw [Finset.card_image_of_injective _ hinj] at h1
  refine le_trans (B.mean_mono fun S => ?_) h1
  have hiff : (∃ A' ∈ A.image fun k => ({k} : Finset (Fin n)), ∃ e ∈ S, IsConflict A' e) ↔ ¬ A ⊆ untouched S := by
    simp only [Finset.exists_mem_image, Finset.not_subset, mem_untouched, not_forall]
    refine exists_congr fun k => and_congr_right fun _ => exists_congr fun e => ?_
    have := e.2
    simp only [IsConflict, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h | h⟩
      · exact ⟨he, fun h' => h'.1 h.1⟩
      · exact ⟨he, fun h' => h'.2 h.2⟩
    · rintro ⟨he, h'⟩
      refine ⟨he, ?_⟩
      by_cases h1 : e.1.1 = k
      · exact Or.inl ⟨h1, fun h2 => this (h1.trans h2.symm)⟩
      · exact Or.inr ⟨h1, by_contra fun h2 => h' ⟨h1, h2⟩⟩
  by_cases hs : A ⊆ untouched S
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hiff.1 h' hs))]
    simp [hs]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hs))]
    simp [hs]

private theorem mean_pow_untouched_eq (B : RandomSchedule n) (μ : ℝ) :
    B.mean (fun S => (1 + μ) ^ (untouched S).card) = ∑ A : Finset (Fin n), μ ^ A.card * missProb B A := by
  unfold missProb
  simp only [← RandomSchedule.mean_const_mul]
  rw [← RandomSchedule.mean_sum]
  congr 1
  funext S
  rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow μ 1]
  simp only [one_pow, mul_one, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **Untouched sites of `R₀` good blocks.** If `R₀` of the independent blocks satisfy `CrossesJointly κ`,
`ρ = (1-κ)^R₀`, `μ ≥ 0` and `μ ρ ≤ 1`, then the mean of `(1 + μ)^(number of untouched sites)` is at most
`exp(n μ ρ) + μ² ρ`. -/
theorem mean_pow_untouched_le (hn : 2 ≤ n) {κ μ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hμ : 0 ≤ μ)
    (Bs : List (RandomSchedule n)) (R₀ : ℕ) (hR : R₀ ≤ countBlocks (RandomSchedule.CrossesJointly κ) Bs)
    (hρ : μ * (1 - κ) ^ R₀ ≤ 1) :
    (RandomSchedule.concat Bs).mean (fun S => (1 + μ) ^ (untouched S).card) ≤
      Real.exp (n * μ * (1 - κ) ^ R₀) + μ ^ 2 * (1 - κ) ^ R₀ := by
  have hk0 : 0 ≤ 1 - κ := sub_nonneg.2 h1
  have hk1 : 1 - κ ≤ 1 := by linarith
  have hmiss : ∀ (A : Finset (Fin n)) (m : ℕ),
      (∀ B : RandomSchedule n, B.CrossesJointly κ → missProb B A ≤ (1 - κ) ^ m) →
      missProb (RandomSchedule.concat Bs) A ≤ ((1 - κ) ^ R₀) ^ m := fun A m h => by
    rw [← pow_mul, mul_comm, pow_mul]
    exact missProb_concat_le (pow_nonneg hk0 _) (pow_le_one₀ hk0 hk1) h Bs R₀ hR
  have hρ0 : 0 ≤ (1 - κ) ^ R₀ := pow_nonneg hk0 _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (1 - κ) ^ R₀ := ⟨_, rfl⟩
  rw [← hρdef] at hmiss hρ hρ0 ⊢
  rw [mean_pow_untouched_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (univ : Finset (Fin n))), add_comm]
  refine add_le_add ?_ ?_
  · calc ∑ A ∈ univ.erase (univ : Finset (Fin n)), μ ^ A.card * missProb (RandomSchedule.concat Bs) A
        ≤ ∑ A ∈ univ.erase (univ : Finset (Fin n)), (μ * ρ) ^ A.card := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hmiss A _ fun B hB =>
            missProb_le_of_crossesJointly hB (Finset.ne_of_mem_erase hA)) (pow_nonneg hμ _)
      _ ≤ ∑ A : Finset (Fin n), (μ * ρ) ^ A.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = (μ * ρ + 1) ^ n := by
          have h := Finset.sum_pow_mul_eq_add_pow (μ * ρ) 1 (univ : Finset (Fin n))
          simpa using h
      _ ≤ Real.exp (μ * ρ) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp (n * μ * ρ) := by rw [← Real.exp_nat_mul, mul_assoc]
  · have hlt : 0 < n := by omega
    have hA : missProb (RandomSchedule.concat Bs) univ ≤ ρ ^ (n - 1) := by
      refine hmiss _ _ fun B hB => ?_
      let k : Fin n := ⟨0, hlt⟩
      have h2 := missProb_le_of_crossesJointly hB (A := univ.erase k) (by simp)
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at h2
      refine le_trans (B.mean_mono fun S => ?_) h2
      by_cases h3 : univ ⊆ untouched S
      · rw [ite_eq_left h3, ite_eq_left ((Finset.erase_subset _ _).trans h3)]
      · rw [ite_eq_right h3]
        split_ifs <;> norm_num
    rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    calc μ ^ (m + 2) * missProb (RandomSchedule.concat Bs) univ ≤ μ ^ (m + 2) * ρ ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hA (pow_nonneg hμ _)
      _ = (μ * ρ) ^ m * (μ ^ 2 * ρ) := by ring
      _ ≤ 1 * (μ ^ 2 * ρ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hρ) (by positivity)
      _ = μ ^ 2 * ρ := one_mul _

/-- `mean_pow_untouched_le` with `1 + μ = λ = q²(q²+1)/2`, in the form used by `momentLe_append_of_kernel`. -/
theorem mean_twirlConst_pow_untouched_le (hn : 2 ≤ n) (hq : 2 ≤ q) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (Bs : List (RandomSchedule n)) (R₀ : ℕ) (hR : R₀ ≤ countBlocks (RandomSchedule.CrossesJointly κ) Bs)
    (hρ : (twirlConst q - 1) * (1 - κ) ^ R₀ ≤ 1) :
    (RandomSchedule.concat Bs).mean (fun S => twirlConst q ^ (untouched S).card) ≤
      Real.exp (n * (twirlConst q - 1) * (1 - κ) ^ R₀) + (twirlConst q - 1) ^ 2 * (1 - κ) ^ R₀ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ : 0 ≤ twirlConst q - 1 := by
    have : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    unfold twirlConst
    nlinarith
  have h := mean_pow_untouched_le hn h0 h1 hμ Bs R₀ hR hρ
  rwa [show 1 + (twirlConst q - 1) = twirlConst q by ring] at h

end StrongDesign
