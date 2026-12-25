import Designs.KCopies.HilbertSchmidt.Sweep
import RqcLean.Channel.HSToTotalVariation
import Designs.Graphs.ReverseSweeps
import RqcLean.Channel.PullTwirl
import Designs.KCopies.Averages.TotalVariation

/-!
# Local approximation of a block twirl by repeated sweeps

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, packages 2–4. A block `B` of `b = |B| ≥ 2` sites carries a sweep `T`
(`IsBlockSweep g B T`: gates inside `B`, connecting `B`, each gate touching at most `g` later and `g` earlier gates).
Then `s` repetitions of `T` approximate the region twirl `regionCE B` on states, in total variation over POVM tests,
in every sector `(p, p')` with `p + p' ≤ k` and for every reference (`LocalApprox`):

  `localErr q k b g Δ s = √N · N · λ^s`,  `N = q^{k b}`,  `λ = localRate g Δ = (1 + Δ² / (2 g²))^{−1/2}`.

Route. Number the sites of `B` by `σ : Fin b ↪ Fin n` and pull `T` back to a `g`-sweep `T'` of the `b`-site register
(`IsGSweep g T'`). Under `regEquiv σ`, the register `PReg n q p p' × α` is `PReg b q p p' × RestReg` and the gate and
region twirls become the gate twirls and the global twirl of the `b`-site register with reference `RestReg`
(`pullMap_gateCE_mapEdge`, `pullMap_regionCE`). On the `b`-site register `D = chanList (T'^s) − haarCE` is natural in
the reference (`chanList_natural`, `haarCE_natural`), traceless, and contracts the Hilbert–Schmidt norm by `λ^s`
with any reference (`hsN_sweeps_sub_haarCE_le`), so `tv_le_of_natural` gives the bound with `N = q^{b(p+p')} ≤ q^{kb}`.
The sector `p + p' = 0` is trivial (every twirl is the identity).

## Main definitions

* `LocalApprox`, `IsBlockSweep`: the two notions above;
* `localRate g Δ = √(sweepRate g Δ)`, `localErr q k b g Δ s = √(q^{kb}) · q^{kb} · localRate g Δ ^ s`.

## Main results

* **`localApprox_sweeps`**: `LocalApprox q k B (T^s) (localErr q k |B| g Δ s)`;
* **`localApprox_sweeps_reverse`**: the same for the reversed sweep `T.reverse`;
* **`localErr_le_of_sweeps`**: `localErr q k b g Δ s ≤ δ` once
  `s ≥ (3 k b ln q + 2 ln(1/δ)) / ln(1 + Δ²/(2g²))`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Block sweeps and local approximation -/

section BlockSweep

variable {n q : ℕ}

/-- The gate list `l` approximates the region twirl on `B` to within `δ` on states, in every sector of order at
most `k` and for every reference. -/
def LocalApprox (q k : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (δ : ℝ) : Prop :=
  ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
    ChanTvLe (chanList (q := q) p p' α l) (regionCE (q := q) p p' α B) δ

/-- A sweep of the block `B`: every gate of `T` lies in `B`, the gates connect all sites of `B`, and every gate shares
a site with at most `g` later and at most `g` earlier gates of `T` (repeats counted separately). -/
def IsBlockSweep (g : ℕ) (B : Finset (Fin n)) (T : List (Edge n)) : Prop :=
  (∀ e ∈ T, e.1.1 ∈ B ∧ e.1.2 ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ B, (gateGraph T).Reachable x y) ∧
    ∀ i : Fin T.length,
      (Finset.univ.filter fun j : Fin T.length => i < j ∧ Touches (T.get i) (T.get j)).card ≤ g ∧
      (Finset.univ.filter fun j : Fin T.length => j < i ∧ Touches (T.get i) (T.get j)).card ≤ g

end BlockSweep

/-- The contraction factor of one sweep in Hilbert–Schmidt norm: `(1 + Δ² / (2 g²))^{−1/2}`. -/
def localRate (g : ℕ) (Δ : ℝ) : ℝ := Real.sqrt (sweepRate g Δ)

/-- The local error after `s` sweeps of a block of `b` sites: `√N · N · λ^s` with `N = q^{k b}`. -/
def localErr (q k b g : ℕ) (Δ : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt ((q : ℝ) ^ (k * b)) * (q : ℝ) ^ (k * b) * localRate g Δ ^ s

theorem sweepRate_nonneg (g : ℕ) (Δ : ℝ) : 0 ≤ sweepRate g Δ := by
  unfold sweepRate
  positivity

theorem localRate_nonneg (g : ℕ) (Δ : ℝ) : 0 ≤ localRate g Δ := Real.sqrt_nonneg _

theorem localErr_nonneg (q k b g : ℕ) (Δ : ℝ) (s : ℕ) : 0 ≤ localErr q k b g Δ s := by
  unfold localErr
  have := localRate_nonneg g Δ
  positivity

/-! ## The sector `p + p' = 0` -/

section Zero

variable {n q : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

theorem parRep_zero_zero (U : Matrix (Reg n q) (Reg n q) ℂ) : parRep (n := n) 0 0 U = 1 := by
  ext x y
  obtain rfl : x = y := Subsingleton.elim x y
  simp [parRep]

theorem gateCE_zero (e : Edge n) (X : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) :
    gateCE 0 0 α e X = X := by
  rw [gateCE, Rqc.groupTwirl_apply]
  simp only [coe_parRepA_comp_gateRep, parRep_zero_zero, one_kronecker_one, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_one]
  exact Rqc.mint_const _ X

theorem regionCE_zero (B : Finset (Fin n)) (X : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) :
    regionCE 0 0 α B X = X := by
  rw [regionCE, Rqc.groupTwirl_apply]
  simp only [ContinuousMonoidHom.comp_toFun, coe_parRepA, parRep_zero_zero, one_kronecker_one,
    Matrix.one_mul, Matrix.mul_one, conjTranspose_one]
  exact Rqc.mint_const _ X

theorem chanList_zero (l : List (Edge n)) (X : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) :
    chanList 0 0 α l X = X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, ih, gateCE_zero]

end Zero

/-! ## Naturality in the reference -/

section Natural

theorem mint_conj_rect {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) {F : Ω → Matrix κ κ ℂ} (hF : Continuous F) :
    Rqc.mint μ (fun x => A * F x * Aᴴ) = A * Rqc.mint μ F * Aᴴ := by
  ext i j
  simp only [Rqc.mint, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  have hI : ∀ (l k : κ), Integrable (fun x => A i k * F x k l * Aᴴ l j) μ := fun l k =>
    Rqc.integrable_of_continuous μ ((continuous_const.mul (hF.matrix_elem k l)).mul continuous_const)
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hI l k]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => hI l k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {κ β γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- A twirl over operators `R(g) ⊗ 1` commutes with `Z ↦ (1 ⊗ V) Z (1 ⊗ V)ᴴ` for every `V : C^γ → C^β`. -/
theorem groupTwirl_kron_natural (π₁ : G →ₜ* unitaryGroup (κ × β) ℂ) (π₂ : G →ₜ* unitaryGroup (κ × γ) ℂ)
    (R : G → Matrix κ κ ℂ) (h₁ : ∀ g, (π₁ g : Matrix (κ × β) (κ × β) ℂ) = R g ⊗ₖ (1 : Matrix β β ℂ))
    (h₂ : ∀ g, (π₂ g : Matrix (κ × γ) (κ × γ) ℂ) = R g ⊗ₖ (1 : Matrix γ γ ℂ)) (V : Matrix β γ ℂ)
    (Z : Matrix (κ × γ) (κ × γ) ℂ) :
    Rqc.groupTwirl μ π₁ (((1 : Matrix κ κ ℂ) ⊗ₖ V) * Z * ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix κ κ ℂ) ⊗ₖ V) * Rqc.groupTwirl μ π₂ Z * ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ := by
  have hF : Continuous fun g => (π₂ g : Matrix (κ × γ) (κ × γ) ℂ) * Z * (π₂ g : Matrix (κ × γ) (κ × γ) ℂ)ᴴ :=
    ((Rqc.continuous_rep _).matrix_mul continuous_const).matrix_mul (Rqc.continuous_rep _).matrix_conjTranspose
  rw [Rqc.groupTwirl_apply, Rqc.groupTwirl_apply, ← mint_conj_rect μ _ hF]
  congr 1
  funext g
  set W : Matrix (κ × β) (κ × γ) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ V
  have hc : (π₁ g : Matrix (κ × β) (κ × β) ℂ) * W = W * (π₂ g : Matrix (κ × γ) (κ × γ) ℂ) := by
    rw [h₁, h₂, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  calc (π₁ g : Matrix (κ × β) (κ × β) ℂ) * (W * Z * Wᴴ) * (π₁ g : Matrix (κ × β) (κ × β) ℂ)ᴴ
      = ((π₁ g : Matrix (κ × β) (κ × β) ℂ) * W) * Z * ((π₁ g : Matrix (κ × β) (κ × β) ℂ) * W)ᴴ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (W * (π₂ g : Matrix (κ × γ) (κ × γ) ℂ)) * Z * (W * (π₂ g : Matrix (κ × γ) (κ × γ) ℂ))ᴴ := by rw [hc]
    _ = W * ((π₂ g : Matrix (κ × γ) (κ × γ) ℂ) * Z * (π₂ g : Matrix (κ × γ) (κ × γ) ℂ)ᴴ) * Wᴴ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]

variable {n q : ℕ} (p p' : ℕ)

theorem gateCE_natural (e : Edge n) (V : Matrix β γ ℂ) (Z : Matrix (PReg n q p p' × γ) (PReg n q p p' × γ) ℂ) :
    gateCE p p' β e (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * gateCE p p' γ e Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ :=
  groupTwirl_kron_natural _ _ _ (fun u : UG (Fin q × Fin q) => parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))
    (fun _ => rfl) (fun _ => rfl) V Z

theorem haarCE_natural (V : Matrix β γ ℂ) (Z : Matrix (PReg n q p p' × γ) (PReg n q p p' × γ) ℂ) :
    haarCE p p' β (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * haarCE p p' γ Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ :=
  groupTwirl_kron_natural _ _ _ (fun U : UG (Reg n q) => parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ))
    (fun _ => rfl) (fun _ => rfl) V Z

theorem chanList_natural (l : List (Edge n)) (V : Matrix β γ ℂ)
    (Z : Matrix (PReg n q p p' × γ) (PReg n q p p' × γ) ℂ) :
    chanList p p' β l (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * chanList p p' γ l Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, gateCE_natural, ih]

end Natural

/-! ## Transport of a block to the `b`-site register -/

section Transport

variable {n b q : ℕ} (σ : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem pullMap_gateCE_mapEdge (e : Edge b) :
    Rqc.pullMap (regEquiv σ p p' α).symm (gateCE (q := q) p p' α (mapEdge σ e)) =
      gateCE p p' (RestReg σ p p' α q) e := by
  rw [gateCE, Rqc.pullMap_groupTwirl, gateCE]
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ (fun u => ⟨u, ?_⟩) (fun u => ⟨u, ?_⟩) X
  · rw [Rqc.coe_pullRep, coe_parRepA_comp_gateRep, coe_parRepA_comp_gateRep]
    exact parRep_kron_one_submatrix σ p p' α _ _ (embedGate_mapEdge_apply σ e _)
  · rw [Rqc.coe_pullRep, coe_parRepA_comp_gateRep, coe_parRepA_comp_gateRep]
    exact (parRep_kron_one_submatrix σ p p' α _ _ (embedGate_mapEdge_apply σ e _)).symm

theorem pullMap_regionCE {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, σ j = k) :
    Rqc.pullMap (regEquiv σ p p' α).symm (regionCE (q := q) p p' α B) = haarCE p p' (RestReg σ p p' α q) := by
  rw [regionCE_eq_blockTwirl σ hB, blockTwirl, Rqc.pullMap_groupTwirl, haarCE]
  have key : ∀ U : UG (Reg b q), (Rqc.pullRep (regEquiv σ p p' α).symm (blockRep σ p p' α) U :
      Matrix (PReg b q p p' × RestReg σ p p' α q) (PReg b q p p' × RestReg σ p p' α q) ℂ) =
      (parRepA p p' (RestReg σ p p' α q) U : Matrix _ _ ℂ) := by
    intro U
    rw [Rqc.coe_pullRep, coe_parRepA]
    show (blockMat σ p p' α (U : Matrix (Reg b q) (Reg b q) ℂ)).submatrix _ _ = _
    rw [blockMat, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  exact LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ (fun U => ⟨U, key U⟩) (fun U => ⟨U, (key U).symm⟩) X

theorem pullMap_chanList_map (l : List (Edge b)) :
    Rqc.pullMap (regEquiv σ p p' α).symm (chanList (q := q) p p' α (l.map (mapEdge σ))) =
      chanList p p' (RestReg σ p p' α q) l := by
  induction l with
  | nil =>
    refine LinearMap.ext fun X => ?_
    rw [List.map_nil, Rqc.pullMap_apply]
    show (X.submatrix _ _).submatrix _ _ = X
    rw [submatrix_submatrix, Equiv.symm_symm, Equiv.self_comp_symm, submatrix_id_id]
  | cons e l ih =>
    have h1 : chanList (q := q) p p' α ((e :: l).map (mapEdge σ)) =
        chanList p p' α (l.map (mapEdge σ)) ∘ₗ gateCE p p' α (mapEdge σ e) := rfl
    have h2 : chanList (q := q) p p' (RestReg σ p p' α q) (e :: l) =
        chanList p p' (RestReg σ p p' α q) l ∘ₗ gateCE p p' (RestReg σ p p' α q) e := rfl
    rw [h1, h2, Rqc.pullMap_comp, ih, pullMap_gateCE_mapEdge]

end Transport

/-! ## Total variation is invariant under relabelling -/

theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (A : Matrix ι ι ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i => A i i

theorem tvLe_of_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {A B : Matrix ι ι ℂ} {δ : ℝ} (h : TvLe (A.submatrix e e) (B.submatrix e e) δ) : TvLe A B δ := by
  intro Ω _ M hM hsum
  have hsum' : ∑ o, (M o).submatrix e e = 1 := by
    rw [← submatrix_one_equiv e, ← hsum]
    ext i j
    simp [Matrix.sum_apply]
  have h' := h Ω (fun o => (M o).submatrix e e) (fun o => (hM o).submatrix e) hsum'
  simpa only [submatrix_mul_equiv, trace_submatrix_equiv] using h'

/-! ## The local approximation -/

section Main

variable {n q k g : ℕ} {Δ : ℝ}

theorem card_preg_le (hq : 1 ≤ q) {b p p' : ℕ} (hpk : p + p' ≤ k) :
    (Fintype.card (PReg b q p p') : ℝ) ≤ (q : ℝ) ^ (k * b) := by
  have hc : (Fintype.card (PReg b q p p') : ℝ) = (q : ℝ) ^ (b * (p + p')) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hc]
  exact pow_le_pow_right₀ (by exact_mod_cast hq) (by rw [mul_comm k b]; exact Nat.mul_le_mul_left b hpk)

theorem localRate_pow_sq (g : ℕ) (Δ : ℝ) (s : ℕ) : (localRate g Δ ^ s) ^ 2 = sweepRate g Δ ^ s := by
  rw [← pow_mul, mul_comm, pow_mul, localRate, Real.sq_sqrt (sweepRate_nonneg g Δ)]

/-- **The local approximation for a pulled-back sweep.** If `σ` numbers the sites of `B` and `T'` is a `g`-sweep of
the `b`-site register, then `s` repetitions of the image of `T'` approximate `regionCE B` to `localErr q k b g Δ s`. -/
theorem localApprox_of_pullback (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hg : 1 ≤ g) {b : ℕ}
    (hb : 2 ≤ b) (σ : Fin b ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, σ j = k) {T' : List (Edge b)}
    (hT' : IsGSweep g T') (s : ℕ) :
    LocalApprox q k B (List.replicate s (T'.map (mapEdge σ))).flatten (localErr q k b g Δ s) := by
  intro p p' hpk α _ _ ρ hρ
  rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := ⟨by omega, by omega⟩
    rw [chanList_zero, regionCE_zero]
    intro Ω _ M _ _
    simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
    exact localErr_nonneg q k b g Δ s
  set L := (List.replicate s T').flatten
  have hL : (List.replicate s (T'.map (mapEdge σ))).flatten = L.map (mapEdge σ) := by
    rw [List.map_flatten, List.map_replicate]
  rw [hL]
  refine tvLe_of_submatrix (regEquiv σ p p' α).symm ?_
  set ρ' := ρ.submatrix (regEquiv σ p p' α).symm (regEquiv σ p p' α).symm
  have hpull : ∀ E : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      (E ρ).submatrix (regEquiv σ p p' α).symm (regEquiv σ p p' α).symm = Rqc.pullMap (regEquiv σ p p' α).symm E ρ' := by
    intro E
    rw [Rqc.pullMap_apply, Equiv.symm_symm]
    show _ = (E ((ρ.submatrix (regEquiv σ p p' α).symm (regEquiv σ p p' α).symm).submatrix (regEquiv σ p p' α) (regEquiv σ p p' α))).submatrix (regEquiv σ p p' α).symm (regEquiv σ p p' α).symm
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [hpull, hpull, pullMap_chanList_map, pullMap_regionCE σ p p' α hB]
  have hρ' : ρ' ∈ Rqc.stateSet (PReg b q p p' × (RestReg σ p p' α q)) :=
    ⟨hρ.1.submatrix _, by rw [trace_submatrix_equiv]; exact hρ.2⟩
  intro Ω _ M hM hsum
  set D₁ := chanList (q := q) p p' (RestReg σ p p' α q) L - haarCE p p' (RestReg σ p p' α q)
  set D₂ := chanList (q := q) p p' (PReg b q p p') L - haarCE p p' (PReg b q p p')
  have hnat : ∀ (V : Matrix (RestReg σ p p' α q) (PReg b q p p') ℂ) (Z : Matrix (PReg b q p p' × PReg b q p p')
      (PReg b q p p' × PReg b q p p') ℂ),
      D₁ (((1 : Matrix (PReg b q p p') (PReg b q p p') ℂ) ⊗ₖ V) * Z *
        ((1 : Matrix (PReg b q p p') (PReg b q p p') ℂ) ⊗ₖ V)ᴴ) =
        ((1 : Matrix (PReg b q p p') (PReg b q p p') ℂ) ⊗ₖ V) * D₂ Z *
          ((1 : Matrix (PReg b q p p') (PReg b q p p') ℂ) ⊗ₖ V)ᴴ := by
    intro V Z
    simp only [D₁, D₂, LinearMap.sub_apply, chanList_natural, haarCE_natural, Matrix.mul_sub, Matrix.sub_mul]
  have hhs : ∀ Z, hsN (D₂ Z) ≤ (localRate g Δ ^ s) ^ 2 * hsN Z := by
    intro Z
    rw [localRate_pow_sq]
    exact hsN_sweeps_sub_haarCE_le p p' (PReg b q p p') hΔ hgap hr hpk hg hb hT' s Z
  have htr : ∀ Z, (D₁ Z).trace = 0 := by
    intro Z
    simp only [D₁, LinearMap.sub_apply, trace_sub, trace_chanList, (isCondExp_haarCE p p' (RestReg σ p p' α q)).trace, sub_self]
  have hmain := tv_le_of_natural D₁ D₂ (pow_nonneg (localRate_nonneg g Δ) s) hnat hhs htr hρ' Ω M hM hsum
  have hconv : ∀ o, |(M o * chanList p p' (RestReg σ p p' α q) L ρ').trace.re - (M o * haarCE p p' (RestReg σ p p' α q) ρ').trace.re| =
      |(M o * D₁ ρ').trace.re| := by
    intro o
    simp only [D₁, LinearMap.sub_apply, Matrix.mul_sub, trace_sub, Complex.sub_re]
  simp only [hconv]
  refine hmain.trans ?_
  have hN := card_preg_le (b := b) (by omega : 1 ≤ q) hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg b q p p') := Nat.cast_nonneg _
  have hlam : 0 ≤ localRate g Δ ^ s := pow_nonneg (localRate_nonneg g Δ) s
  unfold localErr
  have h1 : Real.sqrt (Fintype.card (PReg b q p p')) ≤ Real.sqrt ((q : ℝ) ^ (k * b)) := Real.sqrt_le_sqrt hN
  have h2 : Real.sqrt (Fintype.card (PReg b q p p')) * Fintype.card (PReg b q p p') ≤
      Real.sqrt ((q : ℝ) ^ (k * b)) * (q : ℝ) ^ (k * b) :=
    mul_le_mul h1 hN hc0 (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right h2 hlam

/-- A gate list inside the image of `σ` is the image of a gate list of the `b`-site register. -/
theorem exists_map_mapEdge {b : ℕ} (σ : Fin b ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, σ j = k) :
    ∀ (T : List (Edge n)), (∀ e ∈ T, e.1.1 ∈ B ∧ e.1.2 ∈ B) → ∃ T' : List (Edge b), T'.map (mapEdge σ) = T
  | [], _ => ⟨[], rfl⟩
  | e :: T, h => by
    obtain ⟨T', hT'⟩ := exists_map_mapEdge σ hB T fun f hf => h f (List.mem_cons_of_mem e hf)
    obtain ⟨j₁, hj₁⟩ := (hB _).1 (h e List.mem_cons_self).1
    obtain ⟨j₂, hj₂⟩ := (hB _).1 (h e List.mem_cons_self).2
    have hne : j₁ ≠ j₂ := fun hj => e.2 (by rw [← hj₁, ← hj₂, hj])
    refine ⟨⟨(j₁, j₂), hne⟩ :: T', ?_⟩
    rw [List.map_cons, hT']
    exact congrArg (· :: T) (Subtype.ext (Prod.ext hj₁ hj₂))

theorem touches_mapEdge_iff {b : ℕ} (σ : Fin b ↪ Fin n) (e f : Edge b) :
    Touches (mapEdge σ e) (mapEdge σ f) ↔ Touches e f := by
  simp only [Touches, mapEdge, σ.injective.eq_iff]

/-- **Pull-back of a block sweep.** If `T = T'.map (mapEdge σ)` is a block sweep of `B = σ(Fin b)`, then `T'` is a
`g`-sweep of the `b`-site register. -/
theorem isGSweep_of_isBlockSweep {b : ℕ} (hb : 2 ≤ b) (σ : Fin b ↪ Fin n) {B : Finset (Fin n)}
    (hB : ∀ k, k ∈ B ↔ ∃ j, σ j = k) {T' : List (Edge b)} (hT : IsBlockSweep g B (T'.map (mapEdge σ))) :
    IsGSweep g T' := by
  classical
  obtain ⟨-, hreach, hcount⟩ := hT
  have hlen : (T'.map (mapEdge σ)).length = T'.length := List.length_map _
  have hget : ∀ i : Fin T'.length, (T'.map (mapEdge σ)).get (Fin.cast hlen.symm i) = mapEdge σ (T'.get i) := by
    intro i
    simp
  refine ⟨?_, fun i => ?_⟩
  · -- connectivity through the graph homomorphism `φ` (a left inverse of `σ`)
    let φ : Fin n → Fin b := fun x => if h : ∃ j, σ j = x then h.choose else ⟨0, by omega⟩
    have hφ : ∀ j, φ (σ j) = j := fun j => by
      have h : ∃ j', σ j' = σ j := ⟨j, rfl⟩
      simp only [φ, h, dite_true]
      exact σ.injective h.choose_spec
    let f : gateGraph (T'.map (mapEdge σ)) →g gateGraph T' :=
      { toFun := φ
        map_rel' := by
          intro x z hxz
          rw [gateGraph, SimpleGraph.fromEdgeSet_adj] at hxz ⊢
          obtain ⟨⟨e, he, hze⟩, hne⟩ := hxz
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          have hs : s(x, z) = s(σ e'.1.1, σ e'.1.2) := hze
          rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨e', he', ?_⟩, ?_⟩
            · rw [hφ, hφ]; rfl
            · rw [hφ, hφ]; exact e'.2
          · refine ⟨⟨e', he', ?_⟩, ?_⟩
            · rw [hφ, hφ, edgeSym, Sym2.eq_swap]
            · rw [hφ, hφ]; exact e'.2.symm }
    have hne : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
    refine (SimpleGraph.connected_iff _).2 ⟨fun j₁ j₂ => ?_, hne⟩
    have h := (hreach (σ j₁) ((hB _).2 ⟨j₁, rfl⟩) (σ j₂) ((hB _).2 ⟨j₂, rfl⟩)).map f
    simpa [f, hφ] using h
  · obtain ⟨h1, h2⟩ := hcount (Fin.cast hlen.symm i)
    constructor
    · refine le_trans (Finset.card_le_card_of_injOn (Fin.cast hlen.symm) ?_ (fun a _ b _ h => ?_)) h1
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [hget, hget, touches_mapEdge_iff]
        exact hj.2
      · exact Fin.cast_injective _ h
    · refine le_trans (Finset.card_le_card_of_injOn (Fin.cast hlen.symm) ?_ (fun a _ b _ h => ?_)) h2
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [hget, hget, touches_mapEdge_iff]
        exact hj.2
      · exact Fin.cast_injective _ h

/-- The numbering of a finite set of sites in increasing order. -/
theorem exists_numbering (B : Finset (Fin n)) : ∃ σ : Fin B.card ↪ Fin n, ∀ k, k ∈ B ↔ ∃ j, σ j = k :=
  ⟨(B.orderEmbOfFin rfl).toEmbedding, fun k => by
    have h := Finset.range_orderEmbOfFin B rfl
    constructor
    · intro hk
      have : k ∈ Set.range (B.orderEmbOfFin rfl) := by rw [h]; exact hk
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem B rfl j⟩

/-- **Local approximation by repeated sweeps.** A block sweep `T` of `B` (`|B| ≥ 2`), repeated `s` times,
approximates the region twirl of `B` on states to `localErr q k |B| g Δ s = √N · N · λ^s`, `N = q^{k|B|}`,
`λ = (1 + Δ²/(2g²))^{−1/2}`, in every sector of order at most `k` and for every reference. -/
theorem localApprox_sweeps (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hg : 1 ≤ g)
    (B : Finset (Fin n)) (hB : 2 ≤ B.card) (T : List (Edge n)) (hT : IsBlockSweep g B T) (s : ℕ) :
    LocalApprox q k B (List.replicate s T).flatten (localErr q k B.card g Δ s) := by
  obtain ⟨σ, hσ⟩ := exists_numbering B
  obtain ⟨T', rfl⟩ := exists_map_mapEdge σ hσ T hT.1
  exact localApprox_of_pullback hq hΔ hgap hg hB σ hσ (isGSweep_of_isBlockSweep hB σ hσ hT) s

/-- **The reversed sweep.** The same bound for `s` repetitions of `T.reverse`. -/
theorem localApprox_sweeps_reverse (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hg : 1 ≤ g)
    (B : Finset (Fin n)) (hB : 2 ≤ B.card) (T : List (Edge n)) (hT : IsBlockSweep g B T) (s : ℕ) :
    LocalApprox q k B (List.replicate s T.reverse).flatten (localErr q k B.card g Δ s) := by
  obtain ⟨σ, hσ⟩ := exists_numbering B
  obtain ⟨T', rfl⟩ := exists_map_mapEdge σ hσ T hT.1
  rw [← List.map_reverse]
  exact localApprox_of_pullback hq hΔ hgap hg hB σ hσ
    (isGSweep_reverse (isGSweep_of_isBlockSweep hB σ hσ hT)) s

/-- **Explicit sweep count.** For `q ≥ 1`, `Δ > 0`, `g ≥ 1` and `δ > 0`: `localErr q k b g Δ s ≤ δ` once
`s ≥ (3 k b ln q + 2 ln(1/δ)) / ln(1 + Δ²/(2g²))`. -/
theorem localErr_le_of_sweeps {q k b g : ℕ} {Δ δ : ℝ} (hq : 1 ≤ q) (hΔ : 0 < Δ) (hg : 1 ≤ g) (hδ : 0 < δ) {s : ℕ}
    (hs : (3 * (k : ℝ) * b * Real.log q + 2 * Real.log (1 / δ)) / Real.log (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2)) ≤ s) :
    localErr q k b g Δ s ≤ δ := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hx : 0 < Δ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
  have hc : 0 < Real.log (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2)) := Real.log_pos (by linarith)
  have hs' := (div_le_iff₀ hc).1 hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : (0 : ℝ) < (q : ℝ) ^ (k * b) := by positivity
  have hr : 0 < sweepRate g Δ := by unfold sweepRate; positivity
  have hlr0 : 0 < localRate g Δ := Real.sqrt_pos.2 hr
  have hpos : 0 < localErr q k b g Δ s := by
    unfold localErr
    have := Real.sqrt_pos.2 hN
    positivity
  rw [← Real.log_le_log_iff hpos hδ]
  have hl1 : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hlr : Real.log (localRate g Δ) = -Real.log (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2)) / 2 := by
    rw [localRate, Real.log_sqrt hr.le, sweepRate, one_div, Real.log_inv]
  unfold localErr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.sqrt_pos.2 hN).ne' hN.ne',
    Real.log_sqrt hN.le, Real.log_pow, Real.log_pow, hlr]
  rw [hl1] at hs'
  push_cast at hs' ⊢
  nlinarith [hs']

end Main

end StrongKDesign
