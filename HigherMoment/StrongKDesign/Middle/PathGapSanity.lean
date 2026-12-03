import StrongKDesign.Middle.LawCE
import StrongKDesign.Middle.PathGap
import RqcLean.Entropy.GapFactor
import RqcLean.Haar.Weingarten.GluingRegion

/-!
# Sanity checks for the path-gap hypothesis `PathGapGe`

`PathGapGe q k Δ` (`StrongKDesign/Middle/PathGap.lean`) says that `Δ` is a lower bound on the gap of the path
Hamiltonian `∑_i (id − E^{(r)}_{i,i+1})` for paths of ALL lengths `b ≥ 2` and all orders `1 ≤ r ≤ k`. This file checks
that the hypothesis is neither vacuous nor contradictory in the trivial directions.

## Main results

* `rCopyRep r ι`: `U ↦ U^{⊗r}` as a continuous unitary representation; `edgeTwirlR_eq_groupTwirl`,
  `globalTwirlR_eq_groupTwirl`: both twirls of `PathGapGe` are group twirls (`rfl`), hence conditional expectations
  (`isCondExp_edgeTwirlR`, `isCondExp_globalTwirlR`).
* `hsRe_sub_condExp_nonneg`: `⟨X, X − E X⟩ ≥ 0` for a conditional expectation `E`.
* **`pathGapGe_zero`**: `PathGapGe q k 0` (each term `⟨X, X − E_{i,i+1} X⟩` is nonnegative).
* `hsRe_sub_edge_le_global`: `⟨X, X − E_{i,i+1} X⟩ ≤ ⟨X, X − E_{[b]} X⟩` (the global twirl absorbs the edge twirl).
* `globalTwirlR_ne`: for `q ≥ 2` there is an operator on one copy of two sites not fixed by `E_{[2]}`.
* **`PathGapGe.le_one`**: `PathGapGe q k Δ` with `q ≥ 2` and `k ≥ 1` forces `Δ ≤ 1` (take `r = 1`, `b = 2`).
* `PathGapGe.mono`: a smaller `Δ` also works.
* The path gap `pathGap q k = sSup {Δ | PathGapGe q k Δ}` (`Middle/PathGap.lean`): the set is closed
  (`isClosed_setOf_pathGapGe`), nonempty, and bounded above by `1` for `q ≥ 2`, `k ≥ 1`; **`pathGapGe_pathGap`**:
  the supremum is attained, `PathGapGe q k (pathGap q k)` for all `q, k`; `pathGap_nonneg`, `pathGap_le_one`,
  `le_pathGap`, `pathGapGe_iff_le_pathGap` (`PathGapGe q k Δ ↔ Δ ≤ pathGap q k` for `q ≥ 2`, `k ≥ 1`);
  `pathGap_zero_right`: `pathGap q 0 = 0`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (groupTwirl IsCondExp isCondExp_groupTwirl hsRe hsRe_condExp hsRe_self_nonneg hsRe_sub_left
  hsRe_sub_right hsRe_symm inRepCommutant_groupTwirl groupTwirl_of_inRepCommutant)
open Rqc.Weingarten (tpowι_one tpowι_mul tpowι_mem_unitaryGroup continuous_tpowι)

/-! ## The twirls of `PathGapGe` are group twirls -/

/-- `U ↦ U^{⊗r}` (`rCopy r U`) as a continuous unitary representation of `U(ι)`. -/
def rCopyRep (r : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : UG ι →ₜ* unitaryGroup (Fin r → ι) ℂ where
  toFun U := ⟨rCopy r (U : Matrix ι ι ℂ), tpowι_mem_unitaryGroup r U⟩
  map_one' := Subtype.ext (tpowι_one (ι := ι) r)
  map_mul' U V := Subtype.ext (tpowι_mul r (U : Matrix ι ι ℂ) V)
  continuous_toFun := (continuous_tpowι (ι := ι) r).subtype_mk _

@[simp] theorem coe_rCopyRep (r : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (U : UG ι) :
    (rCopyRep r ι U : Matrix (Fin r → ι) (Fin r → ι) ℂ) = rCopy r (U : Matrix ι ι ℂ) := rfl

variable {q : ℕ}

/-- The edge twirl `E^{(r)}_e` is the group twirl of `u ↦ (embedGate e u)^{⊗r}`. -/
theorem edgeTwirlR_eq_groupTwirl (r : ℕ) {b : ℕ} (e : Edge b) (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    edgeTwirlR q r e X = groupTwirl (haar (Fin q × Fin q)) ((rCopyRep r (Reg b q)).comp (gateRep e)) X := rfl

/-- The global twirl `E^{(r)}_{[b]}` is the group twirl of `U ↦ U^{⊗r}`. -/
theorem globalTwirlR_eq_groupTwirl (r b : ℕ) (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    globalTwirlR q r b X = groupTwirl (haar (Reg b q)) (rCopyRep r (Reg b q)) X := rfl

theorem isCondExp_edgeTwirlR (r : ℕ) {b : ℕ} (e : Edge b) :
    IsCondExp (groupTwirl (haar (Fin q × Fin q)) ((rCopyRep r (Reg b q)).comp (gateRep e))) :=
  isCondExp_groupTwirl _ _

theorem isCondExp_globalTwirlR (r b : ℕ) :
    IsCondExp (groupTwirl (haar (Reg b q)) (rCopyRep r (Reg b q))) :=
  isCondExp_groupTwirl _ _

/-! ## `Δ = 0` -/

/-- `⟨X, X − E X⟩ = ‖X − E X‖² ≥ 0` for a conditional expectation `E`. -/
theorem hsRe_sub_condExp_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsCondExp E) (X : Matrix ι ι ℂ) : 0 ≤ hsRe X (X - E X) := by
  have h : hsRe X (X - E X) = hsRe (X - E X) (X - E X) := by
    rw [hsRe_sub_left _ _ (X - E X), hsRe_condExp hE, map_sub, hE.idem, sub_self]
    simp [hsRe]
  rw [h]
  exact hsRe_self_nonneg _

/-- **`PathGapGe q k 0` holds**: every term `⟨X, X − E^{(r)}_{i,i+1} X⟩` of the path Hamiltonian is nonnegative. -/
theorem pathGapGe_zero (q k : ℕ) : PathGapGe q k 0 := by
  intro r _ _ b _ X
  rw [zero_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [edgeTwirlR_eq_groupTwirl]
  exact hsRe_sub_condExp_nonneg (isCondExp_edgeTwirlR r (pathEdge b i)) X

/-! ## `Δ ≤ 1` -/

/-- The edge twirl fixes the range of the global twirl: `E_e ∘ E_{[b]} = E_{[b]}`. -/
theorem edgeTwirlR_globalTwirlR (r : ℕ) {b : ℕ} (e : Edge b) (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    edgeTwirlR q r e (globalTwirlR q r b X) = globalTwirlR q r b X := by
  rw [edgeTwirlR_eq_groupTwirl, globalTwirlR_eq_groupTwirl]
  exact groupTwirl_of_inRepCommutant _ fun u =>
    inRepCommutant_groupTwirl (haar (Reg b q)) (rCopyRep r (Reg b q)) X (gateRep e u)

/-- **One edge term is at most the global term**: `⟨X, X − E_e X⟩ ≤ ⟨X, X − E_{[b]} X⟩`, since
`⟨X, E_{[b]} X⟩ = ⟨E_e X, E_{[b]} X⟩ ≤ ‖E_e X‖² = ⟨X, E_e X⟩` by `E_e ∘ E_{[b]} = E_{[b]}`. -/
theorem hsRe_sub_edge_le_global (r : ℕ) {b : ℕ} (e : Edge b)
    (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    hsRe X (X - edgeTwirlR q r e X) ≤ hsRe X (X - globalTwirlR q r b X) := by
  have hEF := edgeTwirlR_globalTwirlR r e X
  rw [edgeTwirlR_eq_groupTwirl, globalTwirlR_eq_groupTwirl] at hEF ⊢
  rw [hsRe_sub_right, hsRe_sub_right]
  set E := groupTwirl (haar (Fin q × Fin q)) ((rCopyRep r (Reg b q)).comp (gateRep e))
  set F := groupTwirl (haar (Reg b q)) (rCopyRep r (Reg b q))
  have hE : IsCondExp E := isCondExp_edgeTwirlR r e
  have hF : IsCondExp F := isCondExp_globalTwirlR r b
  -- `⟨E X, E X⟩ = ⟨X, E X⟩`, `⟨E X, F X⟩ = ⟨X, F X⟩`, `⟨F X, F X⟩ = ⟨X, F X⟩`
  have h1 : hsRe (E X) (E X) = hsRe X (E X) := by rw [hsRe_condExp hE, hE.idem]
  have h2 : hsRe (E X) (F X) = hsRe X (F X) := by rw [hsRe_condExp hE, hEF]
  have h3 : hsRe (F X) (F X) = hsRe X (F X) := by rw [hsRe_condExp hF, hF.idem]
  have h0 := hsRe_self_nonneg (E X - F X)
  rw [hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, hsRe_symm (F X) (E X), h1, h2, h3] at h0
  linarith

/-- For `q ≥ 2` the global twirl on one copy of two sites moves the matrix unit `|x₀⟩⟨x₁|` (`x₀ ≠ x₁`): a matrix
fixed by `E_{[2]}` commutes with every unitary, but `|x₀⟩⟨x₁|` does not commute with the diagonal unitary
`1 − 2 |x₀⟩⟨x₀|`. -/
theorem globalTwirlR_ne (hq : 2 ≤ q) :
    ∃ X : Matrix (Fin 1 → Reg 2 q) (Fin 1 → Reg 2 q) ℂ, globalTwirlR q 1 2 X ≠ X := by
  let z0 : Reg 2 q := fun _ => ⟨0, by omega⟩
  let z1 : Reg 2 q := fun _ => ⟨1, by omega⟩
  have hz : z0 ≠ z1 := fun h => by
    have := congrFun h 0
    simp [z0, z1, Fin.ext_iff] at this
  let x0 : Fin 1 → Reg 2 q := fun _ => z0
  let x1 : Fin 1 → Reg 2 q := fun _ => z1
  let d : Reg 2 q → ℂ := fun z => if z = z0 then -1 else 1
  have hd : ∀ z, star (d z) * d z = 1 := fun z => by
    by_cases h : z = z0 <;> simp [d, h]
  have hD : Matrix.diagonal d ∈ unitaryGroup (Reg 2 q) ℂ := by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext z
    exact hd z
  have hR : rCopy 1 (Matrix.diagonal d) = Matrix.diagonal fun x : Fin 1 → Reg 2 q => d (x 0) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [rCopy]
    · have h0 : x 0 ≠ y 0 := fun h0 => hxy (funext fun c => by rw [Fin.fin_one_eq_zero c]; exact h0)
      simp [rCopy, hxy, h0]
  refine ⟨Matrix.single x0 x1 1, fun h => ?_⟩
  have hc := inRepCommutant_groupTwirl (haar (Reg 2 q)) (rCopyRep 1 (Reg 2 q)) (Matrix.single x0 x1 1)
    ⟨_, hD⟩
  rw [← globalTwirlR_eq_groupTwirl, h, coe_rCopyRep] at hc
  change rCopy 1 (Matrix.diagonal d) * _ = _ * rCopy 1 (Matrix.diagonal d) at hc
  rw [hR] at hc
  have hent := congrFun (congrFun hc x0) x1
  have hne : z1 ≠ z0 := fun h => hz h.symm
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
  simp [d, x0, x1, hne] at hent
  norm_num at hent

/-- **`PathGapGe` forces `Δ ≤ 1`** for `q ≥ 2`, `k ≥ 1`: at order `r = 1` and path length `b = 2` the path Hamiltonian
is the single term `id − E_{0,1}`, which is at most `id − E_{[2]}`, and `id − E_{[2]}` is not zero. -/
theorem PathGapGe.le_one {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (h : PathGapGe q k Δ) : Δ ≤ 1 := by
  obtain ⟨X, hX⟩ := globalTwirlR_ne hq
  have hg := h 1 le_rfl hk 2 le_rfl X
  have hsum : ∑ i : Fin (2 - 1), (Xᴴ * (X - edgeTwirlR q 1 (pathEdge 2 i) X)).trace.re =
      hsRe X (X - edgeTwirlR q 1 (pathEdge 2 0) X) := Fin.sum_univ_one _
  rw [hsum] at hg
  have hle := hsRe_sub_edge_le_global (q := q) 1 (pathEdge 2 0) X
  -- `a = ⟨X, X − E_{[2]} X⟩ = ‖X − E_{[2]} X‖² > 0`
  set F := groupTwirl (haar (Reg 2 q)) (rCopyRep 1 (Reg 2 q))
  have hF : IsCondExp F := isCondExp_globalTwirlR 1 2
  have ha : hsRe X (X - globalTwirlR q 1 2 X) = hsRe (X - F X) (X - F X) := by
    change hsRe X (X - F X) = _
    rw [hsRe_sub_left _ _ (X - F X), hsRe_condExp hF, map_sub, hF.idem, sub_self]
    simp [hsRe]
  have hpos : 0 < hsRe X (X - globalTwirlR q 1 2 X) := by
    rw [ha]
    refine lt_of_le_of_ne (hsRe_self_nonneg _) fun h0 => hX ?_
    have htr : ((X - F X)ᴴ * (X - F X)).trace = 0 := by
      have hpsd := (posSemidef_conjTranspose_mul_self (X - F X)).trace_nonneg
      apply Complex.ext
      · exact h0.symm
      · exact ((Complex.nonneg_iff.1 hpsd).2).symm
    rw [globalTwirlR_eq_groupTwirl]
    exact (sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 htr)).symm
  change Δ * hsRe X (X - globalTwirlR q 1 2 X) ≤ _ at hg
  nlinarith [hg, hle, hpos]

/-! ## The path gap `pathGap q k` -/

/-- `PathGapGe` is monotone: a smaller `Δ'` also works (the global term `⟨X, X − E_{[b]} X⟩` is nonnegative). -/
theorem PathGapGe.mono {k : ℕ} {Δ Δ' : ℝ} (h : PathGapGe q k Δ) (h' : Δ' ≤ Δ) : PathGapGe q k Δ' := by
  intro r hr hrk b hb X
  have h0 : 0 ≤ (Xᴴ * (X - globalTwirlR q r b X)).trace.re := by
    rw [globalTwirlR_eq_groupTwirl]
    exact hsRe_sub_condExp_nonneg (isCondExp_globalTwirlR r b) X
  exact (mul_le_mul_of_nonneg_right h' h0).trans (h r hr hrk b hb X)

/-- The set of admissible `Δ` is closed: an intersection of closed half-lines `{Δ | Δ a ≤ c}`. -/
theorem isClosed_setOf_pathGapGe (q k : ℕ) : IsClosed {Δ : ℝ | PathGapGe q k Δ} := by
  have h : {Δ : ℝ | PathGapGe q k Δ} = ⋂ r : ℕ, ⋂ (_ : 1 ≤ r), ⋂ (_ : r ≤ k), ⋂ b : ℕ, ⋂ (_ : 2 ≤ b),
      ⋂ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
      {Δ : ℝ | Δ * (Xᴴ * (X - globalTwirlR q r b X)).trace.re ≤
        ∑ i : Fin (b - 1), (Xᴴ * (X - edgeTwirlR q r (pathEdge b i) X)).trace.re} := by
    ext Δ
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun X =>
      isClosed_le (continuous_id.mul continuous_const) continuous_const

/-- For `q ≥ 2`, `k ≥ 1` the set of admissible `Δ` is bounded above by `1` (`PathGapGe.le_one`). -/
theorem bddAbove_setOf_pathGapGe {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : BddAbove {Δ : ℝ | PathGapGe q k Δ} :=
  ⟨1, fun _ h => PathGapGe.le_one hq hk h⟩

/-- The set of admissible `Δ` is nonempty: it contains `0` (`pathGapGe_zero`). -/
theorem nonempty_setOf_pathGapGe (q k : ℕ) : {Δ : ℝ | PathGapGe q k Δ}.Nonempty :=
  ⟨0, pathGapGe_zero q k⟩

/-- **The supremum is attained**: `PathGapGe q k (pathGap q k)` for all `q, k` (closed nonempty set; if it is not
bounded above, `pathGap q k = 0`). -/
theorem pathGapGe_pathGap (q k : ℕ) : PathGapGe q k (pathGap q k) := by
  by_cases hb : BddAbove {Δ : ℝ | PathGapGe q k Δ}
  · exact (isClosed_setOf_pathGapGe q k).csSup_mem (nonempty_setOf_pathGapGe q k) hb
  · rw [pathGap, Real.sSup_of_not_bddAbove hb]
    exact pathGapGe_zero q k

/-- `0 ≤ pathGap q k` for all `q, k`. -/
theorem pathGap_nonneg (q k : ℕ) : 0 ≤ pathGap q k := by
  by_cases hb : BddAbove {Δ : ℝ | PathGapGe q k Δ}
  · exact le_csSup hb (pathGapGe_zero q k)
  · rw [pathGap, Real.sSup_of_not_bddAbove hb]

/-- `pathGap q k ≤ 1` for `q ≥ 2`, `k ≥ 1`. -/
theorem pathGap_le_one {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : pathGap q k ≤ 1 :=
  PathGapGe.le_one hq hk (pathGapGe_pathGap q k)

/-- Every admissible `Δ` is at most `pathGap q k` (`q ≥ 2`, `k ≥ 1`). -/
theorem le_pathGap {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (h : PathGapGe q k Δ) : Δ ≤ pathGap q k :=
  le_csSup (bddAbove_setOf_pathGapGe hq hk) h

/-- For `q ≥ 2`, `k ≥ 1`: `PathGapGe q k Δ ↔ Δ ≤ pathGap q k`. -/
theorem pathGapGe_iff_le_pathGap {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    PathGapGe q k Δ ↔ Δ ≤ pathGap q k :=
  ⟨le_pathGap hq hk, (pathGapGe_pathGap q k).mono⟩

/-- For `k = 0` the condition is vacuous and `pathGap q 0 = 0`. -/
theorem pathGap_zero_right (q : ℕ) : pathGap q 0 = 0 := by
  have h : {Δ : ℝ | PathGapGe q 0 Δ} = Set.univ := by
    refine Set.eq_univ_of_forall fun Δ => ?_
    show PathGapGe q 0 Δ
    intro r hr hr0
    omega
  rw [pathGap, h]
  exact Real.sSup_of_not_bddAbove not_bddAbove_univ

end StrongKDesign

end
