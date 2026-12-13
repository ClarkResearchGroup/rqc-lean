import StrongKDesign.RandomEdge.PathFactor
import StrongKDesign.Middle.RegionIndep

/-!
# Path factorization of the independent twirl along a virtual order

For the single-log strong `k`-design theorem with random all-to-all gates (steps S1, S2 and S7 of the plan).
On the register `PReg n q p p' × α` of the sector `(p, p')`, `F⁺_B = latFwdCE B`, `F⁻_B = latConjCE B` and
`F_B = latIndepCE B = F⁻_B ∘ F⁺_B` are the forward, conjugate and independent twirls of the sites `B`
(`Middle/IndepGlue.lean`), and `[a, c)` stands for `pathSitesV v a c`, the sites at the positions `a ≤ i < c`
of an order `v : Fin n ≃ Fin n`.

The ordinary-sector gluing `Drel_regionCE_pathSitesV_glue` (`RandomEdge/PathFactor.lean`) applies to each
family of copies, the other family being part of the reference. It is combined into a gluing for `F` through
the interval function

  `indepF v N σ a c = D(σ‖F⁻_{[a,c)} σ) + D(F⁻_{[0,N)} σ‖F⁺_{[a,c)} F⁻_{[0,N)} σ)`,

which equals `D(σ‖F_{[0,N)} σ)` on the whole prefix `[0, N)`, is at most `D(σ‖F_{[a,c)} σ)` on every
subinterval (chain rule, absorption `F⁻_{[0,N)} F⁻_{[a,c)} = F⁻_{[0,N)}`, data processing) and satisfies the
multiplicative gluing inequality of the averaged bisection `pf_main`.

## Main definitions

* `indepF v N σ a c`: the interval function above.

## Main results

* `Drel_latFwdCE_eq`, `Drel_latConjCE_eq`: `D(ρ‖F^±_B ρ)` is the relative entropy to the ordinary-sector
  region twirl in the relabelled basis (`fwdSplit`, `conjSplit`);
* `latConjCE_latConjCE_of_subset`: `F⁻_R F⁻_B = F⁻_R` for `B ⊆ R`;
* `Drel_latFwdCE_pathSitesV_glue`, `Drel_latConjCE_pathSitesV_glue`: the multiplicative gluing step along `v`
  for each family;
* `haarCE_latIndepCE_univ`: `E F_univ = F_univ`, and `Drel_haarCE_le_latIndepCE_univ` (step S1):
  `D(ρ‖Eρ) ≤ D(ρ‖F_univ ρ)`;
* `indepF_nonneg`, `indepF_full`, `indepF_le`, `indepF_glue`: the properties of `indepF` listed above;
* **`Drel_latIndepCE_prefix_le_pf`** (step S7 without the leaf bound): if
  `D(σ‖F_{[a,c)} σ) ≤ K Σ_{a ≤ i < c − 1} d i` on the intervals of `2 ≤ c − a ≤ 32 pfW q k` positions inside
  `[0, N)`, then `D(σ‖F_{[0,N)} σ) ≤ K e^{33/32} Σ_{i < N − 1} d i`;
* **`Drel_latIndepCE_univ_le_two_regions`** (step S2): for `2 m + pfW q k ≤ n`,
  `D(ρ‖F_univ ρ) ≤ (9/8) (D(ρ‖F_{[0,n−m)} ρ) + D(ρ‖F_{[m,n)} ρ))`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## Arithmetic of the gluing factor -/

/-- The base overlap satisfies `896 k² ≤ q^{pfW q k}`. -/
theorem le_pow_pfW {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 896 * k ^ 2 ≤ q ^ pfW q k :=
  (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- `112 k²/q^w ≤ (112 k²/q^{w₀}) (1/2)^{w − w₀}` for `w₀ ≤ w`, `q ≥ 2`. -/
theorem glueFactor_le_half_pow {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {w0 w : ℕ} (hw : w0 ≤ w) :
    112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w ≤ 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w0 * (1 / 2 : ℝ) ^ (w - w0) := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ w0 := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (w - w0) := pow_pos (by norm_num) _
  have hsplit : (q : ℝ) ^ w = (q : ℝ) ^ w0 * (q : ℝ) ^ (w - w0) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ (w - w0) ≤ (q : ℝ) ^ (w - w0) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
  have hk : (0 : ℝ) ≤ 112 * (k : ℝ) ^ 2 := by positivity
  calc 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w
      = 112 * (k : ℝ) ^ 2 / ((q : ℝ) ^ w0 * (q : ℝ) ^ (w - w0)) := by rw [hsplit]
    _ ≤ 112 * (k : ℝ) ^ 2 / ((q : ℝ) ^ w0 * (2 : ℝ) ^ (w - w0)) :=
      div_le_div_of_nonneg_left hk (mul_pos hqpos h2pos) (mul_le_mul_of_nonneg_left h2 hqpos.le)
    _ = 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w0 * (1 / 2 : ℝ) ^ (w - w0) := by
      rw [_root_.one_div_pow, mul_one_div, div_div]

/-- `112 k²/q^w ≤ 1/8` when `896 k² ≤ q^w`. -/
theorem glueFactor_le_eighth {q k w : ℕ} (hq : 1 ≤ q) (hw : 896 * k ^ 2 ≤ q ^ w) :
    112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w ≤ 1 / 8 := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ w := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  have h : (896 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ w := by exact_mod_cast hw
  rw [div_le_iff₀ hqpos]
  linarith

section IndepPath

variable {n q k : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## The forward and conjugate twirls as ordinary-sector region twirls -/

/-- `D(ρ‖F⁺_B ρ)` is the relative entropy to the region twirl of the sector `(p, 0)` in the basis relabelled by
`fwdSplit` (conjugate copies in the reference). -/
theorem Drel_latFwdCE_eq (B : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latFwdCE p p' α B ρ) =
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) := by
  have hρ' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have hback : (latFwdCE p p' α B ρ).submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm =
      regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm) := by
    rw [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  have hfwd : latFwdCE p p' α B ρ =
      (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)).submatrix (fwdSplit p p' α)
          (fwdSplit p p' α) := rfl
  refine le_antisymm ?_ ?_
  · have h := Drel_submatrix_le (fwdSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ B).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hfwd] at h
  · rw [← hback]
    exact Drel_submatrix_le (fwdSplit p p' α).symm hρ ((isCondExp_latFwdCE p p' α B).posDef hρ)

/-- `D(ρ‖F⁻_B ρ)` is the relative entropy to the region twirl of the sector `(0, p')` in the basis relabelled by
`conjSplit` (forward copies in the reference). -/
theorem Drel_latConjCE_eq (B : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latConjCE p p' α B ρ) =
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) := by
  have hρ' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have hback : (latConjCE p p' α B ρ).submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm =
      regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm) := by
    rw [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  have hconj : latConjCE p p' α B ρ =
      (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)).submatrix (conjSplit p p' α)
          (conjSplit p p' α) := rfl
  refine le_antisymm ?_ ?_
  · have h := Drel_submatrix_le (conjSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ B).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hconj] at h
  · rw [← hback]
    exact Drel_submatrix_le (conjSplit p p' α).symm hρ ((isCondExp_latConjCE p p' α B).posDef hρ)

/-- **Absorption**: for `B ⊆ R`, `F⁻_R (F⁻_B X) = F⁻_R X`. -/
theorem latConjCE_latConjCE_of_subset (hq : 1 ≤ q) {B R : Finset (Fin n)} (h : B ⊆ R)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α R (latConjCE p p' α B X) = latConjCE p p' α R X := by
  have hB := isCondExp_regionCE (q := q) 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
  have hR := isCondExp_regionCE (q := q) 0 p' ((Fin p → StrongDesign.Reg n q) × α) R
  unfold latConjCE
  rw [pullMap_apply, pullMap_apply, pullMap_apply, submatrix_submatrix_symm,
    hB.comp_eq_of_comp_eq hR fun Y => regionCE_regionCE_of_subset 0 p' _ hq h Y]

/-- **Absorption**: for `B ⊆ R`, `F⁺_R (F⁺_B X) = F⁺_R X`. -/
theorem latFwdCE_latFwdCE_of_subset (hq : 1 ≤ q) {B R : Finset (Fin n)} (h : B ⊆ R)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α R (latFwdCE p p' α B X) = latFwdCE p p' α R X := by
  have hB := isCondExp_regionCE (q := q) p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
  have hR := isCondExp_regionCE (q := q) p 0 ((Fin p' → StrongDesign.Reg n q) × α) R
  unfold latFwdCE
  rw [pullMap_apply, pullMap_apply, pullMap_apply, submatrix_submatrix_symm,
    hB.comp_eq_of_comp_eq hR fun Y => regionCE_regionCE_of_subset p 0 _ hq h Y]

/-! ## Gluing of each family along a virtual order -/

/-- **Gluing of the forward twirl along `v`**: for `a ≤ s`, `s + w ≤ c ≤ n`, `896 k² ≤ q^w`, `p ≤ k`,
`D(ρ‖F⁺_{[a,c)}ρ) ≤ (1 + 112 k²/q^w) (D(ρ‖F⁺_{[a,s+w)}ρ) + D(ρ‖F⁺_{[s,c)}ρ))`. -/
theorem Drel_latFwdCE_pathSitesV_glue (hq : 1 ≤ q) (hpk : p ≤ k) (v : Fin n ≃ Fin n) {a s w c : ℕ}
    (has : a ≤ s) (hswc : s + w ≤ c) (hc : c ≤ n) (hw : 896 * k ^ 2 ≤ q ^ w)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latFwdCE p p' α (pathSitesV v a c) ρ) ≤ (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w) *
      (Rqc.Drel ρ (latFwdCE p p' α (pathSitesV v a (s + w)) ρ) +
        Rqc.Drel ρ (latFwdCE p p' α (pathSitesV v s c) ρ)) := by
  have hρ' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  rw [Drel_latFwdCE_eq p p' α (pathSitesV v a c) hρ, Drel_latFwdCE_eq p p' α (pathSitesV v a (s + w)) hρ,
    Drel_latFwdCE_eq p p' α (pathSitesV v s c) hρ]
  exact Drel_regionCE_pathSitesV_glue p 0 ((Fin p' → StrongDesign.Reg n q) × α) hq (Or.inr rfl) (by omega) v
    has hswc hc hw hρ' htr'

/-- **Gluing of the conjugate twirl along `v`**: for `a ≤ s`, `s + w ≤ c ≤ n`, `896 k² ≤ q^w`, `p' ≤ k`,
`D(ρ‖F⁻_{[a,c)}ρ) ≤ (1 + 112 k²/q^w) (D(ρ‖F⁻_{[a,s+w)}ρ) + D(ρ‖F⁻_{[s,c)}ρ))`. -/
theorem Drel_latConjCE_pathSitesV_glue (hq : 1 ≤ q) (hpk : p' ≤ k) (v : Fin n ≃ Fin n) {a s w c : ℕ}
    (has : a ≤ s) (hswc : s + w ≤ c) (hc : c ≤ n) (hw : 896 * k ^ 2 ≤ q ^ w)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latConjCE p p' α (pathSitesV v a c) ρ) ≤ (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w) *
      (Rqc.Drel ρ (latConjCE p p' α (pathSitesV v a (s + w)) ρ) +
        Rqc.Drel ρ (latConjCE p p' α (pathSitesV v s c) ρ)) := by
  have hρ' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  rw [Drel_latConjCE_eq p p' α (pathSitesV v a c) hρ, Drel_latConjCE_eq p p' α (pathSitesV v a (s + w)) hρ,
    Drel_latConjCE_eq p p' α (pathSitesV v s c) hρ]
  exact Drel_regionCE_pathSitesV_glue 0 p' ((Fin p → StrongDesign.Reg n q) × α) hq (Or.inl rfl) (by omega) v
    has hswc hc hw hρ' htr'

/-! ## The global twirl and the independent twirl of all sites (step S1) -/

/-- `E F_univ = F_univ`: the global twirl fixes the range of the independent twirl of all sites. -/
theorem haarCE_latIndepCE_univ (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (latIndepCE p p' α Finset.univ X) = latIndepCE p p' α Finset.univ X := by
  have hb := indepBridge_regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α
  rw [IndepBridge] at hb
  have hm := regionMixedBridge (q := q) (Finset.univ : Finset (Fin n)) p p' α
  rw [RegionMixedBridge] at hm
  rw [haarCE_eq_regionCE_univ, hm, ← hb]
  exact pullMap_mixedCE_regionIndepCE _ X

/-- **Step S1**: `D(ρ‖Eρ) ≤ D(ρ‖F_univ ρ)` for `ρ ≻ 0` of trace one. -/
theorem Drel_haarCE_le_latIndepCE_univ {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hF := isCondExp_latIndepCE (n := n) (q := q) p p' α Finset.univ
  have h := hE.Drel_chain' ρ (latIndepCE p p' α Finset.univ ρ)
  rw [haarCE_latIndepCE_univ] at h
  have h0 := Rqc.Drel_nonneg (hE.posDef hρ).posSemidef (hF.posDef hρ) (by rw [hE.trace]; exact htr)
    (by rw [hF.trace]; exact htr)
  linarith

/-! ## The interval function of the gluing -/

/-- The interval function of the gluing of `F` inside the prefix `[0, N)`:
`D(σ‖F⁻_{[a,c)}σ) + D(F⁻_{[0,N)}σ‖F⁺_{[a,c)}F⁻_{[0,N)}σ)`. -/
def indepF (v : Fin n ≃ Fin n) (N : ℕ) (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (a c : ℕ) : ℝ :=
  Rqc.Drel σ (latConjCE p p' α (pathSitesV v a c) σ) +
    Rqc.Drel (latConjCE p p' α (pathSitesV v 0 N) σ)
      (latFwdCE p p' α (pathSitesV v a c) (latConjCE p p' α (pathSitesV v 0 N) σ))

theorem indepF_nonneg (v : Fin n ≃ Fin n) (N a c : ℕ)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    0 ≤ indepF p p' α v N σ a c := by
  have hG := isCondExp_latConjCE (q := q) p p' α (pathSitesV v a c)
  have hF := isCondExp_latFwdCE (q := q) p p' α (pathSitesV v a c)
  have hGR := isCondExp_latConjCE (q := q) p p' α (pathSitesV v 0 N)
  have hτ : (latConjCE p p' α (pathSitesV v 0 N) σ).PosDef := hGR.posDef hσ
  have hτtr : (latConjCE p p' α (pathSitesV v 0 N) σ).trace.re = 1 := by rw [hGR.trace]; exact htr
  have h1 := Rqc.Drel_nonneg hσ.posSemidef (hG.posDef hσ) htr (by rw [hG.trace]; exact htr)
  have h2 := Rqc.Drel_nonneg hτ.posSemidef (hF.posDef hτ) hτtr (by rw [hF.trace]; exact hτtr)
  exact add_nonneg h1 h2

/-- On the whole prefix the interval function is `D(σ‖F_{[0,N)}σ)` (chain rule for `F⁻`). -/
theorem indepF_full (v : Fin n ≃ Fin n) (N : ℕ) (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    indepF p p' α v N σ 0 N = Rqc.Drel σ (latIndepCE p p' α (pathSitesV v 0 N) σ) := by
  have hG := isCondExp_latConjCE (q := q) p p' α (pathSitesV v 0 N)
  unfold indepF
  rw [latFwdCE_latConjCE_comm]
  exact (hG.Drel_chain' σ (latFwdCE p p' α (pathSitesV v 0 N) σ)).symm

/-- On a subinterval of the prefix the interval function is at most `D(σ‖F_{[a,c)}σ)`. -/
theorem indepF_le (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {N a c : ℕ} (hc : c ≤ N)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) :
    indepF p p' α v N σ a c ≤ Rqc.Drel σ (latIndepCE p p' α (pathSitesV v a c) σ) := by
  have hsub : pathSitesV v a c ⊆ pathSitesV v 0 N := fun x hx => by
    rw [mem_pathSitesV_iff] at hx ⊢; omega
  have hGR := isCondExp_latConjCE (q := q) p p' α (pathSitesV v 0 N)
  have hGI := isCondExp_latConjCE (q := q) p p' α (pathSitesV v a c)
  have hFI := isCondExp_latFwdCE (q := q) p p' α (pathSitesV v a c)
  have h1 : Rqc.Drel (latConjCE p p' α (pathSitesV v 0 N) σ)
      (latFwdCE p p' α (pathSitesV v a c) (latConjCE p p' α (pathSitesV v 0 N) σ)) =
      Rqc.Drel (latConjCE p p' α (pathSitesV v 0 N) (latConjCE p p' α (pathSitesV v a c) σ))
        (latConjCE p p' α (pathSitesV v 0 N)
          (latConjCE p p' α (pathSitesV v a c) (latFwdCE p p' α (pathSitesV v a c) σ))) := by
    rw [latFwdCE_latConjCE_comm, latConjCE_latConjCE_of_subset p p' α hq hsub,
      latConjCE_latConjCE_of_subset p p' α hq hsub]
  have h2 := hGR.Drel_le (hGI.posDef hσ) (hGI.posDef (hFI.posDef hσ))
  have h3 := hGI.Drel_chain' σ (latFwdCE p p' α (pathSitesV v a c) σ)
  have e : latIndepCE p p' α (pathSitesV v a c) σ =
      latConjCE p p' α (pathSitesV v a c) (latFwdCE p p' α (pathSitesV v a c) σ) := rfl
  unfold indepF
  rw [e, h3, h1]
  linarith

/-- **Gluing of the interval function**: for `a ≤ s`, `s + w ≤ c ≤ n`, `896 k² ≤ q^w`, `p + p' ≤ k`,
`f(a,c) ≤ (1 + 112 k²/q^w) (f(a,s+w) + f(s,c))`. -/
theorem indepF_glue (hq : 1 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) (N : ℕ) {a s w c : ℕ} (has : a ≤ s)
    (hswc : s + w ≤ c) (hc : c ≤ n) (hw : 896 * k ^ 2 ≤ q ^ w)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    indepF p p' α v N σ a c ≤ (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w) *
      (indepF p p' α v N σ a (s + w) + indepF p p' α v N σ s c) := by
  have hGR := isCondExp_latConjCE (q := q) p p' α (pathSitesV v 0 N)
  have hτ : (latConjCE p p' α (pathSitesV v 0 N) σ).PosDef := hGR.posDef hσ
  have hτtr : (latConjCE p p' α (pathSitesV v 0 N) σ).trace.re = 1 := by rw [hGR.trace]; exact htr
  have h1 := Drel_latConjCE_pathSitesV_glue p p' α hq (by omega : p' ≤ k) v has hswc hc hw hσ htr
  have h2 := Drel_latFwdCE_pathSitesV_glue p p' α hq (by omega : p ≤ k) v has hswc hc hw hτ hτtr
  unfold indepF
  linarith

/-! ## Path factorization of the independent twirl -/

/-- **Step S7 without the leaf bound**: path factorization of `F` on the prefix `[0, N)` of an order `v`, the
leaves as a hypothesis. If `D(σ‖F_{[a,c)}σ) ≤ K Σ_{a ≤ i < c − 1} d i` for the intervals with
`a + 2 ≤ c ≤ N`, `c − a ≤ 32 pfW q k`, then `D(σ‖F_{[0,N)}σ) ≤ K e^{33/32} Σ_{i < N − 1} d i`. -/
theorem Drel_latIndepCE_prefix_le_pf (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {N : ℕ} (hN2 : 2 ≤ N)
    (hN : N ≤ n) {K : ℝ} (hK : 0 ≤ K) {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1)
    (hleaf : ∀ a c, a + 2 ≤ c → c ≤ N → c - a ≤ 32 * pfW q k →
      Rqc.Drel σ (latIndepCE p p' α (pathSitesV v a c) σ) ≤ K * ∑ i ∈ Finset.Ico a (c - 1), d i) :
    Rqc.Drel σ (latIndepCE p p' α (pathSitesV v 0 N) σ) ≤ K * pfGamma * ∑ i ∈ Finset.Ico 0 (N - 1), d i := by
  have hw5 : 5 ≤ pfW q k := le_max_left _ _
  have hwq : 896 * k ^ 2 ≤ q ^ pfW q k := le_pow_pfW hq k
  have hη0 : (0 : ℝ) ≤ 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ pfW q k := by positivity
  have hη8 : 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ pfW q k ≤ 1 / 8 := glueFactor_le_eighth (by omega) hwq
  have hglue : ∀ a s w c, a ≤ s → s + w ≤ c → c ≤ N → pfW q k ≤ w →
      indepF p p' α v N σ a c ≤
        (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ pfW q k * (1 / 2 : ℝ) ^ (w - pfW q k)) *
          (indepF p p' α v N σ a (s + w) + indepF p p' α v N σ s c) := by
    intro a s w c has hswc hc hw
    have hww : 896 * k ^ 2 ≤ q ^ w := hwq.trans (Nat.pow_le_pow_right (by omega) hw)
    have h := indepF_glue p p' α (by omega) hpk v N has hswc (hc.trans hN) hww hσ htr
    have hle := glueFactor_le_half_pow hq k hw
    have hn1 := indepF_nonneg p p' α v N a (s + w) hσ htr
    have hn2 := indepF_nonneg p p' α v N s c hσ htr
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hn1 hn2))
  have main := pf_main (f := indepF p p' α v N σ) hw5 hK hη0 hη8 hd
    (fun a c h2 hc hL => (indepF_le p p' α (by omega) v hc hσ).trans (hleaf a c h2 hc hL)) hglue hN2
  rw [← indepF_full]
  exact main

/-- **Step S2**: for an order `v` and `2 m + pfW q k ≤ n`, the independent twirl of all sites is glued from
the prefix `[0, n − m)` and the suffix `[m, n)`:
`D(ρ‖F_univ ρ) ≤ (9/8) (D(ρ‖F_{[0,n−m)}ρ) + D(ρ‖F_{[m,n)}ρ))`. -/
theorem Drel_latIndepCE_univ_le_two_regions (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {m : ℕ}
    (h2m : 2 * m + pfW q k ≤ n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤ 9 / 8 *
      (Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v 0 (n - m)) ρ) +
        Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v m n) ρ)) := by
  have hfull := indepF_full p p' α v n ρ
  rw [pathSitesV_zero_full] at hfull
  have hww : 896 * k ^ 2 ≤ q ^ (n - 2 * m) :=
    (le_pow_pfW hq k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hg := indepF_glue p p' α (by omega) hpk v n (Nat.zero_le m)
    (show m + (n - 2 * m) ≤ n by omega) le_rfl hww hρ htr
  rw [show m + (n - 2 * m) = n - m by omega] at hg
  have hη := glueFactor_le_eighth (by omega : 1 ≤ q) hww
  have hn1 := indepF_nonneg p p' α v n 0 (n - m) hρ htr
  have hn2 := indepF_nonneg p p' α v n m n hρ htr
  have hl1 := indepF_le p p' α (by omega) v (show n - m ≤ n by omega) (a := 0) hρ
  have hl2 := indepF_le p p' α (by omega) v (le_refl n) (a := m) hρ
  have hstep : (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ (n - 2 * m)) *
      (indepF p p' α v n ρ 0 (n - m) + indepF p p' α v n ρ m n) ≤
      9 / 8 * (indepF p p' α v n ρ 0 (n - m) + indepF p p' α v n ρ m n) :=
    mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hn1 hn2)
  rw [← hfull]
  linarith

end IndepPath

end StrongKDesign

end
