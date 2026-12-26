import RqcLean.Channel.PolarIsometry
import Designs.KCopies.Averages.EntropyToError

/-!
# EPR insertions and intertwiners between sectors (Eisert §6.1)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) §6.1; roadmap milestone P10. Notation of
`Designs/KCopies/Averages/Circuit.lean`: `parRepA p p' α U = R_{p,p'}(U) ⊗ 1_α`, `haarCE`, `gateCE`, `chanList`.

Let `A : PReg(r, r') × β → PReg(p, p') × α` intertwine the two parallel representations,
`(R_{p,p'}(U) ⊗ 1_α) A = A (R_{r,r'}(U) ⊗ 1_β)` for every `U ∈ U(q^n)` (`IsSectorIntertwiner`). Its polar isometry
`J = A†(AA†)^{-1/2}` (`Rqc.polarIso`, `RqcLean/Channel/PolarIsometry.lean`) carries every operator supported in
`ran A` (the range projection `Π = Rqc.rangeProj A`) isometrically into the lower sector with the larger reference
`β`, and commutes with every gate twirl (`polarIso_gateCE`) and with the global twirl. The consequence for entropy
bounds (`Drel_chanList_le_of_intertwiner`) is in `Misc/Designs/StrongKDesign/PairLevels/SectorLemmas.lean`.

Eisert's instance is `p = r + 1`, `p' = r' + 1`, `β = (Fin p × Fin p') × α` and `A = Σ_{ij} V_{ij} ⊗ ⟨ij|`, where
`V_{ij}` inserts the normalized EPR vector of `Reg n q` into the forward copy `i` and the conjugate copy `j`
(`eprIns`, `eprIso`, `isSectorIntertwiner_eprIso`); `ran A` is the paired sector `ran P` (`P = 1 − Q`, `Q` the
projector onto the common kernel of the pair operators). The identification `rangeProj (eprIso …) = 1 − Q` with the
pair projector of `RqcLean/Haar/Mixed/Commutant.lean` is not proved here; the statements are phrased with
`rangeProj (eprIso …)`.

`EntropyLe` is a statement about positive definite states; it extends to all states by density (`entropyLe_psd`).

## Main results

* `entropyLe_psd`: `EntropyLe n q p p' l θ` gives `D(Φρ‖EΦρ) ≤ 2θ²` for every state `ρ`, not only positive definite
  ones;
* `IsSectorIntertwiner`, `polarIso_gateCE`: the polar isometry of an intertwiner transports the gate twirls;
* `inRepCommutant_rangeProj`: `Π` is in the commutant of the upper representation;
* `eprIns`, `eprIso`, `isSectorIntertwiner_eprIso`: Eisert's EPR insertion maps (6.3)–(6.4) and their intertwining
  relation; `eprIns_mul_conjTranspose_apply`, `eprIso_mul_conjTranspose`: `A A† = (Σ_{ij} V_{ij} V_{ij}†) ⊗ 1`,
  with `V_{ij} V_{ij}†` the pair operator `q^{-n} Ω_{ij}`, so `rangeProj A` is the support projection of `Σ Ω_{ij}`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Density: the entropy hypothesis for all states -/

/-- **`EntropyLe` for all states.** The entropy hypothesis, stated for positive definite states, holds for every state
by continuity (`D(Φρ‖EΦρ) = S(EΦρ) − S(Φρ)` and the entropy is continuous on states). -/
theorem entropyLe_psd {p p' : ℕ} {l : List (Edge n)} {θ : ℝ} (h : EntropyLe n q p p' l θ) (α : Type)
    [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ 2 * θ ^ 2 := by
  set Φ := chanList (q := q) p p' α l
  set E := haarCE (n := n) (q := q) p p' α
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have hΦs : Set.MapsTo Φ (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ => mem_stateSet_chanList p p' α l hσ
  have hEs : Set.MapsTo E (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hF : ContinuousOn (fun σ => Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ)) (Rqc.stateSet _) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp (hEc.comp hΦc).continuousOn (hEs.comp hΦs)).sub
      (Rqc.continuousOn_vnEntropy_stateSet.comp hΦc.continuousOn hΦs)
  have heq : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α),
      Rqc.Drel (Φ σ) (E (Φ σ)) = Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ) := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' (hΦs hσ).1 (hΦs hσ).2
  refine Rqc.le_of_le_on_posDef (f := fun σ => Rqc.Drel (Φ σ) (E (Φ σ))) hρ
    ((hF ρ hρ).congr heq (heq ρ hρ)) continuousWithinAt_const (fun σ hσ hpd => h α σ hσ hpd)

/-! ## Transport along an intertwiner -/

section Transport

variable {p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `A` intertwines the parallel representations: `(R_{p,p'}(U) ⊗ 1_α) A = A (R_{r,r'}(U) ⊗ 1_β)` for every
unitary `U` on `Reg n q`. -/
def IsSectorIntertwiner (p p' r r' : ℕ) (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ) : Prop :=
  ∀ U : UG (Reg n q), (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * A =
    A * (parRepA r r' β U : Matrix (PReg n q r r' × β) (PReg n q r r' × β) ℂ)

variable {A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ}

/-- The polar isometry transports every gate twirl. -/
theorem polarIso_gateCE (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * gateCE p p' α e X * (Rqc.polarIso A)ᴴ =
      gateCE r r' β e (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) :=
  Rqc.polarIso_groupTwirl _ ((parRepA p p' α).comp (gateRep e)) ((parRepA r r' β).comp (gateRep e))
    (fun g => hA (gateRep e g)) X

/-- The range projection lies in the commutant of the upper representation. -/
theorem inRepCommutant_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) :
    Rqc.InRepCommutant (parRepA p p' α) (Rqc.rangeProj A) := fun U =>
  (Rqc.rangeProj_mul_comm (parRepA p p' α U).2 (parRepA r r' β U).2 (hA U)).symm

end Transport

/-! ## Eisert's EPR insertions -/

section EPR

variable {r r' : ℕ}

/-- The normalization `1/√(q^n)` of the EPR vector of `Reg n q`. -/
def eprCoef (n q : ℕ) : ℂ := ((Real.sqrt (Fintype.card (Reg n q) : ℝ))⁻¹ : ℝ)

/-- **Eisert's `V_{ij}`** (6.3): insert the normalized EPR vector `D^{-1/2} Σ_a |a⟩|a⟩` of `Reg n q` into the forward
copy `i` and the conjugate copy `j`, keeping the other copies in their order. -/
def eprIns (i : Fin (r + 1)) (j : Fin (r' + 1)) : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q r r') ℂ :=
  Matrix.of fun x y =>
    if x.1 i = x.2 j ∧ Fin.removeNth i x.1 = y.1 ∧ Fin.removeNth j x.2 = y.2 then eprCoef n q else 0

/-- A sum over `(m+1)`-tuples, split at the position `i`. -/
theorem sum_tuple_insertNth {m : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin (m + 1))
    (f : (Fin (m + 1) → Reg n q) → M) : ∑ z, f z = ∑ a, ∑ u, f (Fin.insertNth i a u) := by
  rw [← (Fin.insertNthEquiv (fun _ => Reg n q) i).sum_comp, Fintype.sum_prod_type]; rfl

theorem eprIns_apply_insertNth (i : Fin (r + 1)) (j : Fin (r' + 1)) (a b : Reg n q) (u : Fin r → Reg n q)
    (w : Fin r' → Reg n q) (y : PReg n q r r') :
    eprIns i j (Fin.insertNth i a u, Fin.insertNth j b w) y =
      if w = y.2 then (if a = b then (if u = y.1 then eprCoef n q else 0) else 0) else 0 := by
  simp only [eprIns, of_apply, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  by_cases h1 : w = y.2 <;> by_cases h2 : a = b <;> by_cases h3 : u = y.1 <;> simp [h1, h2, h3]

/-- `R_{r+1,r'+1}(U)` at an inserted pair of columns. -/
theorem parRep_insertNth (U : Matrix (Reg n q) (Reg n q) ℂ) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (x : PReg n q (r + 1) (r' + 1)) (a b : Reg n q) (u : Fin r → Reg n q) (w : Fin r' → Reg n q) :
    parRep (r + 1) (r' + 1) U x (Fin.insertNth i a u, Fin.insertNth j b w) =
      U (x.1 i) a * star (U (x.2 j) b) *
        parRep r r' U (Fin.removeNth i x.1, Fin.removeNth j x.2) (u, w) := by
  simp only [parRep, of_apply]
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth]
  ring

/-- **The EPR insertion intertwines** (Eisert (6.3)): `R_{r+1,r'+1}(U) V_{ij} = V_{ij} R_{r,r'}(U)` for unitary `U`
(the EPR vector is invariant under `U ⊗ Ū`). -/
theorem parRep_mul_eprIns {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    parRep (r + 1) (r' + 1) U * eprIns i j = eprIns (n := n) (q := q) i j * parRep r r' U := by
  ext x y
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  set xr : PReg n q r r' := (Fin.removeNth i x.1, Fin.removeNth j x.2) with hxr
  have hL : ∑ z, parRep (r + 1) (r' + 1) U x z * eprIns i j z y =
      ∑ a, U (x.1 i) a * star (U (x.2 j) a) * parRep r r' U xr y * eprCoef n q := by
    rw [Fintype.sum_prod_type, sum_tuple_insertNth i]
    simp_rw [sum_tuple_insertNth j, eprIns_apply_insertNth, parRep_insertNth, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hR : ∑ w, eprIns i j x w * parRep r r' U w y =
      if x.1 i = x.2 j then eprCoef n q * parRep r r' U xr y else 0 := by
    rw [Finset.sum_eq_single xr]
    · simp only [eprIns, of_apply, hxr, and_true]
      split_ifs <;> simp
    · intro w _ hw
      simp only [eprIns, of_apply]
      rw [ite_eq_right_iff.2 (fun h => absurd (Prod.ext h.2.1.symm h.2.2.symm) hw), zero_mul]
    · simp
  have hsum : ∑ a, U (x.1 i) a * star (U (x.2 j) a) = if x.1 i = x.2 j then 1 else 0 := by
    have h := congrFun (congrFun hUU (x.1 i)) (x.2 j)
    rw [Matrix.mul_apply, one_apply] at h
    simpa [conjTranspose_apply] using h
  change ∑ z, parRep (r + 1) (r' + 1) U x z * eprIns (n := n) (q := q) i j z y
    = ∑ w, eprIns (n := n) (q := q) i j x w * parRep r r' U w y
  rw [hL, hR, ← Finset.sum_mul, ← Finset.sum_mul, hsum]
  split_ifs <;> ring

/-- **Eisert's `A`** (6.4) with the reference: `A ((ψ_{ij})_{ij} ⊗ t) = Σ_{ij} V_{ij} ψ_{ij} ⊗ t`, a map from the
`(r, r')` sector with reference `(Fin (r+1) × Fin (r'+1)) × α` (the multiplicity register `ℂ^{pp'}` joined to the
reference) to the `(r+1, r'+1)` sector with reference `α`. -/
def eprIso (r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ :=
  Matrix.of fun xs yt => eprIns yt.2.1.1 yt.2.1.2 xs.1 yt.1 * (if xs.2 = yt.2.2 then 1 else 0)

/-- `A` intertwines the two parallel representations (Eisert (6.2) for `A`). -/
theorem isSectorIntertwiner_eprIso (r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    IsSectorIntertwiner (n := n) (q := q) (r + 1) (r' + 1) r r' α ((Fin (r + 1) × Fin (r' + 1)) × α)
      (eprIso r r' α) := by
  intro U
  ext ⟨x, s⟩ ⟨y, ⟨i, j⟩, t⟩
  have h := congrFun (congrFun (parRep_mul_eprIns (n := n) (q := q) U.2 i j) x) y
  change ∑ z, parRep (r + 1) (r' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) x z * eprIns (n := n) (q := q) i j z y
    = ∑ w, eprIns (n := n) (q := q) i j x w * parRep r r' (U : Matrix (Reg n q) (Reg n q) ℂ) w y at h
  change ∑ zs : PReg n q (r + 1) (r' + 1) × α,
      (parRepA (r + 1) (r' + 1) α U : Matrix _ _ ℂ) (x, s) zs * eprIso r r' α zs (y, (i, j), t) =
    ∑ wk : PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α),
      eprIso r r' α (x, s) wk * (parRepA r r' ((Fin (r + 1) × Fin (r' + 1)) × α) U : Matrix _ _ ℂ) wk (y, (i, j), t)
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [coe_parRepA, kroneckerMap_apply, eprIso, of_apply]
  have hL : ∀ z : PReg n q (r + 1) (r' + 1), (∑ s' : α,
      parRep (r + 1) (r' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) x z * (1 : Matrix α α ℂ) s s' *
        (eprIns i j z y * if s' = t then 1 else 0)) =
      parRep (r + 1) (r' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) x z * eprIns i j z y * (if s = t then 1 else 0) := by
    intro z
    rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [one_apply, Ne.symm hs']) (by simp)]
    simp
  have hR : ∀ w : PReg n q r r', (∑ kt : (Fin (r + 1) × Fin (r' + 1)) × α,
      eprIns kt.1.1 kt.1.2 x w * (if s = kt.2 then 1 else 0) *
        (parRep r r' (U : Matrix (Reg n q) (Reg n q) ℂ) w y *
          (1 : Matrix ((Fin (r + 1) × Fin (r' + 1)) × α) ((Fin (r + 1) × Fin (r' + 1)) × α) ℂ) kt ((i, j), t))) =
      eprIns i j x w * parRep r r' (U : Matrix (Reg n q) (Reg n q) ℂ) w y * (if s = t then 1 else 0) := by
    intro w
    rw [Finset.sum_eq_single (((i, j), t) : (Fin (r + 1) × Fin (r' + 1)) × α)
      (fun kt _ hkt => by simp [one_apply, hkt]) (by simp)]
    simp only [one_apply_eq, mul_one]
    ring
  simp only [hL, hR]
  rw [← Finset.sum_mul, ← Finset.sum_mul, h]

/-- `|c|² = 1/q^n` for the EPR normalization. -/
theorem eprCoef_mul_star : eprCoef n q * star (eprCoef n q) = ((Fintype.card (Reg n q) : ℝ)⁻¹ : ℝ) := by
  simp only [eprCoef, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **The pair operator.** `V_{ij} V_{ij}†` is `q^{-n}` times the pair operator `Ω_{ij}` of the copies `i` (forward)
and `j` (conjugate): its entry at `(x, x')` is `q^{-n}` when `x` and `x'` both pair copy `i` with copy `j`
(`x_i = x̄_j`, `x'_i = x̄'_j`) and agree on all other copies, and `0` otherwise. -/
theorem eprIns_mul_conjTranspose_apply (i : Fin (r + 1)) (j : Fin (r' + 1)) (x x' : PReg n q (r + 1) (r' + 1)) :
    (eprIns (n := n) (q := q) i j * (eprIns (n := n) (q := q) i j)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) x x' =
      if x.1 i = x.2 j ∧ x'.1 i = x'.2 j ∧ Fin.removeNth i x'.1 = Fin.removeNth i x.1 ∧
          Fin.removeNth j x'.2 = Fin.removeNth j x.2
        then (((Fintype.card (Reg n q) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  have hc : eprCoef n q * (starRingEnd ℂ) (eprCoef n q) = ((q : ℂ) ^ n)⁻¹ := by
    rw [← Complex.star_def, eprCoef_mul_star]; simp
  change ∑ y, eprIns i j x y * star (eprIns (n := n) (q := q) i j x' y) = _
  rw [Finset.sum_eq_single (Fin.removeNth i x.1, Fin.removeNth j x.2)]
  · simp only [eprIns, of_apply, and_true]
    by_cases h1 : x.1 i = x.2 j <;> by_cases h2 : x'.1 i = x'.2 j <;>
      by_cases h3 : Fin.removeNth i x'.1 = Fin.removeNth i x.1 <;>
      by_cases h4 : Fin.removeNth j x'.2 = Fin.removeNth j x.2 <;>
      simp [h1, h2, h3, h4, hc]
  · intro w _ hw
    simp only [eprIns, of_apply]
    rw [ite_eq_right_iff.2 (fun h => absurd (Prod.ext h.2.1.symm h.2.2.symm) hw), zero_mul]
  · simp

/-- `A A† = (Σ_{ij} V_{ij} V_{ij}†) ⊗ 1_α`: the range projection of Eisert's `A` (`rangeProj (eprIso r r' α)`) is
the support projection of the sum of the pair operators, i.e. `1 − Q` with `Q` the projector onto their common kernel
(Eisert (5.2)). -/
theorem eprIso_mul_conjTranspose (r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    eprIso (n := n) (q := q) r r' α * (eprIso r r' α)ᴴ =
      (∑ i, ∑ j, eprIns (n := n) (q := q) i j * (eprIns i j)ᴴ) ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  change ∑ yt : PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α),
      eprIso r r' α (x, s) yt * star (eprIso (n := n) (q := q) r r' α (x', s') yt) = _
  simp only [eprIso, of_apply, kroneckerMap_apply, Matrix.sum_apply, one_apply, Fintype.sum_prod_type]
  have ht : ∀ a b : ℂ, ∑ t : α, (a * if s = t then 1 else 0) * star (b * if s' = t then 1 else 0) =
      a * star b * if s = s' then 1 else 0 := fun a b => by
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    by_cases hss : s = s'
    · simp [hss]
    · have hss' : ¬s' = s := fun h => hss h.symm
      simp [hss, hss']
  simp only [ht, ← Finset.sum_mul]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun y1 _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)) ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ => ?_))
  exact (Fintype.sum_prod_type (fun y : PReg n q r r' => eprIns i j x y * star (eprIns i j x' y))).symm

end EPR

end StrongKDesign
