import RqcLean.Channel.PolarIsometry
import Designs.KCopies.Averages.EntropyToError

/-!
# The paired sector as a lower-order sector (Eisert Lemma 6.1)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) §6.1; roadmap milestone P10. Notation of
`Designs/KCopies/Averages/Circuit.lean`: `parRepA p p' α U = R_{p,p'}(U) ⊗ 1_α`, `haarCE`, `gateCE`, `chanList`.

Let `A : PReg(r, r') × β → PReg(p, p') × α` intertwine the two parallel representations,
`(R_{p,p'}(U) ⊗ 1_α) A = A (R_{r,r'}(U) ⊗ 1_β)` for every `U ∈ U(q^n)` (`IsSectorIntertwiner`). Its polar isometry
`J = A†(AA†)^{-1/2}` (`Rqc.polarIso`, `RqcLean/Channel/PolarIsometry.lean`) carries every operator supported in
`ran A` (the range projection `Π = Rqc.rangeProj A`) isometrically into the lower sector with the larger reference
`β`, and commutes with every gate twirl and with the global twirl. Relative entropy is invariant under `J`, so an
entropy bound of the lower sector (`EntropyLe n q r r' l θ`, any reference) holds for every state supported in
`ran A` in the upper sector, at the same depth (`Drel_chanList_le_of_intertwiner`).

Eisert's instance is `p = r + 1`, `p' = r' + 1`, `β = (Fin p × Fin p') × α` and `A = Σ_{ij} V_{ij} ⊗ ⟨ij|`, where
`V_{ij}` inserts the normalized EPR vector of `Reg n q` into the forward copy `i` and the conjugate copy `j`
(`eprIns`, `eprIso`, `isSectorIntertwiner_eprIso`); `ran A` is the paired sector `ran P` (`P = 1 − Q`, `Q` the
projector onto the common kernel of the pair operators). The identification `rangeProj (eprIso …) = 1 − Q` with the
pair projector of `RqcLean/Haar/Mixed/Commutant.lean` is not proved here; the statements are phrased with
`rangeProj (eprIso …)`.

Because the lower bound `EntropyLe` is assumed only for positive definite states and `J ρ J†` is not positive
definite, the lower bound is first extended to all states by density (`entropyLe_psd`).

## Main results

* `entropyLe_psd`: `EntropyLe n q p p' l θ` gives `D(Φρ‖EΦρ) ≤ 2θ²` for every state `ρ`, not only positive definite
  ones;
* `IsSectorIntertwiner`, `polarIso_haarCE`, `polarIso_gateCE`, `polarIso_chanList`: the polar isometry of an
  intertwiner transports the global twirl, the gate twirls and the circuit channels;
* `rangeProj_mul_chanList`, `chanList_mul_rangeProj`, `rangeProj_mul_haarCE`: the circuit channels and the global
  twirl preserve `ran Π`;
* `Drel_chanList_le_of_intertwiner`: **Eisert Lemma 6.1, consequence**: the lower-sector bound holds for every state
  of the upper sector supported in `ran A`, including all internal coherences;
* `eprIns`, `eprIso`, `isSectorIntertwiner_eprIso`: Eisert's EPR insertion maps (6.3)–(6.4) and their intertwining
  relation; `eprIns_mul_conjTranspose_apply`, `eprIso_mul_conjTranspose`: `A A† = (Σ_{ij} V_{ij} V_{ij}†) ⊗ 1`,
  with `V_{ij} V_{ij}†` the pair operator `q^{-n} Ω_{ij}`, so `rangeProj A` is the support projection of `Σ Ω_{ij}`; `Drel_chanList_le_of_paired`: the resulting bound for states in the paired sector of `(r+1, r'+1)`
  from `EntropyLe n q r r' l θ`.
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

/-- The polar isometry transports the global twirl: `J (E X) J† = E' (J X J†)`. -/
theorem polarIso_haarCE (hA : IsSectorIntertwiner p p' r r' α β A) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * haarCE p p' α X * (Rqc.polarIso A)ᴴ =
      haarCE r r' β (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) :=
  Rqc.polarIso_groupTwirl _ (parRepA p p' α) (parRepA r r' β) hA X

/-- The polar isometry transports every gate twirl. -/
theorem polarIso_gateCE (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * gateCE p p' α e X * (Rqc.polarIso A)ᴴ =
      gateCE r r' β e (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) :=
  Rqc.polarIso_groupTwirl _ ((parRepA p p' α).comp (gateRep e)) ((parRepA r r' β).comp (gateRep e))
    (fun g => hA (gateRep e g)) X

/-- The polar isometry transports the circuit channel of every edge list. -/
theorem polarIso_chanList (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * chanList p p' α l X * (Rqc.polarIso A)ᴴ =
      chanList r r' β l (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, polarIso_gateCE hA]

/-- The range projection lies in the commutant of the upper representation. -/
theorem inRepCommutant_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) :
    Rqc.InRepCommutant (parRepA p p' α) (Rqc.rangeProj A) := fun U =>
  (Rqc.rangeProj_mul_comm (parRepA p p' α U).2 (parRepA r r' β U).2 (hA U)).symm

theorem rangeProj_mul_gateCE (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * gateCE p p' α e X = gateCE p p' α e (Rqc.rangeProj A * X) :=
  (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (gateRep e))
    (fun g => inRepCommutant_rangeProj hA (gateRep e g)) X).symm

theorem gateCE_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    gateCE p p' α e X * Rqc.rangeProj A = gateCE p p' α e (X * Rqc.rangeProj A) :=
  (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (gateRep e))
    (fun g => inRepCommutant_rangeProj hA (gateRep e g)) X).symm

/-- The circuit channels commute with left multiplication by `Π`. -/
theorem rangeProj_mul_chanList (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * chanList p p' α l X = chanList p p' α l (Rqc.rangeProj A * X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, rangeProj_mul_gateCE hA]

/-- The circuit channels commute with right multiplication by `Π`. -/
theorem chanList_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    chanList p p' α l X * Rqc.rangeProj A = chanList p p' α l (X * Rqc.rangeProj A) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, gateCE_mul_rangeProj hA]

/-- The global twirl commutes with left multiplication by `Π`. -/
theorem rangeProj_mul_haarCE (hA : IsSectorIntertwiner p p' r r' α β A) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * haarCE p p' α X = haarCE p p' α (Rqc.rangeProj A * X) :=
  (Rqc.groupTwirl_mul_left _ (inRepCommutant_rangeProj hA) X).symm

/-- **Eisert Lemma 6.1, consequence.** If `A` intertwines the `(p, p')` representation with reference `α` and the
`(r, r')` representation with reference `β`, then an entropy bound of the lower sector at depth `l`
(`EntropyLe n q r r' l θ`) holds for every state `ρ` of the upper sector supported in `ran A` (`Π ρ = ρ`,
`Π = rangeProj A`): `D(Φρ‖EΦρ) ≤ 2θ²`. Internal coherences of `ran A` are included; no inverse-Gram bound enters. -/
theorem Drel_chanList_le_of_intertwiner (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    {θ : ℝ} (hlow : EntropyLe n q r r' l θ) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) (hsupp : Rqc.rangeProj A * ρ = ρ) :
    Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ 2 * θ ^ 2 := by
  set J := Rqc.polarIso A with hJ
  set Pr := Rqc.rangeProj A with hPr
  have hJJ : Jᴴ * J = Pr := Rqc.conjTranspose_polarIso_mul_polarIso A
  have hPrh : Prᴴ = Pr := Rqc.conjTranspose_rangeProj A
  have hρh : ρᴴ = ρ := hρ.1.isHermitian.eq
  have hsupp' : ρ * Pr = ρ := by
    have := congrArg conjTranspose hsupp
    rwa [conjTranspose_mul, hPrh, hρh] at this
  set X := chanList p p' α l ρ with hX
  set Y := haarCE p p' α X with hY
  have hXps : X.PosSemidef := posSemidef_chanList p p' α l hρ.1
  have hYps : Y.PosSemidef := (isCondExp_haarCE p p' α).posSemidef X hXps
  have hPrX : Pr * X = X := by rw [hX, hPr, rangeProj_mul_chanList hA, hsupp]
  have hXPr : X * Pr = X := by rw [hX, hPr, chanList_mul_rangeProj hA, hsupp']
  have hPrY : Pr * Y = Y := by rw [hY, hPr, rangeProj_mul_haarCE hA, ← hPr, hPrX]
  have hiso := Rqc.Drel_conj_of_supp (K := J) hXps.isHermitian hYps.isHermitian (by rw [hJJ, hPrX])
    (by rw [hJJ, hXPr]) (by rw [hJJ, hPrY])
  rw [← hiso, hY, polarIso_haarCE hA, hX, polarIso_chanList hA]
  -- the transported state is a state of the lower sector
  have hσ : J * ρ * Jᴴ ∈ Rqc.stateSet (PReg n q r r' × β) := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same J, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ, hsupp]
    exact hρ.2
  exact entropyLe_psd hlow β hσ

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

/-- **Eisert Lemma 6.1** (the paired sector as a lower-order sector). An entropy bound of the `(r, r')` sector at depth
`l` (`EntropyLe n q r r' l θ`, every reference) holds at the same depth for every state of the `(r+1, r'+1)` sector
(reference `α`) supported in the range of Eisert's `A` (`rangeProj (eprIso r r' α)`, the paired sector `ran P`). -/
theorem Drel_chanList_le_of_paired {r r' : ℕ} (l : List (Edge n)) {θ : ℝ} (hlow : EntropyLe n q r r' l θ)
    (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hsupp : Rqc.rangeProj (eprIso r r' α) * ρ = ρ) :
    Rqc.Drel (chanList (r + 1) (r' + 1) α l ρ) (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α l ρ))
      ≤ 2 * θ ^ 2 :=
  Drel_chanList_le_of_intertwiner (isSectorIntertwiner_eprIso r r' α) l hlow hρ hsupp

end EPR

end StrongKDesign
