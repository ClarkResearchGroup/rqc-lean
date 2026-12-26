import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Designs.KCopies.Pairs.SectorData
import Designs.KCopies.Pairs.GlobalPairsCentral
import Misc.Designs.StrongKDesign.BlockMiddle.GlueChain
import Misc.Designs.StrongKDesign.BlockMiddle.MixedIndep
import Misc.Designs.StrongKDesign.BlockMiddle.Tv
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# The sectors of a block middle in total variation

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, work package 7. Fix a tile tree `C`, block circuits `circ i`
(`LocalApprox` with accuracy `δ`), the blocks of layer `b` in any order (`L₁`) followed by those of layer `!b`
(`L₂`), and a prefix `l₀` (the seed). `Φ = chanList (l₀ ++ (L₁ ++ L₂).flatMap circ)`, `E = haarCE`.

* **Ordinary sectors** (`tvLe_ordinary`, `p = 0` or `p' = 0`): replacing every block circuit by its exact twirl
  costs `t δ` (hybrid argument, `tvLe_ceComp_hybrid`); the exact twirls are `≤_CP c^{t−1} E` (`cpLe_ceComp_regionCE`),
  which costs `c^{t−1} − 1` (`tvLe_of_cpLe`).
* **The sector without a global pair** (`tvLe_qsector`, inputs supported on `Q = 1 − P`, `P = pairProj`): replace
  every block circuit by the independent twirl `F_B`; at a block, the cost is `δ` (`LocalApprox`) plus
  `tr(P_B X) + ζ ≤ τ + ζ` (`tvLe_regionCE_latIndepCE` and the local pair weight `PairWeightLe` after the seed and
  the preceding blocks). The independent twirls are `≤_CP c^{2(t−1)} F_univ` (`cpLe_ceComp_latIndepCE`), and
  `F_univ` is within `τ + ζ` of `E` on the state after the seed.
* **Mixed sectors** (`tvLe_mixed_step`, `(r + 1, r' + 1)`): split `ρ = PρP + QρQ + (PρQ + QρP)`. The `P` part is a
  state of the lower sector `(r, r')` with a larger reference (polar isometry of Eisert's `A`, `DiffLe.of_isometry`);
  the `Q` part is the previous item; the off-diagonal part has `E(PρQ + QρP) = 0` (`pairCentral`), and after making
  the first block exact (cost `2δ`) it is `Φ_rest(PσQ + QσP)` with `σ = E_{B₁}(Φ_W ρ)`, `PσQ = Pσ(P_B − P)`, which
  Cauchy–Schwarz bounds by `√tr((P_B − P)σ) ≤ √τ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Generalities -/

section Gen

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem chanList_flatMap {κ : Type*} (circ : κ → List (Edge n)) :
    ∀ L : List κ, chanList (q := q) p p' α (L.flatMap circ) = ceComp (fun i => chanList p p' α (circ i)) L
  | [] => rfl
  | i :: L => by
    rw [List.flatMap_cons, ceComp_cons, ← chanList_flatMap circ L]
    exact LinearMap.ext fun X => chanList_append p p' α _ _ X

theorem tvContr_chanList : ∀ l : List (Edge n), TvContr (chanList (q := q) p p' α l)
  | [] => tvContr_id
  | e :: l => (tvContr_chanList l).comp (isCondExp_gateCE p p' α e).tvContr

end Gen

section CE

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}

theorem trace_ceComp (hF : ∀ i, Rqc.IsCondExp (F i)) :
    ∀ (L : List κ) (X : Matrix ι ι ℂ), (ceComp F L X).trace = X.trace
  | [], _ => rfl
  | i :: L, X => by
    rw [ceComp_cons, LinearMap.comp_apply, trace_ceComp hF L, (hF i).trace]

theorem posSemidef_ceComp (hF : ∀ i, Rqc.IsCondExp (F i)) :
    ∀ (L : List κ) {X : Matrix ι ι ℂ}, X.PosSemidef → (ceComp F L X).PosSemidef
  | [], _, hX => hX
  | i :: L, _, hX => by
    rw [ceComp_cons, LinearMap.comp_apply]
    exact posSemidef_ceComp hF L ((hF i).posSemidef _ hX)

theorem tvContr_ceComp_of_condExp (hF : ∀ i, Rqc.IsCondExp (F i)) (L : List κ) : TvContr (ceComp F L) :=
  tvContr_ceComp (fun i => (hF i).tvContr) L

/-- **From states to positive inputs with a support condition.** If a linear `G` satisfies `DiffLe (G ρ) e` on
every state with `M ρ = ρ`, then `DiffLe (G X) (tr X · e)` for every `X ⪰ 0` with `M X = X`. -/
theorem diffLe_of_supp {G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : Matrix ι ι ℂ} {e : ℝ}
    (h : ∀ ρ ∈ Rqc.stateSet ι, M * ρ = ρ → DiffLe (G ρ) e) {X : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hMX : M * X = X) : DiffLe (G X) (X.trace.re * e) := by
  have hw : 0 ≤ X.trace.re := (Complex.le_def.1 hX.trace_nonneg).1
  rcases hw.eq_or_lt with h0 | hpos
  · have him : X.trace.im = 0 := ((Complex.le_def.1 hX.trace_nonneg).2).symm
    have hX0 : X = 0 := hX.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hX0
    rw [map_zero, ← h0, zero_mul]
    exact diffLe_zero
  · set w := X.trace.re with hwdef
    have hρ : ((w⁻¹ : ℝ) • X) ∈ Rqc.stateSet ι := by
      refine ⟨hX.smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [trace_smul, Complex.smul_re, smul_eq_mul, ← hwdef, inv_mul_cancel₀ hpos.ne']
    have hM : M * ((w⁻¹ : ℝ) • X) = (w⁻¹ : ℝ) • X := by rw [Matrix.mul_smul, hMX]
    have h1 := (h _ hρ hM).smul w
    have e1 : w • G ((w⁻¹ : ℝ) • X) = G X := by
      rw [← LinearMap.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [e1, abs_of_pos hpos] at h1
    exact h1

end CE

/-- The two layers together list every tile once. -/
theorem TileTree.length_layers (C : TileTree n) (b : Bool) {L₁ L₂ : List (Fin C.t)}
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) : (L₁ ++ L₂).length = C.t := by
  rw [List.length_append, h₁.length_eq, h₂.length_eq]
  have e : ((List.finRange C.t).filter fun i => C.layer i = !b) =
      (List.finRange C.t).filter fun i => !decide (C.layer i = b) := by
    refine List.filter_congr fun i _ => ?_
    cases C.layer i <;> cases b <;> rfl
  rw [e, ← List.length_append]
  have := List.filter_append_perm (fun i => decide (C.layer i = b)) (List.finRange C.t)
  rw [this.length_eq, List.length_finRange]

theorem TileTree.card_block_ge (C : TileTree n) {ℓ : ℕ} (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (i : Fin C.t) :
    ℓ ≤ (C.block i).card :=
  (hℓ i).trans (Finset.card_le_card (C.tile_subset_block i))

/-! ## Ordinary sectors -/

section Ordinary

variable (C : TileTree n) (circ : Fin C.t → List (Edge n))

/-- **Ordinary sectors.** For `p = 0` or `p' = 0` with `p + p' ≤ k` and `2 k² ≤ q^ℓ`, after any prefix `l₀`:
`TV(Φρ, Eρ) ≤ t δ + (c^{t−1} − 1)`, `c = glueC q k ℓ`. -/
theorem tvLe_ordinary (hq : 1 ≤ q) {k ℓ p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (h2r : 2 * k ^ 2 ≤ q ^ ℓ) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) {δ : ℝ}
    (hloc : ∀ i, LocalApprox q k (C.block i) (circ i) δ) (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) (l₀ : List (Edge n))
    (α : Type) [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    TvLe (chanList p p' α (l₀ ++ (L₁ ++ L₂).flatMap circ) ρ) (haarCE p p' α ρ)
      (C.t * δ + (glueC q k ℓ ^ (C.t - 1) - 1)) := by
  set σ := chanList p p' α l₀ ρ with hσdef
  have hσ : σ ∈ Rqc.stateSet _ := mem_stateSet_chanList p p' α l₀ hρ
  rw [chanList_append, ← hσdef, chanList_flatMap, ← haarCE_chanList p p' α l₀ ρ, ← hσdef]
  have h1 := tvLe_ceComp_hybrid (Φ := fun i => chanList (q := q) p p' α (circ i))
    (Ψ := fun i => regionCE p p' α (C.block i)) (fun i => (isCondExp_regionCE p p' α _).tvContr)
    (fun _ => δ) (L₁ ++ L₂) σ fun pre i post _ => by
      refine hloc i p p' hpk α _ ?_
      rw [← chanList_flatMap]
      exact mem_stateSet_chanList p p' α _ hσ
  have h2 := tvLe_of_cpLe (one_le_pow₀ (one_le_glueC q k ℓ))
    (cpLe_ceComp_regionCE p p' α hq hs hpk h2r C hℓ b L₁ L₂ h₁ h₂)
    (trace_ceComp (fun i => isCondExp_regionCE p p' α _) _) (isCondExp_haarCE p p' α).trace
    (fun X hX => posSemidef_ceComp (fun i => isCondExp_regionCE p p' α _) _ hX) hσ
  have hsum : ((L₁ ++ L₂).map fun _ => δ).sum = C.t * δ := by
    rw [List.map_const', List.sum_replicate, C.length_layers b h₁ h₂, nsmul_eq_mul]
  rw [hsum] at h1
  exact h1.trans h2

end Ordinary

/-! ## The sector without a global pair -/

section QSector

variable (C : TileTree n) (circ : Fin C.t → List (Edge n))

/-- **The `Q` sector.** In the sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`, for every state `σ₀` supported on
`Q = 1 − pairProj`: `TV(Φσ₀, Eσ₀) ≤ t (δ + τ + ζ) + (c^{2(t−1)} − 1) + (τ + ζ)`, if every region of at least `ℓ`
sites has local pair weight `≤ τ` after the seed `lW` and any further edge list (`PairWeightLe`), `ζ_B ≤ ζ < 1`
and `α_B > 0`. -/
theorem tvLe_qsector (hq : 1 ≤ q) {k ℓ r r' : ℕ} (hpk : r + 1 + (r' + 1) ≤ k) (h2r : 2 * k ^ 2 ≤ q ^ ℓ)
    (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (hℓn : ℓ ≤ n) {δ τ ζ : ℝ}
    (hloc : ∀ i, LocalApprox q k (C.block i) (circ i) δ) (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) (lW : List (Edge n))
    (hαB : ∀ B : Finset (Fin n), ℓ ≤ B.card → 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1))
    (hζB : ∀ B : Finset (Fin n), ℓ ≤ B.card → pairZeta (q ^ B.card) (r + 1) (r' + 1) ≤ ζ) (hζ1 : ζ < 1)
    (hw : ∀ (l' : List (Edge n)) (B : Finset (Fin n)), ℓ ≤ B.card → PairWeightLe n q r r' B (lW ++ l') τ)
    (α : Type) [Fintype α] [DecidableEq α]
    {σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ₀ : σ₀ ∈ Rqc.stateSet _) (hQ : (1 - pairProj (n := n) (q := q) r r' α) * σ₀ = σ₀) :
    TvLe (chanList (r + 1) (r' + 1) α (lW ++ (L₁ ++ L₂).flatMap circ) σ₀) (haarCE (r + 1) (r' + 1) α σ₀)
      (C.t * (δ + (τ + ζ)) + ((glueC q k ℓ ^ (C.t - 1)) ^ 2 - 1) + (τ + ζ)) := by
  have hq0 : 0 < q := by omega
  set σ := chanList (r + 1) (r' + 1) α lW σ₀ with hσdef
  have hσ : σ ∈ Rqc.stateSet _ := mem_stateSet_chanList _ _ α lW hσ₀
  rw [chanList_append, ← hσdef, chanList_flatMap, ← haarCE_chanList _ _ α lW σ₀, ← hσdef]
  -- the cost of one block
  have hstep : ∀ (B : Finset (Fin n)), ℓ ≤ B.card → ∀ l' : List (Edge n),
      TvLe (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α (lW ++ l') σ₀))
        (latIndepCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α (lW ++ l') σ₀)) (τ + ζ) := by
    intro B hB l'
    have hX := mem_stateSet_chanList (q := q) (r + 1) (r' + 1) α (lW ++ l') hσ₀
    refine (tvLe_regionCE_latIndepCE hq0 (by omega) (by omega) B (hαB B hB) ((hζB B hB).trans_lt hζ1)
      hX).mono ?_
    have h1 := hw l' B hB α σ₀ hσ₀ hQ
    have h2 := hζB B hB
    have e : localPairProj B (r + 1) (r' + 1) α =
        1 - regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) := rfl
    rw [e]
    linarith
  have h1 := tvLe_ceComp_hybrid (Φ := fun i => chanList (q := q) (r + 1) (r' + 1) α (circ i))
    (Ψ := fun i => latIndepCE (r + 1) (r' + 1) α (C.block i))
    (fun i => (isCondExp_latIndepCE (r + 1) (r' + 1) α _).tvContr)
    (fun _ => δ + (τ + ζ)) (L₁ ++ L₂) σ fun pre i post _ => by
      have hX : ceComp (fun i => chanList (q := q) (r + 1) (r' + 1) α (circ i)) pre σ =
          chanList (r + 1) (r' + 1) α (lW ++ pre.flatMap circ) σ₀ := by
        rw [← chanList_flatMap, chanList_append]
      rw [hX]
      have hXs := mem_stateSet_chanList (q := q) (r + 1) (r' + 1) α (lW ++ pre.flatMap circ) hσ₀
      exact (hloc i (r + 1) (r' + 1) (by omega) α _ hXs).trans (hstep _ (C.card_block_ge hℓ i) _)
  have hsum : ((L₁ ++ L₂).map fun _ => δ + (τ + ζ)).sum = C.t * (δ + (τ + ζ)) := by
    rw [List.map_const', List.sum_replicate, C.length_layers b h₁ h₂, nsmul_eq_mul]
  rw [hsum] at h1
  have h2 := tvLe_of_cpLe (one_le_pow₀ (one_le_pow₀ (one_le_glueC q k ℓ)))
    (cpLe_ceComp_latIndepCE (r + 1) (r' + 1) α hq (by omega) (by omega) h2r C hℓ b L₁ L₂ h₁ h₂)
    (trace_ceComp (fun i => isCondExp_latIndepCE (r + 1) (r' + 1) α _) _)
    (isCondExp_latIndepCE (r + 1) (r' + 1) α _).trace
    (fun X hX => posSemidef_ceComp (fun i => isCondExp_latIndepCE (r + 1) (r' + 1) α _) _ hX) hσ
  have h3 := hstep Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hℓn) []
  rw [List.append_nil, ← hσdef, ← haarCE_eq_regionCE_univ] at h3
  exact (h1.trans h2).trans h3.symm

end QSector

/-! ## Mixed sectors -/

section Mixed

/-- A map commuting with left and right multiplication by `P` maps the off-diagonal part `P X Q + Q X P`
(`Q = 1 − P`) of `X` to that of its image. -/
theorem map_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (P : Matrix ι ι ℂ) (hl : ∀ X, P * Φ X = Φ (P * X)) (hr : ∀ X, Φ X * P = Φ (X * P)) (X : Matrix ι ι ℂ) :
    Φ (P * X * (1 - P) + (1 - P) * X * P) = P * Φ X * (1 - P) + (1 - P) * Φ X * P := by
  have h1 : Φ (P * X) = P * Φ X := (hl X).symm
  have h2 : Φ (X * P) = Φ X * P := (hr X).symm
  have h3 : Φ (P * X * P) = P * Φ X * P := by rw [← hr, ← hl]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, map_add, map_sub, h1, h2, h3]

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- **The paired part as a lower sector.** A bound of the sector `(r, r')` (every reference) holds for every state
of the sector `(r + 1, r' + 1)` supported on `P = pairProj` (Eisert Lemma 6.1, total-variation form). -/
theorem diffLe_paired (l : List (Edge n)) {e : ℝ}
    (hlow : ∀ (β : Type) [Fintype β] [DecidableEq β] (ρ : Matrix (PReg n q r r' × β) (PReg n q r r' × β) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q r r' × β) → TvLe (chanList r r' β l ρ) (haarCE r r' β ρ) e)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet _) (hP : pairProj r r' α * ρ = ρ) :
    DiffLe (chanList (r + 1) (r' + 1) α l ρ - haarCE (r + 1) (r' + 1) α ρ) e := by
  have hA := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hPdef : pairProj (n := n) (q := q) r r' α = Rqc.rangeProj (eprIso r r' α) := rfl
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hcen := pairCentral n q r r' α
  set J := Rqc.polarIso (eprIso (n := n) (q := q) r r' α) with hJ
  have hJJ : Jᴴ * J = pairProj r r' α := Rqc.conjTranspose_polarIso_mul_polarIso _
  have hρP : ρ * pairProj r r' α = ρ := by
    have := congrArg conjTranspose hP
    rwa [conjTranspose_mul, hPh, hρ.1.isHermitian.eq] at this
  have h1 : pairProj r r' α * chanList (r + 1) (r' + 1) α l ρ = chanList (r + 1) (r' + 1) α l ρ := by
    rw [hPdef, rangeProj_mul_chanList hA, ← hPdef, hP]
  have h2 : chanList (r + 1) (r' + 1) α l ρ * pairProj r r' α = chanList (r + 1) (r' + 1) α l ρ := by
    rw [hPdef, chanList_mul_rangeProj hA, ← hPdef, hρP]
  have h3 : pairProj r r' α * haarCE (r + 1) (r' + 1) α ρ = haarCE (r + 1) (r' + 1) α ρ := by
    rw [hPdef, rangeProj_mul_haarCE hA, ← hPdef, hP]
  have h4 : haarCE (r + 1) (r' + 1) α ρ * pairProj r r' α = haarCE (r + 1) (r' + 1) α ρ := by
    rw [← hcen, h3]
  refine DiffLe.of_isometry (J := J) (Rqc.polarIso_mul_conjTranspose_idem (eprIso (n := n) (q := q) r r' α)) ?_ ?_
  · rw [hJJ, Matrix.mul_sub, Matrix.sub_mul, h1, h3, h2, h4]
  · rw [Matrix.mul_sub, Matrix.sub_mul, polarIso_chanList hA, polarIso_haarCE hA]
    have hσ : J * ρ * Jᴴ ∈ Rqc.stateSet (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) := by
      refine ⟨hρ.1.mul_mul_conjTranspose_same J, ?_⟩
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ, hP]
      exact hρ.2
    exact tvLe_iff_diffLe.1 (hlow ((Fin (r + 1) × Fin (r' + 1)) × α) _ hσ)

/-- **The off-diagonal part after an exact block twirl.** For a state `Y`, `σ = E_B Y` and the weight bound
`tr(σ (P_B − P)) ≤ τ`: `DiffLe (P σ Q + Q σ P) √τ`. -/
theorem diffLe_offdiag (hq : 0 < q) (B : Finset (Fin n)) {τ : ℝ}
    {Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hY : Y ∈ Rqc.stateSet _)
    (hτ : (regionCE (r + 1) (r' + 1) α B Y * (localPairProj B (r + 1) (r' + 1) α - pairProj r r' α)).trace.re
      ≤ τ) :
    DiffLe (pairProj r r' α * regionCE (r + 1) (r' + 1) α B Y * (1 - pairProj r r' α) +
      (1 - pairProj r r' α) * regionCE (r + 1) (r' + 1) α B Y * pairProj r r' α) (√τ) := by
  have hcomm := regionCE_mul_localPairProj B (r + 1) (r' + 1) α Y
  have hPPB := pairProj_mul_localPairProj (r := r) (r' := r') B α hq
  have hPBP := localPairProj_mul_pairProj (r := r) (r' := r') B α hq
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPBh := conjTranspose_localPairProj (q := q) B (r + 1) (r' + 1) α
  have hPBPB := localPairProj_mul_self (q := q) B (r + 1) (r' + 1) α
  have hσ : (regionCE (r + 1) (r' + 1) α B Y).PosSemidef := (isCondExp_regionCE _ _ α B).posSemidef Y hY.1
  have hσtr : (regionCE (r + 1) (r' + 1) α B Y).trace.re = 1 := by
    rw [(isCondExp_regionCE _ _ α B).trace]; exact hY.2
  generalize regionCE (r + 1) (r' + 1) α B Y = σ at hcomm hσ hσtr hτ ⊢
  generalize pairProj (n := n) (q := q) r r' α = P at hPPB hPBP hPh hPP hτ ⊢
  generalize localPairProj (q := q) B (r + 1) (r' + 1) α = PB at hcomm hPPB hPBP hPBh hPBPB hτ ⊢
  set R := PB - P with hR
  have hRh : Rᴴ = R := by rw [hR, conjTranspose_sub, hPBh, hPh]
  have hRR : R * R = R := by
    rw [hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPBPB, hPBP, hPPB, hPP]; abel
  have e1 : P * σ * (1 - P) = P * σ * Rᴴ := by
    rw [hRh, hR, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc P σ PB, hcomm,
      ← Matrix.mul_assoc, hPPB]
  have e2 : (1 - P) * σ * P = R * σ * Pᴴ := by
    rw [hPh, hR]
    simp only [Matrix.sub_mul, Matrix.one_mul]
    rw [← hcomm, Matrix.mul_assoc σ PB P, hPBP]
  rw [e1, e2]
  intro Ω _ M hM hs
  have hb : (R * σ * Rᴴ).trace.re ≤ τ := by
    rw [hRh, Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]; exact hτ
  have hb0 : 0 ≤ (R * σ * Rᴴ).trace.re := (Complex.le_def.1 (hσ.mul_mul_conjTranspose_same R).trace_nonneg).1
  have hcyc : ∀ A : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ, A * A = A →
      (A * σ * A).trace = (A * σ).trace := fun A hA => by rw [Matrix.trace_mul_cycle, hA]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have ha : (P * σ * Pᴴ).trace.re ≤ 1 := by
    have hQ : 0 ≤ ((1 - P) * σ * (1 - P)ᴴ).trace.re :=
      (Complex.le_def.1 (hσ.mul_mul_conjTranspose_same (1 - P)).trace_nonneg).1
    rw [hQh, hcyc _ hQQ, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσtr] at hQ
    rw [hPh, hcyc _ hPP]
    linarith
  have ha0 : 0 ≤ (P * σ * Pᴴ).trace.re := (Complex.le_def.1 (hσ.mul_mul_conjTranspose_same P).trace_nonneg).1
  have hs1 := sum_abs_re_trace_le_sqrt hM hs hσ P R
  have hs2 := sum_abs_re_trace_le_sqrt hM hs hσ R P
  have htri : ∑ o, |(M o * (P * σ * Rᴴ + R * σ * Pᴴ)).trace.re| ≤
      ∑ o, |(M o * (P * σ * Rᴴ)).trace.re| + ∑ o, |(M o * (R * σ * Pᴴ)).trace.re| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [Matrix.mul_add, trace_add, Complex.add_re]
    exact abs_add_le _ _
  have hsa : √((P * σ * Pᴴ).trace.re) ≤ 1 := Real.sqrt_le_one.2 ha
  have hsb : √((R * σ * Rᴴ).trace.re) ≤ √τ := Real.sqrt_le_sqrt hb
  have h0a := Real.sqrt_nonneg ((P * σ * Pᴴ).trace.re)
  have h0b := Real.sqrt_nonneg ((R * σ * Rᴴ).trace.re)
  have hprod : √((P * σ * Pᴴ).trace.re) * √((R * σ * Rᴴ).trace.re) ≤ √τ := by
    calc _ ≤ 1 * √((R * σ * Rᴴ).trace.re) := mul_le_mul_of_nonneg_right hsa h0b
      _ ≤ √τ := by rw [one_mul]; exact hsb
  have hprod' : √((R * σ * Rᴴ).trace.re) * √((P * σ * Pᴴ).trace.re) ≤ √τ := by rw [mul_comm]; exact hprod
  linarith

theorem pairProj_mul_chanList' (l' : List (Edge n)) (X : Matrix (PReg n q (r + 1) (r' + 1) × α) _ ℂ) :
    pairProj r r' α * chanList (r + 1) (r' + 1) α l' X = chanList (r + 1) (r' + 1) α l' (pairProj r r' α * X) :=
  rangeProj_mul_chanList (isSectorIntertwiner_eprIso r r' α) l' X

theorem chanList_mul_pairProj' (l' : List (Edge n)) (X : Matrix (PReg n q (r + 1) (r' + 1) × α) _ ℂ) :
    chanList (r + 1) (r' + 1) α l' X * pairProj r r' α = chanList (r + 1) (r' + 1) α l' (X * pairProj r r' α) :=
  chanList_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) l' X

/-- A conditional expectation fixing `P` commutes with multiplication by `P` on both sides. -/
theorem condExp_mul_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) {P : Matrix ι ι ℂ} (hP : E P = P) :
    (∀ X, P * E X = E (P * X)) ∧ (∀ X, E X * P = E (X * P)) := by
  refine ⟨fun X => ?_, fun X => ?_⟩
  · have := hE.mul_left P X; rw [hP] at this; exact this.symm
  · have := hE.mul_right X P; rw [hP] at this; exact this.symm

/-- **The global twirl kills the off-diagonal part**: `E(PρQ + QρP) = 0` (`P` central in the fixed algebra). -/
theorem haarCE_offdiag (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    haarCE (r + 1) (r' + 1) α (pairProj r r' α * ρ * (1 - pairProj r r' α) +
      (1 - pairProj r r' α) * ρ * pairProj r r' α) = 0 := by
  have hEP : haarCE (n := n) (q := q) (r + 1) (r' + 1) α (pairProj r r' α) = pairProj r r' α :=
    haarCE_of_inRepCommutant (inRepCommutant_pairProj α)
  obtain ⟨hl, hr⟩ := condExp_mul_proj (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α) hEP
  rw [map_offdiag _ _ hl hr]
  have hcen := pairCentral n q r r' α ρ
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  generalize haarCE (r + 1) (r' + 1) α ρ = Y at hcen ⊢
  generalize pairProj (n := n) (q := q) r r' α = P at hcen hPP ⊢
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  rw [Matrix.mul_assoc (1 - P) Y P, ← hcen, ← Matrix.mul_assoc (1 - P) P Y, hQP, Matrix.zero_mul, add_zero, hcen,
    Matrix.mul_assoc, hPQ, Matrix.mul_zero]

/-- **The off-diagonal part of the circuit output** with the first block made exact. -/
theorem diffLe_offdiag_exact (hq : 0 < q) (lW lR : List (Edge n)) (B : Finset (Fin n)) {τ : ℝ}
    (hw : PairWeightLe n q r r' B lW τ) (hτ : 0 ≤ τ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ ∈ Rqc.stateSet _) :
    DiffLe (chanList (r + 1) (r' + 1) α lR (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α lW
      (pairProj r r' α * ρ * (1 - pairProj r r' α) + (1 - pairProj r r' α) * ρ * pairProj r r' α)))) (√τ) := by
  have hRP : regionCE (r + 1) (r' + 1) α B (pairProj r r' α) = pairProj r r' α :=
    regionCE_pairProj (n := n) (q := q) (r := r) (r' := r') α B
  obtain ⟨hl, hr⟩ := condExp_mul_proj (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B) hRP
  rw [map_offdiag _ _ (pairProj_mul_chanList' α lW) (chanList_mul_pairProj' α lW), map_offdiag _ _ hl hr]
  refine tvContr_chanList _ _ α lR _ _ ?_
  have hY := mem_stateSet_chanList (q := q) (r + 1) (r' + 1) α lW hρ
  exact diffLe_offdiag α hq B hY (weight_le_of_pairWeightLe hq hτ hw α hρ)

/-- **One level of the induction on `min(p, p')`.** In the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`), with the
block list `i₁ :: rest` after the seed `lW`: if the lower sector `(r, r')` is within `e₁` (every reference), the
`Q`-supported states are within `e₂`, the block circuits are `δ`-accurate and the local pair weight of the first
block after the seed is `≤ τ`, then every state is within `max e₁ e₂ + (2δ + √τ)`. -/
theorem tvLe_mixed_step (hq : 1 ≤ q) {k : ℕ} (hpk : r + 1 + (r' + 1) ≤ k) {κ : Type*}
    (circ : κ → List (Edge n)) (block : κ → Finset (Fin n)) {δ τ e₁ e₂ : ℝ} (hτ : 0 ≤ τ)
    (hloc : ∀ i, LocalApprox q k (block i) (circ i) δ) (lW : List (Edge n)) (i₁ : κ) (rest : List κ)
    (hw : PairWeightLe n q r r' (block i₁) lW τ)
    (hlow : ∀ (β : Type) [Fintype β] [DecidableEq β] (ρ : Matrix (PReg n q r r' × β) (PReg n q r r' × β) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q r r' × β) →
        TvLe (chanList r r' β (lW ++ (i₁ :: rest).flatMap circ) ρ) (haarCE r r' β ρ) e₁)
    (hQs : ∀ σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ₀ ∈ Rqc.stateSet _ → (1 - pairProj (n := n) (q := q) r r' α) * σ₀ = σ₀ →
        TvLe (chanList (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) σ₀) (haarCE (r + 1) (r' + 1) α σ₀) e₂)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ ∈ Rqc.stateSet _) :
    TvLe (chanList (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) ρ) (haarCE (r + 1) (r' + 1) α ρ)
      (max e₁ e₂ + (2 * δ + √τ)) := by
  have hq0 : 0 < q := by omega
  -- the difference map
  let G : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ →ₗ[ℂ] _ :=
    chanList (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) - haarCE (r + 1) (r' + 1) α
  have hGap : ∀ X, G X = chanList (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) X -
      haarCE (r + 1) (r' + 1) α X := fun X => rfl
  -- the map with the first block made exact, and its distance to the circuit
  let H : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ →ₗ[ℂ] _ :=
    chanList (r + 1) (r' + 1) α (rest.flatMap circ) ∘ₗ
      (chanList (r + 1) (r' + 1) α (circ i₁) - regionCE (r + 1) (r' + 1) α (block i₁)) ∘ₗ
        chanList (r + 1) (r' + 1) α lW
  have hHap : ∀ X, chanList (q := q) (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) X =
      H X + chanList (r + 1) (r' + 1) α (rest.flatMap circ) (regionCE (r + 1) (r' + 1) α (block i₁)
        (chanList (r + 1) (r' + 1) α lW X)) := fun X => by
    simp only [H, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, sub_add_cancel]
    rw [List.flatMap_cons, chanList_append, chanList_append]
  have hH : ∀ X, X.PosSemidef → DiffLe (H X) (X.trace.re * δ) := fun X hX =>
    diffLe_of_supp (M := 1) (fun ρ' hρ' _ => by
      have hY := mem_stateSet_chanList (q := q) (r + 1) (r' + 1) α lW hρ'
      have h1 := tvLe_iff_diffLe.1 (hloc i₁ (r + 1) (r' + 1) hpk α _ hY)
      have h2 := tvContr_chanList (q := q) (r + 1) (r' + 1) α (rest.flatMap circ) _ _ h1
      simpa only [H, LinearMap.comp_apply, LinearMap.sub_apply, map_sub] using h2) hX (Matrix.one_mul X)
  -- the decomposition of `ρ`
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hQh : (1 - pairProj (n := n) (q := q) r r' α)ᴴ = 1 - pairProj r r' α := by
    rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - pairProj (n := n) (q := q) r r' α) * (1 - pairProj r r' α) = 1 - pairProj r r' α := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hdec : ρ = pairProj r r' α * ρ * pairProj r r' α + (1 - pairProj r r' α) * ρ * (1 - pairProj r r' α) +
      (pairProj r r' α * ρ * (1 - pairProj r r' α) + (1 - pairProj r r' α) * ρ * pairProj r r' α) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hX₁ps : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same (pairProj (n := n) (q := q) r r' α); rwa [hPh] at this
  have hX₂ps : ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same (1 - pairProj (n := n) (q := q) r r' α); rwa [hQh] at this
  have htr1 : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re +
      ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re = 1 := by
    rw [Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_cycle, hQQ, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      Complex.sub_re, hρ.2]
    ring
  have hw1 := (Complex.le_def.1 hX₁ps.trace_nonneg).1
  have hw2 := (Complex.le_def.1 hX₂ps.trace_nonneg).1
  -- the three parts
  have hd1 : DiffLe (G (pairProj r r' α * ρ * pairProj r r' α))
      ((pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * e₁) :=
    diffLe_of_supp (M := pairProj r r' α) (fun ρ' hρ' hP' => by
      rw [hGap]; exact diffLe_paired α _ hlow hρ' hP') hX₁ps
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP])
  have hd2 : DiffLe (G ((1 - pairProj r r' α) * ρ * (1 - pairProj r r' α)))
      (((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * e₂) :=
    diffLe_of_supp (M := 1 - pairProj r r' α) (fun ρ' hρ' hQ' => by
      rw [hGap]; exact tvLe_iff_diffLe.1 (hQs ρ' hρ' hQ')) hX₂ps
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ])
  have hd3 : DiffLe (G (pairProj r r' α * ρ * (1 - pairProj r r' α) + (1 - pairProj r r' α) * ρ * pairProj r r' α))
      (2 * δ + √τ) := by
    have hHX := ((hH ρ hρ.1).add ((hH _ hX₁ps).neg.add (hH _ hX₂ps).neg))
    rw [hρ.2, ← map_neg, ← map_neg, ← map_add, ← map_add] at hHX
    have hex := diffLe_offdiag_exact α hq0 lW (rest.flatMap circ) (block i₁) hw hτ hρ
    have e : ρ + (-(pairProj r r' α * ρ * pairProj r r' α) +
        -((1 - pairProj r r' α) * ρ * (1 - pairProj r r' α))) =
        pairProj r r' α * ρ * (1 - pairProj r r' α) + (1 - pairProj r r' α) * ρ * pairProj r r' α := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [e] at hHX
    rw [hGap, haarCE_offdiag, sub_zero, hHap]
    have h3 : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * δ +
        ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * δ = δ := by
      rw [← add_mul, htr1, one_mul]
    exact (hHX.add hex).mono (by linarith)
  -- assemble
  have hsum := (hd1.add hd2).add hd3
  rw [← map_add, ← map_add, ← hdec, hGap] at hsum
  rw [tvLe_iff_diffLe]
  refine hsum.mono ?_
  have h1 : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * e₁ ≤
      (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * max e₁ e₂ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hw1
  have h2 : ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * e₂ ≤
      ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * max e₁ e₂ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hw2
  have h3 : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * max e₁ e₂ +
      ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * max e₁ e₂ = max e₁ e₂ := by
    rw [← add_mul, htr1, one_mul]
  linarith

end Mixed

end StrongKDesign
