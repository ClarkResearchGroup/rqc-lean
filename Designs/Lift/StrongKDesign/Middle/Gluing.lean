import RqcLean.Haar.Weingarten.GluingSpectator
import RqcLean.Entropy.AdditiveGluing
import RqcLean.Channel.TwirlCommute
import StrongKDesign.Middle.LawCERegion
import StrongKDesign.Brickwork.Middle.Snake
import StrongKDesign.MiddleConst

/-!
# Additive gluing along the snake, ordinary sectors (Eisert Lemma 4.4)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P5; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
Lemma 4.4 in additive form. Notation of `StrongKDesign/Middle/LawCERegion.lean`: `regionCE p p' α R` is the twirl
over a Haar unitary on the sites of `R`, acting on the parallel register `PReg n q p p' × α`.

**Sectors.** Only the ordinary sectors `(p, 0)` and `(0, p')` are treated (hypothesis `p = 0 ∨ p' = 0`). The gluing
inequality of Schuster–Haferkamp–Huang (`RqcLean/Haar/Weingarten/Gluing.lean`) is about `U^{⊗k}` twirls. In the
sector `(0, p')` the twirl over `ū^{⊗p'}` equals the twirl over `u^{⊗p'}`, because `u ↦ ū` is a bijection of the
unitary group (`glueCopyRange_zero_left`, through `Rqc.groupTwirl_eq_of_range`). The mixed sectors `p, p' ≥ 1` are
not reachable this way (the mixed twirl is not a tensor product of ordinary twirls; see
`Notes/plans/WAVE3_AUDIT.md`, problem 1); they are reached through Eisert §5–6.

## Register bridge

For disjoint regions `A, B, C` of sites, the register with `r` copies and a spectator `T`
(`g : I ≃ (Fin r → Reg n q) × T`) is split into `Trip α β γ r × (rest)` with `α = ↥A → Fin q`, `β = ↥B → Fin q`,
`γ = ↥C → Fin q` (`glueSplitH`). A twirl `groupTwirl haar π` whose representation has the range
`{u^{⊗r} on R ⊗ 1_T}` (`GlueCopyRange g R π`) is the region twirl of `Rqc.Weingarten` along the corresponding
decomposition (`groupTwirl_eq_regionTwirl_of_copyRange`); the Haar measures on `U(↥(A ∪ B) → Fin q)` and on
`U(α × β)` are never transported, the two twirls are compared through their ranges.

## Main results

* `cpLe_glue_of_copyRange`, **`regionCE_glue_cpLe`**: for disjoint `A, B, C` and `2 r² ≤ q^{|B|}`, `r = p + p'`,
  `E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP exp (4 r² / q^{|B|}) · E_{A ∪ B ∪ C}` (the twirl on `A ∪ B` is applied first);
* `haarCE_eq_regionCE_univ`: the global twirl is the region twirl of all sites;
* **`Drel_haarCE_le_sum_blocks`** (Lemma 4.4, additive): on `n = L^D` sites cut along the snake into
  `m = n / ℓ` tiles (`1 ≤ ℓ`, `2ℓ ≤ n`), with blocks `i < m − 1` of two consecutive tiles, and `2 r² ≤ q^ℓ`:
  `D(ρ‖E ρ) ≤ Σ_{i < m−1} D(ρ‖E_{block i} ρ) + (m − 1) · 4 r² / q^ℓ` for every `ρ ≻ 0` of trace one;
* `gluingError_le_midTmin`: with `ℓ = midEll` and `r ≤ k`, the additive error is at most `midTmin k θ / 16`;
  **`Drel_haarCE_le_sum_blocks_midEll`**: the combined statement with `ℓ = midEll L D q k θ`.

## Gluing order

`Rqc.cpLe_ofFn_prod_of_chain` needs `E_j ∘ G_{j+1} ≤_CP c G_j` (`G_{j+1}` applied first), and the SHH bound is
`twBC ∘ twAB` (`AB` applied first). The chain is therefore indexed from the END of the snake (audit problem 3):
`E_j` is the twirl on block `m − 2 − j` (`Fin.rev j`), `G_j` the twirl on the tiles `0, …, m − 1 − j`
(sites at positions `[0, tileStart (m − j))`), `G_{m−1} = id`. A step merges the tile `C = tile (i + 1)` into the
union `A ∪ B` of the tiles `0, …, i` through the block `B ∪ C` (`B = tile i`, `i = m − 2 − j`); the last step
(`i = 0`) is an equality.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Splitting the register by regions -/

section Split

/-- For disjoint regions `A, B`, a configuration of `A ∪ B` is a pair of configurations of `A` and of `B`. -/
def glueUnionEquiv (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    (↥(A ∪ B) → Fin q) ≃ (↥A → Fin q) × (↥B → Fin q) where
  toFun w := (fun i => w ⟨i.1, Finset.mem_union_left B i.2⟩, fun i => w ⟨i.1, Finset.mem_union_right A i.2⟩)
  invFun t := fun i => if h : i.1 ∈ A then t.1 ⟨i.1, h⟩ else t.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left h⟩
  left_inv w := by
    funext i
    by_cases h : i.1 ∈ A
    · simp [h]
    · simp [h]
  right_inv t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [i.2]
    · simp [Finset.disjoint_right.1 hAB i.2]

/-- For pairwise disjoint regions `A, B, C`, a configuration of the register is a configuration of `A`, of `B`, of
`C` and of the rest `(A ∪ B ∪ C)ᶜ`. -/
def glueSplitReg (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Reg n q ≃ ((↥A → Fin q) × (↥B → Fin q) × (↥C → Fin q)) × (↥(A ∪ B ∪ C)ᶜ → Fin q) where
  toFun x := ((restrictB A x, restrictB B x, restrictB C x), restrictB (A ∪ B ∪ C)ᶜ x)
  invFun t := fun s => if h₁ : s ∈ A then t.1.1 ⟨s, h₁⟩ else if h₂ : s ∈ B then t.1.2.1 ⟨s, h₂⟩ else
    if h₃ : s ∈ C then t.1.2.2 ⟨s, h₃⟩ else t.2 ⟨s, by simp [h₁, h₂, h₃]⟩
  left_inv x := by
    funext s
    by_cases h₁ : s ∈ A
    · simp [h₁, restrictB]
    · by_cases h₂ : s ∈ B
      · simp [h₁, h₂, restrictB]
      · by_cases h₃ : s ∈ C
        · simp [h₁, h₂, h₃, restrictB]
        · simp [h₁, h₂, h₃, restrictB]
  right_inv t := by
    obtain ⟨⟨a, b, c⟩, o⟩ := t
    refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
      (funext fun i => ?_)
    · simp [restrictB, i.2]
    · simp [restrictB, i.2, Finset.disjoint_right.1 hAB i.2]
    · simp [restrictB, i.2, Finset.disjoint_right.1 hAC i.2, Finset.disjoint_right.1 hBC i.2]
    · have hi := i.2
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
      simp [restrictB, hi.1.1, hi.1.2, hi.2]

/-- Agreeing off a region `R`, for `R`, `P`, `O` covering all sites with `R` disjoint from `P` and `O`. -/
theorem agreeOff_iff_of_cover {R P O : Finset (Fin n)} (hRP : Disjoint R P) (hRO : Disjoint R O)
    (hcov : ∀ s, s ∉ R → s ∈ P ∨ s ∈ O) {x y : Reg n q} :
    AgreeOff R x y ↔ restrictB P x = restrictB P y ∧ restrictB O x = restrictB O y := by
  constructor
  · intro h
    exact ⟨funext fun i => h i.1 (Finset.disjoint_right.1 hRP i.2),
      funext fun i => h i.1 (Finset.disjoint_right.1 hRO i.2)⟩
  · rintro ⟨hP, hO⟩ s hs
    rcases hcov s hs with h | h
    · exact congrFun hP ⟨s, h⟩
    · exact congrFun hO ⟨s, h⟩

theorem agreeOff_iff_compl {R : Finset (Fin n)} {x y : Reg n q} :
    AgreeOff R x y ↔ restrictB Rᶜ x = restrictB Rᶜ y := by
  constructor
  · intro h
    exact funext fun i => h i.1 (Finset.mem_compl.1 i.2)
  · intro h s hs
    exact congrFun h ⟨s, Finset.mem_compl.2 hs⟩

end Split

/-! ## Copies of the register and the region twirls of `Rqc.Weingarten` -/

section Copies

variable {r : ℕ} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- `r` copies of the register and a spectator `T`, split by the regions `A, B, C`: spectator `(rest)^r × T`, and the
three subsystems `Trip α β γ r` with `α = ↥A → Fin q`, `β = ↥B → Fin q`, `γ = ↥C → Fin q`. -/
def glueSplitH (g : I ≃ (Fin r → Reg n q) × T) (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    I ≃ ((Fin r → (↥(A ∪ B ∪ C)ᶜ → Fin q)) × T) × Rqc.Weingarten.Trip (↥A → Fin q) (↥B → Fin q) (↥C → Fin q) r where
  toFun X := ((fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m), (g X).2),
    (fun m => restrictB A ((g X).1 m), fun m => restrictB B ((g X).1 m), fun m => restrictB C ((g X).1 m)))
  invFun Y := g.symm (fun m => (glueSplitReg A B C hAB hAC hBC).symm ((Y.2.1 m, Y.2.2.1 m, Y.2.2.2 m), Y.1.1 m),
    Y.1.2)
  left_inv X := by
    show g.symm _ = X
    rw [Equiv.symm_apply_eq]
    refine Prod.ext (funext fun m => ?_) rfl
    exact (glueSplitReg A B C hAB hAC hBC).symm_apply_apply ((g X).1 m)
  right_inv Y := by
    obtain ⟨⟨o, t⟩, a, b, c⟩ := Y
    have key : ∀ m, glueSplitReg A B C hAB hAC hBC ((glueSplitReg A B C hAB hAC hBC).symm ((a m, b m, c m), o m)) =
        ((a m, b m, c m), o m) := fun m => Equiv.apply_symm_apply _ _
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext (Prod.ext (funext fun m => congrArg (fun z => z.2) (key m)) rfl)
      (Prod.ext (funext fun m => congrArg (fun z => z.1.1) (key m))
        (Prod.ext (funext fun m => congrArg (fun z => z.1.2.1) (key m))
          (funext fun m => congrArg (fun z => z.1.2.2) (key m))))

/-- `u^{⊗r} ⊗ 1_T` for a matrix `u` on the region `R`, in the copy decomposition `g`. -/
def glueCopyMat (g : I ≃ (Fin r → Reg n q) × T) (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    Matrix I I ℂ :=
  Matrix.of fun X Y => (∏ m, embedRegion R u ((g X).1 m) ((g Y).1 m)) * if (g X).2 = (g Y).2 then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype T] in
/-- The region matrix of `Rqc.Weingarten` along a decomposition `e` that reads the region `R` of each copy (through
`φ`) and keeps everything else is `glueCopyMat`. -/
theorem regionMat_reindex_eq_glueCopyMat (g : I ≃ (Fin r → Reg n q) × T) (R : Finset (Fin n)) {κ S : Type*}
    [Fintype κ] [DecidableEq κ] [DecidableEq S] (φ : (↥R → Fin q) ≃ κ) (e : I ≃ (Fin r → κ) × S)
    (he1 : ∀ X m, (e X).1 m = φ (restrictB R ((g X).1 m)))
    (he2 : ∀ X Y, (e X).2 = (e Y).2 ↔ (∀ m, AgreeOff R ((g X).1 m) ((g Y).1 m)) ∧ (g X).2 = (g Y).2)
    (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    Rqc.Weingarten.regionMat κ r e (Matrix.reindex φ φ u) = glueCopyMat g R u := by
  ext X Y
  simp only [Rqc.Weingarten.regionMat, glueCopyMat, embedRegion, Matrix.of_apply, Rqc.Weingarten.tpowι_apply, he1,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h2 : (e X).2 = (e Y).2
  · obtain ⟨hA, ht⟩ := (he2 X Y).1 h2
    simp [h2, hA, ht]
  · by_cases hA : ∀ m, AgreeOff R ((g X).1 m) ((g Y).1 m)
    · have ht : ¬ (g X).2 = (g Y).2 := fun ht => h2 ((he2 X Y).2 ⟨hA, ht⟩)
      simp [h2, hA, ht]
    · simp [h2, hA]

/-- The representation `π` of `U(↥R → Fin q)` has the range `{u^{⊗r} on R ⊗ 1_T}` of the copy decomposition `g`. -/
def GlueCopyRange (g : I ≃ (Fin r → Reg n q) × T) (R : Finset (Fin n))
    (π : UG (↥R → Fin q) →ₜ* unitaryGroup I ℂ) : Prop :=
  (∀ u : UG (↥R → Fin q), ∃ v : UG (↥R → Fin q),
      (π u : Matrix I I ℂ) = glueCopyMat g R (v : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)) ∧
    ∀ v : UG (↥R → Fin q), ∃ u : UG (↥R → Fin q),
      (π u : Matrix I I ℂ) = glueCopyMat g R (v : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)

omit [Fintype T] in
/-- **Register bridge.** A Haar twirl with the range of `glueCopyMat g R` is the region twirl of `Rqc.Weingarten`
along any decomposition `e` that reads the region `R` of each copy (through `φ`) and keeps everything else. -/
theorem groupTwirl_eq_regionTwirl_of_copyRange (g : I ≃ (Fin r → Reg n q) × T) (R : Finset (Fin n))
    (π : UG (↥R → Fin q) →ₜ* unitaryGroup I ℂ) (hπ : GlueCopyRange g R π) {κ S : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype S] [DecidableEq S] (φ : (↥R → Fin q) ≃ κ) (e : I ≃ (Fin r → κ) × S)
    (he1 : ∀ X m, (e X).1 m = φ (restrictB R ((g X).1 m)))
    (he2 : ∀ X Y, (e X).2 = (e Y).2 ↔ (∀ m, AgreeOff R ((g X).1 m) ((g Y).1 m)) ∧ (g X).2 = (g Y).2) :
    Rqc.groupTwirl (haar (↥R → Fin q)) π = Rqc.Weingarten.regionTwirl κ r e := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (↥R → Fin q)) (Rqc.haarι κ) ?_ ?_ X
  · intro u
    obtain ⟨v, hv⟩ := hπ.1 u
    refine ⟨⟨Matrix.reindex φ φ (v : Matrix (↥R → Fin q) (↥R → Fin q) ℂ), Rqc.reindex_mem_unitary φ v.2⟩, ?_⟩
    rw [hv, Rqc.Weingarten.coe_regionRep]
    exact (regionMat_reindex_eq_glueCopyMat g R φ e he1 he2 _).symm
  · intro U
    obtain ⟨u, hu⟩ := hπ.2 ⟨Matrix.reindex φ.symm φ.symm (U : Matrix κ κ ℂ), Rqc.reindex_mem_unitary φ.symm U.2⟩
    refine ⟨u, ?_⟩
    rw [hu, Rqc.Weingarten.coe_regionRep, ← regionMat_reindex_eq_glueCopyMat g R φ e he1 he2]
    congr 1
    ext a b
    simp

/-- **Gluing with spectator, register form.** For pairwise disjoint regions `A, B, C`, representations with the copy
ranges of `A ∪ B`, `B ∪ C`, `A ∪ B ∪ C`, and `2 r² ≤ q^{|B|}`:
`E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP exp (4 r² / q^{|B|}) · E_{A ∪ B ∪ C}`. -/
theorem cpLe_glue_of_copyRange (hq : 1 ≤ q) (g : I ≃ (Fin r → Reg n q) × T) (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (πAB : UG (↥(A ∪ B) → Fin q) →ₜ* unitaryGroup I ℂ) (πBC : UG (↥(B ∪ C) → Fin q) →ₜ* unitaryGroup I ℂ)
    (πABC : UG (↥(A ∪ B ∪ C) → Fin q) →ₜ* unitaryGroup I ℂ) (h1 : GlueCopyRange g (A ∪ B) πAB)
    (h2 : GlueCopyRange g (B ∪ C) πBC) (h3 : GlueCopyRange g (A ∪ B ∪ C) πABC) (h2r : 2 * r ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (Rqc.groupTwirl (haar _) πBC ∘ₗ Rqc.groupTwirl (haar _) πAB)
      (((Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ B.card) : ℝ) : ℂ) • Rqc.groupTwirl (haar _) πABC) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (↥B → Fin q) = q ^ B.card := by simp
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have hBCA : Disjoint (B ∪ C) A := Finset.disjoint_union_left.2 ⟨hAB.symm, hAC.symm⟩
  set h := glueSplitH g A B C hAB hAC hBC with hh
  have cov : ∀ R P : Finset (Fin n), (∀ s, s ∈ A ∨ s ∈ B ∨ s ∈ C → s ∈ R ∨ s ∈ P) →
      ∀ s, s ∉ R → s ∈ P ∨ s ∈ (A ∪ B ∪ C)ᶜ := by
    intro R P hRP s hs
    by_cases hs' : s ∈ A ∪ B ∪ C
    · simp only [Finset.mem_union] at hs'
      rcases hRP s (by tauto) with h' | h'
      · exact absurd h' hs
      · exact Or.inl h'
    · exact Or.inr (Finset.mem_compl.2 hs')
  have eAB := groupTwirl_eq_regionTwirl_of_copyRange g (A ∪ B) πAB h1 (glueUnionEquiv A B hAB)
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eAB _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      have key := fun x y : Reg n q => agreeOff_iff_of_cover (q := q) (x := x) (y := y) hABC
        (Finset.disjoint_left.2 fun s hs hs' => (Finset.mem_compl.1 hs') (Finset.mem_union_left C hs))
        (cov (A ∪ B) C (fun s hs => by simp only [Finset.mem_union]; tauto))
      show ((fun m => restrictB C ((g X).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((fun m => restrictB C ((g Y).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2) ↔ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hC, hO, ht⟩
        exact ⟨fun m => (key _ _).2 ⟨congrFun hC m, congrFun hO m⟩, ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => ((key _ _).1 (hA m)).1, funext fun m => ((key _ _).1 (hA m)).2, ht⟩)
  have eBC := groupTwirl_eq_regionTwirl_of_copyRange g (B ∪ C) πBC h2 (glueUnionEquiv B C hBC)
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eBC _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      have key := fun x y : Reg n q => agreeOff_iff_of_cover (q := q) (x := x) (y := y) hBCA
        (Finset.disjoint_left.2 fun s hs hs' => (Finset.mem_compl.1 hs')
          (by simp only [Finset.mem_union] at hs ⊢; tauto))
        (cov (B ∪ C) A (fun s hs => by simp only [Finset.mem_union]; tauto))
      show ((fun m => restrictB A ((g X).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((fun m => restrictB A ((g Y).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2) ↔ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hC, hO, ht⟩
        exact ⟨fun m => (key _ _).2 ⟨congrFun hC m, congrFun hO m⟩, ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => ((key _ _).1 (hA m)).1, funext fun m => ((key _ _).1 (hA m)).2, ht⟩)
  have eABC := groupTwirl_eq_regionTwirl_of_copyRange g (A ∪ B ∪ C) πABC h3
    ((glueUnionEquiv (A ∪ B) C hABC).trans (((glueUnionEquiv A B hAB).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)))
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eABC _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      show (((), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2)) ↔ _
      simp only [Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨hO, ht⟩
        exact ⟨fun m => agreeOff_iff_compl.2 (congrFun hO m), ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => agreeOff_iff_compl.1 (hA m), ht⟩)
  rw [eAB, eBC, eABC]
  have key := Rqc.Weingarten.twBC_comp_twAB_cpLe_exp_spec h (by rw [hcard]; exact h2r)
  rwa [hcard, Nat.cast_pow] at key

end Copies

/-! ## The ordinary sectors `(p, 0)` and `(0, p')` -/

section Sectors

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The sector `(p, 0)`: the copies are the `U`-copies. -/
def glueGP (p : ℕ) : PReg n q p 0 × α ≃ (Fin p → Reg n q) × ((Fin 0 → Reg n q) × α) := Equiv.prodAssoc _ _ _

/-- The sector `(0, p')`: the copies are the `Ū`-copies. -/
def glueGP' (p' : ℕ) : PReg n q 0 p' × α ≃ (Fin p' → Reg n q) × ((Fin 0 → Reg n q) × α) :=
  ((Equiv.prodComm _ _).prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)

variable {α}

omit [Fintype α] in
theorem parRep_kron_eq_glueCopyMat (p : ℕ) (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    parRep p 0 (embedRegion R u) ⊗ₖ (1 : Matrix α α ℂ) = glueCopyMat (glueGP α p) R u := by
  ext X Y
  have h0 : X.1.2 = Y.1.2 := Subsingleton.elim _ _
  simp [parRep, glueCopyMat, glueGP, Matrix.kroneckerMap_apply, Matrix.one_apply, h0]

theorem embedRegion_map_star (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) (x y : Reg n q) :
    embedRegion R (u.map star) x y = star (embedRegion R u x y) := by
  simp only [embedRegion, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem embedRegion_map_starRingEnd (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)
    (x y : Reg n q) : embedRegion R (u.map (starRingEnd ℂ)) x y = starRingEnd ℂ (embedRegion R u x y) :=
  embedRegion_map_star R u x y

omit [Fintype α] in
theorem parRep_kron_eq_glueCopyMat' (p' : ℕ) (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    parRep 0 p' (embedRegion R u) ⊗ₖ (1 : Matrix α α ℂ) = glueCopyMat (glueGP' α p') R (u.map star) := by
  ext X Y
  have h0 : X.1.1 = Y.1.1 := Subsingleton.elim _ _
  simp [parRep, glueCopyMat, glueGP', Matrix.kroneckerMap_apply, Matrix.one_apply, h0, embedRegion_map_starRingEnd]

theorem glueCopyRange_zero_right (p : ℕ) (R : Finset (Fin n)) :
    GlueCopyRange (glueGP (n := n) (q := q) α p) R ((parRepA p 0 α).comp (regionRep R)) :=
  ⟨fun u => ⟨u, parRep_kron_eq_glueCopyMat p R _⟩, fun v => ⟨v, parRep_kron_eq_glueCopyMat p R _⟩⟩

/-- In the sector `(0, p')` the range is the same, because `u ↦ ū` is a bijection of the unitary group. -/
theorem glueCopyRange_zero_left (p' : ℕ) (R : Finset (Fin n)) :
    GlueCopyRange (glueGP' (n := n) (q := q) α p') R ((parRepA 0 p' α).comp (regionRep R)) := by
  refine ⟨fun u => ⟨⟨(u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ).map star,
    Matrix.map_star_mem_unitaryGroup_iff.mpr u.2⟩, parRep_kron_eq_glueCopyMat' p' R _⟩, fun v => ?_⟩
  refine ⟨⟨(v : Matrix (↥R → Fin q) (↥R → Fin q) ℂ).map star, Matrix.map_star_mem_unitaryGroup_iff.mpr v.2⟩, ?_⟩
  show parRep 0 p' (embedRegion R _) ⊗ₖ (1 : Matrix α α ℂ) = _
  rw [parRep_kron_eq_glueCopyMat']
  congr 1
  ext a b
  simp

end Sectors

/-- **Gluing two region twirls, ordinary sectors.** For pairwise disjoint regions `A, B, C`, `p = 0 ∨ p' = 0` and
`2 (p + p')² ≤ q^{|B|}`: `E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP exp (4 (p + p')² / q^{|B|}) · E_{A ∪ B ∪ C}`. -/
theorem regionCE_glue_cpLe (hq : 1 ≤ q) (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (α : Type*) [Fintype α] [DecidableEq α]
    (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (regionCE (q := q) p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B))
      (((Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) : ℝ) : ℂ) • regionCE p p' α (A ∪ B ∪ C)) := by
  rcases hs with rfl | rfl
  · simp only [zero_add] at h2r ⊢
    exact cpLe_glue_of_copyRange hq (glueGP' α p') A B C hAB hAC hBC _ _ _ (glueCopyRange_zero_left p' _)
      (glueCopyRange_zero_left p' _) (glueCopyRange_zero_left p' _) h2r
  · simp only [add_zero] at h2r ⊢
    exact cpLe_glue_of_copyRange hq (glueGP α p) A B C hAB hAC hBC _ _ _ (glueCopyRange_zero_right p _)
      (glueCopyRange_zero_right p _) (glueCopyRange_zero_right p _) h2r

/-! ## The global twirl as a region twirl -/

/-- The global twirl is the region twirl over all sites. -/
theorem haarCE_eq_regionCE_univ (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    haarCE (n := n) (q := q) p p' α = regionCE p p' α Finset.univ := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (Reg n q)) (haar (↥(Finset.univ : Finset (Fin n)) →
    Fin q)) ?_ ?_ X
  · intro U
    let ψ : Reg n q ≃ (↥(Finset.univ : Finset (Fin n)) → Fin q) :=
      Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (Equiv.refl _)
    refine ⟨⟨Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ), Rqc.reindex_mem_unitary ψ U.2⟩, ?_⟩
    have hU : embedRegion Finset.univ (Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) =
        (U : Matrix (Reg n q) (Reg n q) ℂ) := by
      ext x y
      have hxy : AgreeOff (Finset.univ : Finset (Fin n)) x y := fun k hk => absurd (Finset.mem_univ k) hk
      simp only [embedRegion, Matrix.of_apply, hxy, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply]
      rfl
    show parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) =
      parRep p p' (embedRegion Finset.univ (Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))) ⊗ₖ
        (1 : Matrix α α ℂ)
    rw [hU]
  · intro u
    exact ⟨regionRep Finset.univ u, rfl⟩

/-! ## Path sites along the snake -/

section PathSites

variable {L D : ℕ}

theorem mem_pathSites_iff_symm {a b : ℕ} (s : Fin (L ^ D)) :
    s ∈ pathSites L D a b ↔ a ≤ ((snake L D).symm s).1 ∧ ((snake L D).symm s).1 < b := by
  have h := snake_mem_pathSites (L := L) (D := D) (a := a) (b := b) ((snake L D).symm s)
  rwa [Equiv.apply_symm_apply] at h

theorem pathSites_union_pathSites {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathSites L D a b ∪ pathSites L D b c = pathSites L D a c := by
  ext s
  simp only [Finset.mem_union, mem_pathSites_iff_symm]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem disjoint_pathSites_pathSites {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (pathSites L D a b) (pathSites L D c d) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  rw [mem_pathSites_iff_symm] at h1 h2
  omega

theorem pathSites_zero_full : pathSites L D 0 (L ^ D) = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true, mem_pathSites_iff_symm]
  exact ⟨Nat.zero_le _, ((snake L D).symm s).2⟩

end PathSites

/-! ## Additive gluing along the snake (Eisert Lemma 4.4) -/

section Snake

variable {L D : ℕ}

/-- One gluing step along the snake: the union of the tiles `0, …, i` and the block `i` (tiles `i, i + 1`) glue to
the union of the tiles `0, …, i + 1`, with the error `exp (4 (p + p')² / q^ℓ)`. -/
theorem regionCE_block_glue_cpLe (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α] {i : ℕ} (hi : i + 1 < L ^ D / ℓ) :
    Rqc.CPLe (regionCE (q := q) p p' α (blockSites L D ℓ i) ∘ₗ
        regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (i + 1))))
      (((Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (i + 2)))) := by
  have m1 : tileStart (L ^ D) ℓ i ≤ tileStart (L ^ D) ℓ (i + 1) := tileStart_mono (by omega)
  have m2 : tileStart (L ^ D) ℓ (i + 1) ≤ tileStart (L ^ D) ℓ (i + 2) := tileStart_mono (by omega)
  have hB : ℓ ≤ (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1))).card := by
    rw [card_pathSites (tileStart_le _)]
    have := (tile_size (n := L ^ D) hℓ (show i < L ^ D / ℓ by omega)).1
    omega
  have hqB : q ^ ℓ ≤ q ^ (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1))).card :=
    Nat.pow_le_pow_right hq hB
  have hglue := regionCE_glue_cpLe hq p p' hs α (pathSites L D 0 (tileStart (L ^ D) ℓ i))
    (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1)))
    (pathSites L D (tileStart (L ^ D) ℓ (i + 1)) (tileStart (L ^ D) ℓ (i + 2)))
    (disjoint_pathSites_pathSites le_rfl) (disjoint_pathSites_pathSites m1) (disjoint_pathSites_pathSites le_rfl)
    (h2r.trans hqB)
  rw [pathSites_union_pathSites (Nat.zero_le _) m1, pathSites_union_pathSites m1 m2,
    pathSites_union_pathSites (Nat.zero_le _) m2] at hglue
  refine hglue.trans (Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) ?_)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
  have hqB' : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (pathSites L D (tileStart (L ^ D) ℓ i)
      (tileStart (L ^ D) ℓ (i + 1))).card := by exact_mod_cast hqB
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) hq0 hqB')

/-- **Additive gluing along the snake (Eisert Lemma 4.4, additive form), ordinary sectors.** On `n = L^D` sites cut
along the snake into `m = n / ℓ` tiles (`1 ≤ ℓ`, `2ℓ ≤ n`), with the blocks `i < m − 1` of two consecutive tiles
(`blockSites`), in a sector `(p, 0)` or `(0, p')` with `2 (p + p')² ≤ q^ℓ`, every `ρ ≻ 0` of trace one satisfies
`D(ρ‖E ρ) ≤ Σ_{i < m − 1} D(ρ‖E_{block i} ρ) + (m − 1) · 4 (p + p')² / q^ℓ`. -/
theorem Drel_haarCE_le_sum_blocks (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ L ^ D) (p p' : ℕ)
    (hs : p = 0 ∨ p' = 0) (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) +
        ((L ^ D / ℓ - 1 : ℕ) : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
  have hm2 : 2 ≤ L ^ D / ℓ := two_le_numTiles hℓ hn
  set M := L ^ D / ℓ - 1 with hM
  have hMm : L ^ D / ℓ = M + 1 := by omega
  set c : ℝ := Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) with hc
  let E : Fin M → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ :=
    fun j => regionCE p p' α (blockSites L D ℓ (Fin.rev j))
  let G : Fin (M + 1) → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ :=
    fun j => if j = Fin.last M then LinearMap.id
      else regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (M + 1 - j)))
  have hstep : ∀ j : Fin M, Rqc.CPLe (E j ∘ₗ G j.succ) (((c : ℝ) : ℂ) • G j.castSucc) := by
    intro j
    have hj := j.2
    have hrev : (Fin.rev j : ℕ) = M - (j + 1) := Fin.val_rev j
    have hGc : G j.castSucc = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2))) := by
      simp only [G, (Fin.castSucc_lt_last j).ne, ↓reduceIte, Fin.val_castSucc]
      congr 3
      omega
    rw [hGc]
    by_cases hjM : (j : ℕ) + 1 = M
    · have hsucc : j.succ = Fin.last M := Fin.ext (by simp [hjM])
      have hr0 : (Fin.rev j : ℕ) = 0 := by omega
      have hE : E j = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2))) := by
        simp only [E, blockSites, hr0, zero_add, tileStart_zero hℓ hn]
      simp only [G, hsucc, ↓reduceIte, LinearMap.comp_id, hE]
      have h1 : (1 : ℝ) ≤ c := Real.one_le_exp (by positivity)
      have := Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl (haar _)
        ((parRepA p p' α).comp (regionRep (q := q) (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2)))))) h1
      rwa [Complex.ofReal_one, one_smul] at this
    · have hsucc : j.succ ≠ Fin.last M := fun h => hjM (by simpa [Fin.ext_iff] using h)
      have hGs : G j.succ = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 1))) := by
        simp only [G, hsucc, ↓reduceIte, Fin.val_succ]
        congr 3
        omega
      rw [hGs]
      exact regionCE_block_glue_cpLe hq hℓ p p' hs h2r α (i := (Fin.rev j : ℕ)) (by omega)
  have hlast : G (Fin.last M) = LinearMap.id := by simp [G]
  have key := Rqc.Drel_le_sum_add_sum_log_of_chain E (fun j => isCondExp_regionCE _ _ _ _)
    (fun j => Rqc.isCP_groupTwirl _ _) G (fun _ => c) (fun _ => Real.exp_pos _) hlast hstep hρ hρtr
  have hG0 : G 0 = haarCE p p' α := by
    have h0 : (0 : Fin (M + 1)) ≠ Fin.last M := by
      rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    simp only [G, h0, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
    rw [← hMm, tileStart_of_ge le_rfl, pathSites_zero_full, haarCE_eq_regionCE_univ]
  have hsum : ∑ j : Fin M, Rqc.Drel ρ (E j ρ) = ∑ i : Fin M, Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)
  have hlog : ∑ _j : Fin M, Real.log c = (M : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
    rw [hc, Real.log_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hG0, hsum, hlog] at key
  exact key

end Snake

/-! ## The gluing error with the tile length `midEll` -/

section MidEll

variable {L D q k : ℕ} {θ : ℝ}

/-- With the tile length `ℓ = midEll L D q k θ` and `r ≤ k`, the additive gluing error
`(n/ℓ − 1) · 4 r² / q^ℓ` is at most `midTmin k θ / 16` (`n = L^D`). -/
theorem gluingError_le_midTmin (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) {r : ℕ} (hr : r ≤ k) :
    ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ midEll L D q k θ) ≤
      midTmin k θ / 16 := by
  have key := mul_le_midTmin_mul_pow_midEll (D := D) hq hk hL hθ
  have hQ : (0 : ℝ) < (q : ℝ) ^ midEll L D q k θ := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hM : ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ D := by
    have : L ^ D / midEll L D q k θ - 1 ≤ L ^ D := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    exact_mod_cast this
  have hr2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : (r : ℝ) ≤ k := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hprod : ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (4 * (r : ℝ) ^ 2) ≤ (L : ℝ) ^ D * (4 * (k : ℝ) ^ 2) :=
    mul_le_mul hM (by linarith) (by positivity) (by positivity)
  calc ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ midEll L D q k θ)
      = ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (4 * (r : ℝ) ^ 2) / (q : ℝ) ^ midEll L D q k θ := by ring
    _ ≤ (L : ℝ) ^ D * (4 * (k : ℝ) ^ 2) / (q : ℝ) ^ midEll L D q k θ := div_le_div_of_nonneg_right hprod hQ.le
    _ ≤ midTmin k θ / 16 := by
      rw [div_le_div_iff₀ hQ (by norm_num)]
      have e : (L : ℝ) ^ D * (4 * (k : ℝ) ^ 2) * 16 = 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D := by ring
      rw [e]
      exact key

/-- **Additive gluing with the explicit tile length `ℓ = midEll L D q k θ`**, ordinary sectors `(p, 0)`, `(0, p')`
with `p + p' ≤ k`, on a large system (`2ℓ ≤ n = L^D`): for every `ρ ≻ 0` of trace one,
`D(ρ‖E ρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖E_{block i} ρ) + midTmin k θ / 16`. The error term is the `β` of `midCor45_large`
(which needs `β ≤ midTmin / 2`). -/
theorem Drel_haarCE_le_sum_blocks_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (regionCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) + midTmin k θ / 16 := by
  have h2 := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hpk' : ((p + p' : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
    nlinarith [(Nat.cast_nonneg (p + p') : (0 : ℝ) ≤ ((p + p' : ℕ) : ℝ))]
  have h2r : 2 * (p + p') ^ 2 ≤ q ^ midEll L D q k θ := by
    have : (2 * ((p + p' : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ midEll L D q k θ := by linarith
    exact_mod_cast this
  have hmain := Drel_haarCE_le_sum_blocks (by omega) (one_le_midEll hq hk hL hD hθ hθ2) hn p p' hs h2r α hρ hρtr
  have herr := gluingError_le_midTmin (D := D) hq hk hL hθ hpk
  linarith

end MidEll

end StrongKDesign
