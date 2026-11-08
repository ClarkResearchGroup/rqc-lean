import BrauerLevels.Levels.Statement

/-!
# Brauer levels: basic properties, Lemma 1.4 and Theorem 1.5(a)

Proofs for `BrauerLevels/Levels/Statement.lean`, note §1 (L53–100).

## Main results

* `Tower.J_add`: `J^{(j+k)}_{s+k} = span {L g R h ι^{(k)} w : w ∈ J^{(j)}_s}`; with `j = 0` this is the
  note's definition of the levels (`jEqSpan`), with `j = 1` it is the first bullet of the proof of (b)
  (note L105).
* `jAntitone`, `jBot`, `levelPartTop`: the filtration of note L69.
* `levelPartsOrthDecomp`: `H_n` is the orthogonal direct sum of the level parts (note L70).
* `topLevelChar`: Lemma 1.4.
* `admissibleAdd`, `admissibleComp`, `admissibleSmul`, `admissibleAdjoint`: note L60.
* `levelsInvariant`, `levelPartsInvariant`, `topInvariant`, `quotientTop`: Theorem 1.5(a).
-/

open Equiv

noncomputable section

namespace BrauerLevels

/-- If `f` maps the generators of a span into `p`, it maps the span into `p`. -/
theorem span_mapsTo {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (f : M →ₗ[R] N) {S : Set M} {p : Submodule R N} (h : ∀ v ∈ S, f v ∈ p) :
    ∀ v ∈ Submodule.span R S, f v ∈ p :=
  fun _ hv => (Submodule.span_le (p := p.comap f)).mpr h hv

namespace Tower

variable (X : Tower)

/-! ### Pointwise forms of the axioms -/

theorem L_mul (t : ℕ) (g g' : Perm (Fin t)) (v : X.H t) :
    X.L t g (X.L t g' v) = X.L t (g * g') v := by
  rw [map_mul, Module.End.mul_apply]

theorem R_mul (t : ℕ) (g g' : Perm (Fin t)) (v : X.H t) :
    X.R t g (X.R t g' v) = X.R t (g * g') v := by
  rw [map_mul, Module.End.mul_apply]

theorem L_R (t : ℕ) (g h : Perm (Fin t)) (v : X.H t) :
    X.L t g (X.R t h v) = X.R t h (X.L t g v) :=
  congrArg (· v) (X.L_comm_R t g h)

theorem ι_L (t : ℕ) (g : Perm (Fin t)) (v : X.H t) :
    X.ι t (X.L t g v) = X.L (t + 1) (incl g) (X.ι t v) :=
  congrArg (· v) (X.A1_L t g)

theorem ι_R (t : ℕ) (g : Perm (Fin t)) (v : X.H t) :
    X.ι t (X.R t g v) = X.R (t + 1) (incl g) (X.ι t v) :=
  congrArg (· v) (X.A1_R t g)

theorem inner_L (t : ℕ) (g : Perm (Fin t)) (x y : X.H t) :
    inner ℂ (X.L t g x) y = inner ℂ x (X.L t g⁻¹ y) := by
  rw [← X.L_unitary, LinearMap.adjoint_inner_right]

theorem inner_R (t : ℕ) (g : Perm (Fin t)) (x y : X.H t) :
    inner ℂ (X.R t g x) y = inner ℂ x (X.R t g⁻¹ y) := by
  rw [← X.R_unitary, LinearMap.adjoint_inner_right]

theorem inner_ι (t : ℕ) (x : X.H t) (y : X.H (t + 1)) :
    inner ℂ (X.ι t x) y = inner ℂ x (X.Tr t y) := by
  rw [Tr, LinearMap.adjoint_inner_right]

/-! ### Iterated embedding -/

/-- Iterated inclusion `S_s ⊂ S_{s+k}` (fixing the last `k` points). -/
def inclPow {s : ℕ} : (k : ℕ) → Perm (Fin s) → Perm (Fin (s + k))
  | 0, g => g
  | k + 1, g => incl (inclPow k g)

theorem iotaPow_zero (s : ℕ) (v : X.H s) : X.iotaPow s 0 v = v := rfl

theorem iotaPow_succ (s k : ℕ) (v : X.H s) :
    X.iotaPow s (k + 1) v = X.ι (s + k) (X.iotaPow s k v) := rfl

theorem iotaPow_L (s : ℕ) (g : Perm (Fin s)) :
    ∀ (k : ℕ) (v : X.H s), X.iotaPow s k (X.L s g v) = X.L (s + k) (inclPow k g) (X.iotaPow s k v)
  | 0, _ => rfl
  | k + 1, v => by
    rw [iotaPow_succ, iotaPow_L s g k v, ι_L]
    rfl

theorem iotaPow_R (s : ℕ) (g : Perm (Fin s)) :
    ∀ (k : ℕ) (v : X.H s), X.iotaPow s k (X.R s g v) = X.R (s + k) (inclPow k g) (X.iotaPow s k v)
  | 0, _ => rfl
  | k + 1, v => by
    rw [iotaPow_succ, iotaPow_R s g k v, ι_R]
    rfl

/-! ### The levels -/

theorem J_zero (n : ℕ) : X.J n 0 = ⊤ := by cases n <;> rfl

theorem J_zero_succ (k : ℕ) : X.J 0 (k + 1) = ⊥ := rfl

theorem J_succ_succ (n k : ℕ) : X.J (n + 1) (k + 1) = Submodule.span ℂ
    {v | ∃ (g h : Perm (Fin (n + 1))), ∃ w ∈ X.J n k,
      v = X.L (n + 1) g (X.R (n + 1) h (X.ι n w))} := rfl

theorem J_L (n k : ℕ) (g : Perm (Fin n)) : ∀ v ∈ X.J n k, X.L n g v ∈ X.J n k := by
  cases k with
  | zero => intro v _; rw [J_zero]; trivial
  | succ k =>
    cases n with
    | zero => intro v hv; rw [J_zero_succ, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
    | succ n =>
      rw [J_succ_succ]
      refine span_mapsTo _ ?_
      rintro _ ⟨g', h', w, hw, rfl⟩
      exact Submodule.subset_span ⟨g * g', h', w, hw, by rw [L_mul]⟩

theorem J_R (n k : ℕ) (h : Perm (Fin n)) : ∀ v ∈ X.J n k, X.R n h v ∈ X.J n k := by
  cases k with
  | zero => intro v _; rw [J_zero]; trivial
  | succ k =>
    cases n with
    | zero => intro v hv; rw [J_zero_succ, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
    | succ n =>
      rw [J_succ_succ]
      refine span_mapsTo _ ?_
      rintro _ ⟨g', h', w, hw, rfl⟩
      exact Submodule.subset_span ⟨g', h * h', w, hw, by rw [L_R, R_mul, L_R]⟩

/-- `J^{(j+k)}_{s+k} = span {L g R h ι^{(k)} w : w ∈ J^{(j)}_s}`. -/
theorem J_add (s j : ℕ) : ∀ k : ℕ, X.J (s + k) (j + k) = Submodule.span ℂ
    {v | ∃ (g h : Perm (Fin (s + k))), ∃ w ∈ X.J s j,
      v = X.L (s + k) g (X.R (s + k) h (X.iotaPow s k w))}
  | 0 => by
    apply le_antisymm
    · intro v hv
      exact Submodule.subset_span ⟨1, 1, v, hv, by simp [iotaPow_zero]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨g, h, w, hw, rfl⟩
      exact X.J_L _ _ g _ (X.J_R _ _ h _ hw)
  | k + 1 => by
    show X.J (s + k + 1) (j + k + 1) = _
    rw [J_succ_succ, J_add s j k]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨g, h, w, hw, rfl⟩
      let f : X.H (s + k) →ₗ[ℂ] X.H (s + k + 1) :=
        X.L (s + k + 1) g ∘ₗ X.R (s + k + 1) h ∘ₗ X.ι (s + k)
      refine span_mapsTo f ?_ w hw
      rintro _ ⟨g', h', w', hw', rfl⟩
      refine Submodule.subset_span ⟨g * incl g', h * incl h', w', hw', ?_⟩
      simp only [f, LinearMap.coe_comp, Function.comp_apply, ι_L, ι_R, iotaPow_succ]
      rw [X.L_R (s + k + 1) (incl g'), R_mul, L_R, L_mul, ← X.L_R]
      rfl
    · rw [Submodule.span_le]
      rintro _ ⟨g, h, w, hw, rfl⟩
      refine Submodule.subset_span ⟨g, h, X.iotaPow s k w,
        Submodule.subset_span ⟨1, 1, w, hw, by simp⟩, rfl⟩

theorem J_antitone : ∀ (n k : ℕ), X.J n (k + 1) ≤ X.J n k
  | 0, k => by rw [J_zero_succ]; exact bot_le
  | n + 1, 0 => by rw [J_zero]; exact le_top
  | n + 1, k + 1 => by
    rw [J_succ_succ, J_succ_succ]
    apply Submodule.span_mono
    rintro _ ⟨g, h, w, hw, rfl⟩
    exact ⟨g, h, w, J_antitone n k hw, rfl⟩

theorem J_antitone' (n : ℕ) {k k' : ℕ} (hk : k ≤ k') : X.J n k' ≤ X.J n k := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (X.J_antitone n _).trans ih

theorem J_bot : ∀ n : ℕ, X.J n (n + 1) = ⊥
  | 0 => rfl
  | n + 1 => by
    rw [J_succ_succ, Submodule.span_eq_bot]
    rintro _ ⟨g, h, w, hw, rfl⟩
    rw [J_bot n, Submodule.mem_bot] at hw
    simp [hw]

/-- The generators `L g R h ι^{(k)} w` (`w ∈ J^{(j)}_s`) lie in `J^{(j+k)}_{s+k}`. -/
theorem gen_mem_J {s j k : ℕ} (g h : Perm (Fin (s + k))) {w : X.H s} (hw : w ∈ X.J s j) :
    X.L (s + k) g (X.R (s + k) h (X.iotaPow s k w)) ∈ X.J (s + k) (j + k) := by
  rw [J_add]
  exact Submodule.subset_span ⟨g, h, w, hw, rfl⟩

end Tower

open Tower

theorem jEqSpan : JEqSpan := by
  intro X s k
  have := X.J_add s 0 k
  rw [Nat.zero_add] at this
  rw [this, J_zero]
  congr 1
  ext v
  simp

theorem jAntitone : JAntitone := fun X => X.J_antitone

theorem jBot : JBot := fun X => X.J_bot

theorem levelPartTop : LevelPartTop := by
  intro X n
  refine ⟨?_, ?_⟩
  · rw [levelPart, Nat.sub_self, J_zero, top_inf_eq]
    rfl
  · rw [top, J_zero_succ, Submodule.bot_orthogonal_eq_top]

theorem levelPartsOrthDecomp : LevelPartsOrthDecomp := by
  intro X n
  -- For `l < l'`: `𝓛^n_l ≤ J^{(n-l)}_n ≤ J^{(n-l'+1)}_n ⟂ 𝓛^n_{l'}`.
  have hlt : ∀ l l' : Fin (n + 1), l < l' → X.levelPart n l ⟂ X.levelPart n l' := by
    intro l l' h
    have h1 : X.levelPart n l ≤ X.J n (n - l' + 1) :=
      inf_le_left.trans (X.J_antitone' n (by omega))
    exact ((X.J n (n - l' + 1)).isOrtho_orthogonal_right).mono h1 inf_le_right
  refine ⟨fun l l' hne => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact hlt l l' h
    · exact (hlt l' l h).symm
  · set S := ⨆ l : Fin (n + 1), X.levelPart n l
    -- `J^{(n+1-m)}_n ≤ S` for `m ≤ n+1`, by induction on `m`.
    have key : ∀ m, m ≤ n + 1 → X.J n (n + 1 - m) ≤ S := by
      intro m
      induction m with
      | zero => intro _; rw [Nat.sub_zero, X.J_bot n]; exact bot_le
      | succ m ih =>
        intro hm
        have hk : n + 1 - (m + 1) + 1 = n + 1 - m := by omega
        rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
          (X.J_antitone n (n + 1 - (m + 1))), hk]
        refine sup_le (ih (by omega)) ?_
        have hl : X.levelPart n m = X.J n (n + 1 - (m + 1)) ⊓ (X.J n (n + 1 - m))ᗮ := by
          have e1 : n - m = n + 1 - (m + 1) := by omega
          rw [levelPart, e1, ← hk]
        rw [inf_comm, ← hl]
        exact le_iSup (fun l : Fin (n + 1) => X.levelPart n l) ⟨m, by omega⟩
    have := key (n + 1) le_rfl
    rw [Nat.sub_self, X.J_zero] at this
    exact top_le_iff.mp this

/-! ### Lemma 1.4 -/

theorem topLevelChar : TopLevelChar := by
  intro X n
  ext v
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, top, J_succ_succ, J_zero]
  have key : ∀ (g h : Perm (Fin (n + 1))) (w : X.H n),
      inner ℂ (X.L (n + 1) g (X.R (n + 1) h (X.ι n w))) v =
        inner ℂ w (X.Tr n (X.L (n + 1) g⁻¹ (X.R (n + 1) h⁻¹ v))) := by
    intro g h w
    rw [X.inner_L, X.inner_R, X.inner_ι, X.L_R]
  constructor
  · intro hv g h
    apply ext_inner_left ℂ
    intro w
    rw [inner_zero_right, ← inv_inv g, ← inv_inv h, ← key]
    exact (Submodule.mem_orthogonal _ v).1 hv _
      (Submodule.subset_span ⟨g⁻¹, h⁻¹, w, trivial, rfl⟩)
  · intro hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, h, w, -, rfl⟩ := hx
      rw [key, hv, inner_zero_right]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-! ### Closure of admissible families -/

theorem admissibleAdd : AdmissibleAdd := by
  intro X Φ Ψ hΦ hΨ
  refine ⟨fun t g => ?_, fun t g => ?_, fun t => ?_, fun t => ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, hΦ.comm_L, hΨ.comm_L]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hΦ.comm_R, hΨ.comm_R]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hΦ.comm_ι, hΨ.comm_ι]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hΦ.comm_Tr, hΨ.comm_Tr]

theorem admissibleComp : AdmissibleComp := by
  intro X Φ Ψ hΦ hΨ
  refine ⟨fun t g => ?_, fun t g => ?_, fun t => ?_, fun t => ?_⟩
  · rw [LinearMap.comp_assoc, hΨ.comm_L, ← LinearMap.comp_assoc, hΦ.comm_L, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hΨ.comm_R, ← LinearMap.comp_assoc, hΦ.comm_R, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hΨ.comm_ι, ← LinearMap.comp_assoc, hΦ.comm_ι, LinearMap.comp_assoc]
  · rw [← LinearMap.comp_assoc, hΦ.comm_Tr, LinearMap.comp_assoc, hΨ.comm_Tr,
      ← LinearMap.comp_assoc]

theorem admissibleSmul : AdmissibleSmul := by
  intro X c Φ hΦ
  refine ⟨fun t g => ?_, fun t g => ?_, fun t => ?_, fun t => ?_⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hΦ.comm_L]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hΦ.comm_R]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hΦ.comm_ι]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hΦ.comm_Tr]

theorem admissibleAdjoint : AdmissibleAdjoint := by
  intro X Φ hΦ
  refine ⟨fun t g => ?_, fun t g => ?_, fun t => ?_, fun t => ?_⟩
  · have := congrArg LinearMap.adjoint (hΦ.comm_L t g⁻¹)
    rwa [LinearMap.adjoint_comp, LinearMap.adjoint_comp, X.L_unitary, inv_inv, eq_comm] at this
  · have := congrArg LinearMap.adjoint (hΦ.comm_R t g⁻¹)
    rwa [LinearMap.adjoint_comp, LinearMap.adjoint_comp, X.R_unitary, inv_inv, eq_comm] at this
  · have := congrArg LinearMap.adjoint (hΦ.comm_Tr t)
    rwa [LinearMap.adjoint_comp, LinearMap.adjoint_comp, Tr, LinearMap.adjoint_adjoint] at this
  · have := congrArg LinearMap.adjoint (hΦ.comm_ι t)
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp] at this
    rw [Tr]
    exact this

/-! ### Theorem 1.5(a) -/

namespace Tower

variable {X : Tower} {Φ : ∀ t, Module.End ℂ (X.H t)}

theorem Admissible.L_apply (hΦ : X.Admissible Φ) (t : ℕ) (g : Perm (Fin t)) (v : X.H t) :
    Φ t (X.L t g v) = X.L t g (Φ t v) := congrArg (· v) (hΦ.comm_L t g)

theorem Admissible.R_apply (hΦ : X.Admissible Φ) (t : ℕ) (g : Perm (Fin t)) (v : X.H t) :
    Φ t (X.R t g v) = X.R t g (Φ t v) := congrArg (· v) (hΦ.comm_R t g)

theorem Admissible.ι_apply (hΦ : X.Admissible Φ) (t : ℕ) (v : X.H t) :
    Φ (t + 1) (X.ι t v) = X.ι t (Φ t v) := congrArg (· v) (hΦ.comm_ι t)

theorem Admissible.iotaPow_apply (hΦ : X.Admissible Φ) (s : ℕ) :
    ∀ (k : ℕ) (v : X.H s), Φ (s + k) (X.iotaPow s k v) = X.iotaPow s k (Φ s v)
  | 0, _ => rfl
  | k + 1, v => by
    rw [iotaPow_succ, iotaPow_succ, ← hΦ.iotaPow_apply s k v]
    exact hΦ.ι_apply (s + k) _

theorem Admissible.gen_apply (hΦ : X.Admissible Φ) (s k : ℕ) (g h : Perm (Fin (s + k)))
    (v : X.H s) : Φ (s + k) (X.L (s + k) g (X.R (s + k) h (X.iotaPow s k v))) =
      X.L (s + k) g (X.R (s + k) h (X.iotaPow s k (Φ s v))) := by
  rw [hΦ.L_apply, hΦ.R_apply, hΦ.iotaPow_apply]

theorem Admissible.J_mapsTo (hΦ : X.Admissible Φ) :
    ∀ (n k : ℕ), ∀ v ∈ X.J n k, Φ n v ∈ X.J n k
  | n, 0 => by intro v _; rw [J_zero]; trivial
  | 0, k + 1 => by
    intro v hv; rw [J_zero_succ, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  | n + 1, k + 1 => by
    rw [J_succ_succ]
    refine span_mapsTo _ ?_
    rintro _ ⟨g, h, w, hw, rfl⟩
    refine Submodule.subset_span ⟨g, h, Φ n w, hΦ.J_mapsTo n k w hw, ?_⟩
    rw [hΦ.L_apply, hΦ.R_apply, hΦ.ι_apply]

theorem Admissible.adjoint (hΦ : X.Admissible Φ) :
    X.Admissible fun t => LinearMap.adjoint (Φ t) := admissibleAdjoint X Φ hΦ

/-- If `p` is `Φ†`-invariant, then `pᗮ` is `Φ`-invariant. -/
theorem orthogonal_mapsTo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (f : Module.End ℂ E) (p : Submodule ℂ E)
    (hp : ∀ v ∈ p, LinearMap.adjoint f v ∈ p) : ∀ v ∈ pᗮ, f v ∈ pᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← LinearMap.adjoint_inner_left]
  exact hv _ (hp u hu)

theorem Admissible.J_orthogonal_mapsTo (hΦ : X.Admissible Φ) (n k : ℕ) :
    ∀ v ∈ (X.J n k)ᗮ, Φ n v ∈ (X.J n k)ᗮ :=
  orthogonal_mapsTo _ _ (hΦ.adjoint.J_mapsTo n k)

theorem Admissible.levelPart_mapsTo (hΦ : X.Admissible Φ) (n l : ℕ) :
    ∀ v ∈ X.levelPart n l, Φ n v ∈ X.levelPart n l :=
  fun v hv => ⟨hΦ.J_mapsTo _ _ v hv.1, hΦ.J_orthogonal_mapsTo _ _ v hv.2⟩

theorem Admissible.top_mapsTo (hΦ : X.Admissible Φ) (n : ℕ) :
    ∀ v ∈ X.top n, Φ n v ∈ X.top n :=
  hΦ.J_orthogonal_mapsTo n 1

/-- `J n k ⊓ (J n (k+1))ᗮ` (the level part with `k = n - l`) is `Φ`-invariant. -/
theorem Admissible.layer_mapsTo (hΦ : X.Admissible Φ) (n k : ℕ) :
    ∀ v ∈ X.J n k ⊓ (X.J n (k + 1))ᗮ, Φ n v ∈ X.J n k ⊓ (X.J n (k + 1))ᗮ :=
  fun v hv => ⟨hΦ.J_mapsTo _ _ v hv.1, hΦ.J_orthogonal_mapsTo _ _ v hv.2⟩

end Tower

theorem levelsInvariant : LevelsInvariant := fun _ _ hΦ => hΦ.J_mapsTo

theorem levelPartsInvariant : LevelPartsInvariant := fun _ _ hΦ => hΦ.levelPart_mapsTo

theorem topInvariant : TopInvariant := fun _ _ hΦ => hΦ.top_mapsTo

theorem quotientTop : QuotientTop := by
  intro X Φ hΦ n
  have hc : IsCompl (X.J n 1) (X.top n) := Submodule.isCompl_orthogonal _
  refine ⟨Submodule.quotientEquivOfIsCompl _ _ hc, fun v => ?_⟩
  have hv := Submodule.projection_add_projection_eq_self hc v
  set a := (X.J n 1).projection (X.top n) hc v
  set b := (X.top n).projection (X.J n 1) hc.symm v
  have ha : a ∈ X.J n 1 := Submodule.projection_apply_mem hc v
  have hb : b ∈ X.top n := Submodule.projection_apply_mem hc.symm v
  have h1 : (Submodule.Quotient.mk v : X.H n ⧸ X.J n 1) = Submodule.Quotient.mk b := by
    rw [Submodule.Quotient.eq, ← hv, add_sub_cancel_right]
    exact ha
  have h2 : (Submodule.Quotient.mk (Φ n v) : X.H n ⧸ X.J n 1) =
      Submodule.Quotient.mk (Φ n b) := by
    rw [Submodule.Quotient.eq, ← hv, map_add, add_sub_cancel_right]
    exact hΦ.J_mapsTo n 1 a ha
  rw [h1, h2]
  have e1 := congrArg Subtype.val (Submodule.quotientEquivOfIsCompl_apply_mk_right hc ⟨b, hb⟩)
  have e2 := congrArg Subtype.val
    (Submodule.quotientEquivOfIsCompl_apply_mk_right hc ⟨Φ n b, hΦ.top_mapsTo n b hb⟩)
  exact e2.trans (congrArg (Φ n) e1).symm

end BrauerLevels
