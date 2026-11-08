import BrauerLevels.Levels.Basic
import BrauerLevels.Levels.Charpoly

/-!
# Theorem 1.5(b), (c): proofs

Proves the Props of `BrauerLevels/Levels/Statement.lean` for Theorem 1.5(b) (exponent `(n!)^2`) and
(c) (note L81–130). Part (a), Lemma 1.4 and the closure properties are in `Levels/Basic.lean`; the
sharp exponent of (b) under (A2) is in `Levels/Sharp.lean`.

## Main results

* `Tower.levelPart_charpoly_dvd_of_reps`: the core of (b). For `n = l + k`, if the generators
  `L g R h ι^{(k)} w` of `J^{(k)}_n` can all be rewritten using pairs `(g, h)` from a finite family
  `rep : Q → S_n × S_n`, then `χ(Φ_n | 𝓛^n_l) ∣ χ(Φ_l | T_l)^|Q|`. The proof is the note's (L103–117):
  `y ↦ P(∑_q L R ι^{(k)} y_q)`, with `P` the orthogonal projection onto `(J^{(k+1)}_n)ᗮ`, is a
  surjective intertwiner `⊕_Q T_l ↠ 𝓛^n_l`.
* `levelPartCharpolyDvd`: (b) with `Q = S_n × S_n`.
* `charpolyProd`, `specSubset`, `newSpecSubset`, `rootMultiplicityTop`: (c).
-/

open Equiv Polynomial

noncomputable section

namespace BrauerLevels

namespace Tower

variable {X : Tower} {Φ : ∀ t, Module.End ℂ (X.H t)}

/-- The map `Ψ : ⊕_{q ∈ Q} T_l → H_{l+k}`, `y ↦ ∑_q L(g_q) R(h_q) ι^{(k)} y_q`. -/
def Psi (X : Tower) (l k : ℕ) {Q : Type} [Fintype Q]
    (rep : Q → Perm (Fin (l + k)) × Perm (Fin (l + k))) : (Q → X.top l) →ₗ[ℂ] X.H (l + k) :=
  ∑ q, X.L (l + k) (rep q).1 ∘ₗ X.R (l + k) (rep q).2 ∘ₗ X.iotaPow l k ∘ₗ (X.top l).subtype ∘ₗ
    LinearMap.proj q

theorem Psi_apply (l k : ℕ) {Q : Type} [Fintype Q]
    (rep : Q → Perm (Fin (l + k)) × Perm (Fin (l + k))) (y : Q → X.top l) :
    X.Psi l k rep y = ∑ q, X.L (l + k) (rep q).1 (X.R (l + k) (rep q).2 (X.iotaPow l k (y q))) := by
  simp [Psi, LinearMap.sum_apply]

theorem Psi_single (l k : ℕ) {Q : Type} [Fintype Q] [DecidableEq Q]
    (rep : Q → Perm (Fin (l + k)) × Perm (Fin (l + k))) (q : Q) (b : X.top l) :
    X.Psi l k rep (Pi.single q b) =
      X.L (l + k) (rep q).1 (X.R (l + k) (rep q).2 (X.iotaPow l k b)) := by
  rw [Psi_apply, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    rw [Pi.single_eq_of_ne hq', ZeroMemClass.coe_zero, map_zero, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- **Core of Theorem 1.5(b).** -/
theorem levelPart_charpoly_dvd_of_reps (hΦ : X.Admissible Φ) (l k : ℕ) {Q : Type} [Fintype Q]
    [DecidableEq Q] (rep : Q → Perm (Fin (l + k)) × Perm (Fin (l + k)))
    (hrep : ∀ g h : Perm (Fin (l + k)), ∃ (q : Q) (g' h' : Perm (Fin l)), ∀ w : X.H l,
      X.L (l + k) g (X.R (l + k) h (X.iotaPow l k w)) =
        X.L (l + k) (rep q).1 (X.R (l + k) (rep q).2 (X.iotaPow l k (X.L l g' (X.R l h' w)))))
    (hP : ∀ v ∈ X.levelPart (l + k) l, Φ (l + k) v ∈ X.levelPart (l + k) l)
    (hT : ∀ v ∈ X.top l, Φ l v ∈ X.top l) :
    ((Φ (l + k)).restrict hP).charpoly ∣ ((Φ l).restrict hT).charpoly ^ Fintype.card Q := by
  have hLP : X.levelPart (l + k) l = X.J (l + k) k ⊓ (X.J (l + k) (k + 1))ᗮ := by
    rw [levelPart, Nat.add_sub_cancel_left]
  rw [charpoly_restrict_congr _ hLP hP (hΦ.layer_mapsTo _ k)]
  set W := X.J (l + k) (k + 1) with hWdef
  set K := X.J (l + k) k with hKdef
  have hWK : W ≤ K := X.J_antitone _ _
  let P : X.H (l + k) →ₗ[ℂ] X.H (l + k) := (W.starProjection : X.H (l + k) →ₗ[ℂ] X.H (l + k))
  have hP_mem : ∀ v, P v ∈ W := fun v => W.starProjection_apply_mem v
  have hPl_mem : ∀ v ∈ K, v - P v ∈ K ⊓ Wᗮ := fun v hv =>
    ⟨K.sub_mem hv (hWK (hP_mem v)), Submodule.sub_starProjection_mem_orthogonal (K := W) v⟩
  have hgen : ∀ (g h : Perm (Fin (l + k))) {j : ℕ} {w : X.H l}, w ∈ X.J l j →
      X.L (l + k) g (X.R (l + k) h (X.iotaPow l k w)) ∈ X.J (l + k) (k + j) := by
    intro g h j w hw
    have := X.gen_mem_J g h hw
    rwa [Nat.add_comm j k] at this
  have hPsi_mem : ∀ y, X.Psi l k rep y ∈ K := by
    intro y
    rw [Psi_apply]
    exact Submodule.sum_mem _ fun q _ => by
      have := hgen (rep q).1 (rep q).2 (j := 0) (w := (y q : X.H l)) (by rw [J_zero]; trivial)
      rwa [Nat.add_zero] at this
  let f : (Q → X.top l) →ₗ[ℂ] ↥(K ⊓ Wᗮ) :=
    LinearMap.codRestrict _ ((LinearMap.id - P) ∘ₗ X.Psi l k rep)
      (fun y => hPl_mem _ (hPsi_mem y))
  have hf : ∀ y, (f y : X.H (l + k)) = X.Psi l k rep y - P (X.Psi l k rep y) := fun y => rfl
  -- `P` commutes with `Φ`
  have hPΦ : ∀ v, P (Φ (l + k) v) = Φ (l + k) (P v) := by
    intro v
    have h1 : Φ (l + k) v = Φ (l + k) (P v) + Φ (l + k) (v - P v) := by
      rw [← map_add, add_sub_cancel]
    have e1 : P (Φ (l + k) (P v)) = Φ (l + k) (P v) :=
      (Submodule.starProjection_eq_self_iff (K := W)).2 (hΦ.J_mapsTo _ _ _ (hP_mem v))
    have e2 : P (Φ (l + k) (v - P v)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := W)).2
        (hΦ.J_orthogonal_mapsTo _ _ _ (Submodule.sub_starProjection_mem_orthogonal (K := W) v))
    rw [h1, map_add, e1, e2, add_zero]
  have hPsiΦ : ∀ y : Q → X.top l,
      X.Psi l k rep (fun q => (Φ l).restrict hT (y q)) = Φ (l + k) (X.Psi l k rep y) := by
    intro y
    rw [Psi_apply, Psi_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hΦ.gen_apply]
    rfl
  -- surjectivity
  have hdecomp : ∀ v ∈ K, ∃ y : Q → X.top l, v - X.Psi l k rep y ∈ W := by
    intro v hv
    have hK : K = Submodule.span ℂ {v | ∃ (g h : Perm (Fin (l + k))), ∃ w ∈ X.J l 0,
        v = X.L (l + k) g (X.R (l + k) h (X.iotaPow l k w))} := by
      rw [hKdef, ← X.J_add l 0 k, Nat.zero_add]
    rw [hK] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, h, w, -, rfl⟩ := hx
      obtain ⟨q, g', h', hq⟩ := hrep g h
      have hc : IsCompl (X.J l 1) (X.top l) := Submodule.isCompl_orthogonal _
      set w' := X.L l g' (X.R l h' w)
      have hw' := Submodule.projection_add_projection_eq_self hc w'
      have ha := Submodule.projection_apply_mem hc w'
      have hb := Submodule.projection_apply_mem hc.symm w'
      set a := (X.J l 1).projection (X.top l) hc w'
      set b := (X.top l).projection (X.J l 1) hc.symm w'
      have hab : w' - b = a := by rw [← hw', add_sub_cancel_right]
      refine ⟨Pi.single q ⟨b, hb⟩, ?_⟩
      rw [Psi_single, hq]
      show X.L (l + k) (rep q).1 (X.R (l + k) (rep q).2 (X.iotaPow l k w')) -
        X.L (l + k) (rep q).1 (X.R (l + k) (rep q).2 (X.iotaPow l k b)) ∈ W
      rw [← map_sub, ← map_sub, ← map_sub, hab]
      exact hgen (rep q).1 (rep q).2 ha
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨y₁, h₁⟩ := hx
      obtain ⟨y₂, h₂⟩ := hy
      refine ⟨y₁ + y₂, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact W.add_mem h₁ h₂
    | smul a x _ hx =>
      obtain ⟨y, h⟩ := hx
      refine ⟨a • y, ?_⟩
      rw [map_smul, ← smul_sub]
      exact W.smul_mem a h
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := hdecomp u hu.1
    refine ⟨y, Subtype.ext ?_⟩
    rw [hf]
    have hPu : P u = 0 := (Submodule.starProjection_apply_eq_zero_iff (K := W)).2 hu.2
    have hPd : P (u - X.Psi l k rep y) = u - X.Psi l k rep y :=
      (Submodule.starProjection_eq_self_iff (K := W)).2 hy
    rw [map_sub, hPu, zero_sub] at hPd
    rw [← neg_eq_iff_eq_neg.mpr hPd.symm]
    simp
  have hA : f ∘ₗ piMapConst Q ((Φ l).restrict hT) =
      ((Φ (l + k)).restrict (hΦ.layer_mapsTo _ k)) ∘ₗ f := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_apply]
    rw [hf, hf]
    have : (piMapConst Q ((Φ l).restrict hT) y) = fun q => (Φ l).restrict hT (y q) := rfl
    rw [this, hPsiΦ, hPΦ, map_sub]
  have := charpoly_dvd_of_surjective f hsurj _ _ hA
  rwa [charpoly_pi_const] at this

end Tower

open Tower

/-- **Theorem 1.5(b).** -/
theorem levelPartCharpolyDvd : LevelPartCharpolyDvd := by
  intro X Φ hΦ n l hl hP hT
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have := levelPart_charpoly_dvd_of_reps hΦ l k id
    (fun g h => ⟨(g, h), 1, 1, fun w => by simp⟩) hP hT
  rwa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, ← sq] at this

/-! ### Theorem 1.5(c) -/

namespace Tower

variable {X : Tower} {Φ : ∀ t, Module.End ℂ (X.H t)}

theorem charpoly_eq_layers (hΦ : X.Admissible Φ) (n : ℕ) : ∀ m : ℕ,
    (Φ n).charpoly = ((Φ n).restrict (hΦ.J_mapsTo n m)).charpoly *
      ∏ k ∈ Finset.range m, ((Φ n).restrict (hΦ.layer_mapsTo n k)).charpoly
  | 0 => by
    rw [Finset.prod_range_zero, mul_one,
      charpoly_restrict_congr _ (X.J_zero n) _ (fun v _ => Submodule.mem_top),
      charpoly_restrict_top]
  | m + 1 => by
    rw [charpoly_eq_layers hΦ n m, Finset.prod_range_succ,
      charpoly_restrict_eq_mul_orthogonal (Φ n) (X.J_antitone n m) (hΦ.J_mapsTo n m)
        (hΦ.J_mapsTo n (m + 1)) (hΦ.layer_mapsTo n m)]
    ring

theorem charpoly_T_dvd (hΦ : X.Admissible Φ) (l : ℕ) :
    ((Φ l).restrict (hΦ.top_mapsTo l)).charpoly ∣ (Φ l).charpoly := by
  rw [charpoly_eq_mul_of_isCompl (Φ l) (Submodule.isCompl_orthogonal (X.J l 1))
    (hΦ.J_mapsTo l 1) (hΦ.top_mapsTo l)]
  exact dvd_mul_left _ _

end Tower

/-- **Theorem 1.5(c)**, product formula. -/
theorem charpolyProd : CharpolyProd := by
  intro X Φ hΦ n hP
  have hbot : ∀ v ∈ (⊥ : Submodule ℂ (X.H n)), Φ n v ∈ (⊥ : Submodule ℂ (X.H n)) := by
    intro v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  rw [charpoly_eq_layers hΦ n (n + 1), charpoly_restrict_congr _ (X.J_bot n) _ hbot,
    charpoly_restrict_bot, one_mul, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Nat.add_sub_cancel]
  exact charpoly_restrict_congr _ rfl _ _

theorem isRoot_of_isRoot_pow {p : ℂ[X]} {N : ℕ} {μ : ℂ} (h : (p ^ N).IsRoot μ) : p.IsRoot μ := by
  rw [IsRoot, eval_pow] at h
  exact eq_zero_of_pow_eq_zero h

/-- **Theorem 1.5(c)**, `spec Φ_n ⊆ ⋃_{l ≤ n} spec (Φ_l | T_l)`. -/
theorem specSubset : SpecSubset := by
  intro X Φ hΦ n μ hμ
  rw [charpolyProd X Φ hΦ n (hΦ.levelPart_mapsTo n), IsRoot, eval_prod,
    Finset.prod_eq_zero_iff] at hμ
  obtain ⟨l, hl, hμl⟩ := hμ
  rw [Finset.mem_range, Nat.lt_succ_iff] at hl
  refine ⟨l, hl, hΦ.top_mapsTo l, ?_⟩
  rcases hl.lt_or_eq with hl | rfl
  · exact isRoot_of_isRoot_pow (IsRoot.dvd hμl
      (levelPartCharpolyDvd X Φ hΦ n l hl _ (hΦ.top_mapsTo l)))
  · rw [charpoly_restrict_congr _ (levelPartTop X l).1 _ (hΦ.top_mapsTo l)] at hμl
    exact hμl

/-- **Theorem 1.5(c)**, new eigenvalues live on the top level. -/
theorem newSpecSubset : NewSpecSubset := by
  intro X Φ hΦ n μ hμ hnew
  obtain ⟨l, hl, hT, hμl⟩ := specSubset X Φ hΦ n μ hμ
  rcases hl.lt_or_eq with hl | rfl
  · exact absurd (IsRoot.dvd hμl (charpoly_T_dvd hΦ l)) (hnew l hl)
  · exact ⟨hT, hμl⟩

/-- **Theorem 1.5(c)**, multiplicities of new eigenvalues. -/
theorem rootMultiplicityTop : RootMultiplicityTop := by
  intro X Φ hΦ n μ hnew hT
  have hP := hΦ.levelPart_mapsTo n
  rw [charpolyProd X Φ hΦ n hP, Finset.prod_range_succ,
    rootMultiplicity_mul (mul_ne_zero (Monic.ne_zero (monic_prod_of_monic _ _
      fun l _ => LinearMap.charpoly_monic _)) (LinearMap.charpoly_monic _).ne_zero),
    charpoly_restrict_congr _ (levelPartTop X n).1 _ hT]
  convert zero_add _
  apply rootMultiplicity_eq_zero
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff]
  rintro ⟨l, hl, hμl⟩
  rw [Finset.mem_range] at hl
  exact hnew l hl (hΦ.top_mapsTo l) (isRoot_of_isRoot_pow (IsRoot.dvd hμl
    (levelPartCharpolyDvd X Φ hΦ n l hl _ (hΦ.top_mapsTo l))))

end BrauerLevels
