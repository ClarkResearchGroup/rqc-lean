import BrauerLevels.Levels.Proof

/-!
# Theorem 1.5(b), sharp exponent under (A2)

Proves `LevelPartCharpolyDvdSharp` of `BrauerLevels/Levels/Statement.lean` (note L91, L118–119).

For `n = l + k`, the Young-type subgroup `G ≤ S_n × S_n` consists of the pairs
`(g' ⊕ σ, h' ⊕ σ)` with `g', h' ∈ S_l` acting on the first `l` points and one common `σ ∈ S_k`
acting on the last `k` points (`youngHom`, `young`). By (A1) and (A2),
`L(g γ₁) R(h γ₂) ι^{(k)} = L(g) R(h) ι^{(k)} L(g') R(h')` for `γ ∈ G` (`young_action`), so the
direct sum of the proof of (b) may be indexed by the cosets `(S_n × S_n) ⧸ G`. There are
`(n!)² / ((l!)² k!) = C(n,l)² k!` of them (`card_quotient_young`); the note phrases this as counting
partial matchings.

## Main results

* `Tower.inclPow_eq`: the iterated inclusion `S_l ⊂ S_{l+k}` is `g ↦ g ⊕ 1`.
* `Tower.young_action`, `card_quotient_young`, `levelPartCharpolyDvdSharp`.
-/

open Equiv Polynomial

noncomputable section

namespace BrauerLevels

namespace Tower

theorem incl_castSucc {t : ℕ} (g : Perm (Fin t)) (j : Fin t) :
    incl g (Fin.castSucc j) = Fin.castSucc (g j) := by
  simp [incl, Equiv.permCongr_apply, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

theorem incl_last {t : ℕ} (g : Perm (Fin t)) : incl g (Fin.last t) = Fin.last t := by
  simp [incl, Equiv.permCongr_apply, finSuccEquivLast_last]

theorem inclPow_apply_lt {s : ℕ} (g : Perm (Fin s)) :
    ∀ (k : ℕ) (i : Fin (s + k)) (h : (i : ℕ) < s), (inclPow k g i : ℕ) = g ⟨i, h⟩
  | 0, _, _ => rfl
  | k + 1, i, h => by
    induction i using Fin.lastCases with
    | last => exact absurd h (by simp)
    | cast j =>
      show (incl (inclPow k g) (Fin.castSucc j) : ℕ) = _
      rw [incl_castSucc, Fin.val_castSucc, inclPow_apply_lt g k j h]
      rfl

theorem inclPow_apply_ge {s : ℕ} (g : Perm (Fin s)) :
    ∀ (k : ℕ) (i : Fin (s + k)), s ≤ (i : ℕ) → inclPow k g i = i
  | 0, i, h => absurd i.2 (by omega)
  | k + 1, i, h => by
    induction i using Fin.lastCases with
    | last => exact incl_last _
    | cast j =>
      show incl (inclPow k g) (Fin.castSucc j) = _
      rw [incl_castSucc, inclPow_apply_ge g k j h]

/-- The iterated inclusion is `g ↦ g ⊕ 1` under `Fin s ⊕ Fin k ≃ Fin (s + k)`. -/
theorem inclPow_eq {s : ℕ} (k : ℕ) (g : Perm (Fin s)) :
    inclPow k g = finSumFinEquiv.permCongr (Perm.sumCongr g 1) := by
  ext i
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with j | j
  · rw [inclPow_apply_lt g k _ (by simp)]
    simp
  · rw [inclPow_apply_ge g k _ (by simp)]
    simp

/-- `1 ⊕ σ` fixes the first `s` points. -/
theorem sumCongr_one_fix {s k : ℕ} (σ : Perm (Fin k)) (i : Fin (s + k)) (h : (i : ℕ) < s) :
    finSumFinEquiv.permCongr (Perm.sumCongr (1 : Perm (Fin s)) σ) i = i := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with j | j
  · simp
  · simp at h

theorem permCongr_mul' {α β : Type*} (e : α ≃ β) (p q : Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q := by
  ext x; simp [Equiv.permCongr_apply, Perm.mul_apply]

/-- `(g', h', σ) ↦ (g' ⊕ σ, h' ⊕ σ)`. -/
def youngHom (l k : ℕ) :
    Perm (Fin l) × Perm (Fin l) × Perm (Fin k) →* Perm (Fin (l + k)) × Perm (Fin (l + k)) where
  toFun x := (finSumFinEquiv.permCongr (Perm.sumCongr x.1 x.2.2),
    finSumFinEquiv.permCongr (Perm.sumCongr x.2.1 x.2.2))
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, Perm.sumCongr_one]
    ext <;> simp [Equiv.permCongr_apply]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, ← Perm.sumCongr_mul, permCongr_mul']
    rfl

theorem youngHom_injective (l k : ℕ) : Function.Injective (youngHom l k) := by
  rintro ⟨g₁, h₁, σ₁⟩ ⟨g₂, h₂, σ₂⟩ hxy
  simp only [youngHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have e1 := finSumFinEquiv.permCongr.injective h1
  have e2 := finSumFinEquiv.permCongr.injective h2
  have hg : g₁ = g₂ := Equiv.ext fun j => Sum.inl_injective (congrArg (· (Sum.inl j)) e1)
  have hh : h₁ = h₂ := Equiv.ext fun j => Sum.inl_injective (congrArg (· (Sum.inl j)) e2)
  have hσ : σ₁ = σ₂ := Equiv.ext fun j => Sum.inr_injective (congrArg (· (Sum.inr j)) e1)
  rw [hg, hh, hσ]

/-- The subgroup `G = {(g' ⊕ σ, h' ⊕ σ)}` of `S_{l+k} × S_{l+k}`. -/
def young (l k : ℕ) : Subgroup (Perm (Fin (l + k)) × Perm (Fin (l + k))) := (youngHom l k).range

theorem card_young (l k : ℕ) :
    Nat.card (young l k) = l.factorial * l.factorial * k.factorial := by
  rw [young, ← Nat.card_congr (MonoidHom.ofInjective (youngHom_injective l k)).toEquiv]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_assoc]

theorem card_quotient_young (l k : ℕ) :
    Nat.card ((Perm (Fin (l + k)) × Perm (Fin (l + k))) ⧸ young l k) =
      (l + k).choose l ^ 2 * k.factorial := by
  have h := (young l k).card_mul_index
  rw [card_young, Nat.card_prod, Nat.card_perm, Nat.card_fin, Subgroup.index_eq_card] at h
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l k)
  rw [Nat.add_sub_cancel_left] at hc
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < l.factorial * l.factorial * k.factorial)
  rw [h, ← hc]
  ring

variable (X : Tower)

/-- For `γ ∈ G`, `L(γ₁) R(γ₂) ι^{(k)} = ι^{(k)} L(g') R(h')` (uses (A1) and (A2)). -/
theorem young_action (hA2 : X.A2) {l k : ℕ} {γ : Perm (Fin (l + k)) × Perm (Fin (l + k))}
    (hγ : γ ∈ young l k) : ∃ g' h' : Perm (Fin l), ∀ w : X.H l,
      X.L (l + k) γ.1 (X.R (l + k) γ.2 (X.iotaPow l k w)) = X.iotaPow l k (X.L l g' (X.R l h' w)) := by
  obtain ⟨⟨g', h', σ⟩, rfl⟩ := hγ
  refine ⟨g', h', fun w => ?_⟩
  set π := finSumFinEquiv.permCongr (Perm.sumCongr (1 : Perm (Fin l)) σ)
  have hg : (youngHom l k (g', h', σ)).1 = inclPow k g' * π := by
    rw [inclPow_eq, ← permCongr_mul', Perm.sumCongr_mul, mul_one, one_mul]; rfl
  have hh : (youngHom l k (g', h', σ)).2 = inclPow k h' * π := by
    rw [inclPow_eq, ← permCongr_mul', Perm.sumCongr_mul, mul_one, one_mul]; rfl
  have hπ := congrArg (· w) (hA2 l k π (sumCongr_one_fix σ))
  simp only [LinearMap.coe_comp, Function.comp_apply] at hπ
  rw [hg, hh, ← X.L_mul, ← X.R_mul, X.L_R (l + k) π (inclPow k h'), hπ, iotaPow_L, iotaPow_R]

end Tower

open Tower

/-- **Theorem 1.5(b), sharp count.** -/
theorem levelPartCharpolyDvdSharp : LevelPartCharpolyDvdSharp := by
  classical
  intro X hA2 Φ hΦ n l hl hP hT
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  let Q := (Perm (Fin (l + k)) × Perm (Fin (l + k))) ⧸ young l k
  have hrep : ∀ g h : Perm (Fin (l + k)), ∃ (q : Q) (g' h' : Perm (Fin l)), ∀ w : X.H l,
      X.L (l + k) g (X.R (l + k) h (X.iotaPow l k w)) =
        X.L (l + k) (q.out).1 (X.R (l + k) (q.out).2
          (X.iotaPow l k (X.L l g' (X.R l h' w)))) := by
    intro g h
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul (young l k) (g, h)
    obtain ⟨g', h', hgh⟩ := X.young_action hA2 (inv_mem γ.2)
    refine ⟨((g, h) : Perm (Fin (l + k)) × Perm (Fin (l + k))), g', h', fun w => ?_⟩
    have hx : ((g, h) : Perm (Fin (l + k)) × Perm (Fin (l + k))) =
        (QuotientGroup.mk (s := young l k) (g, h) : Q).out * (γ : _)⁻¹ := by
      simp [hγ]
    rw [← hgh w]
    conv_lhs => rw [show g = ((g, h) : Perm (Fin (l + k)) × Perm (Fin (l + k))).1 from rfl,
      show h = ((g, h) : Perm (Fin (l + k)) × Perm (Fin (l + k))).2 from rfl, hx]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [← X.L_mul, ← X.R_mul]
    congr 1
    exact X.L_R (l + k) _ _ _
  have := levelPart_charpoly_dvd_of_reps hΦ l k (fun q : Q => q.out) hrep hP hT
  rw [Fintype.card_eq_nat_card, card_quotient_young] at this
  rwa [Nat.add_sub_cancel_left]

end BrauerLevels
