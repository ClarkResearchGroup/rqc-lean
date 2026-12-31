import Designs.KCopies.Pairs.PairBridge
import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Additive.HigherMoments.Sweeps.Colouring
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OperatorFamily

/-!
# Typical operators and the partial transposition

In a mixed sector (`r + 1` copies of `U`, `r' + 1` copies of `Ū`) the partial transposition of the conjugate copies turns the
channel of a circuit into the one for `r + r' + 2` copies of `U`. It keeps Hilbert–Schmidt norms, but not positivity.

An operator `Y` is `x`-*typical* if, for every pair of a forward and a conjugate copy, no part of `Y` has the maximally
entangled state on all but `x` sites.

## Main definitions

* `pT`: the partial transposition; `Typ x Y`: `Y` is `x`-typical; `IsThrough π`: the permutation `π` keeps the forward copies
  among themselves; `siteShift ν`: relabelling of the sites; `SiteInv`: invariance under it.

## Main results

* `pT_chanList`, `pT_matchOut`, `pT_haarCE`, `traceOut_pT`, `hsN_pT`;
* **`compNorm_pT_eq_zero`**: for a typical `Y` the components of `pT Y` for permutations that are not through vanish on all
  sets of at most `x` sites.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-- The operators on the sector `(p, p')` with the reference `α`. -/
abbrev SecOp (n q p p' : ℕ) (α : Type) : Type := Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

variable {n q p p' r r' : ℕ} {α : Type}

/-! ## Definitions -/

/-- **The partial transposition** of the conjugate copies. They become the last `p'` of `p + p'` forward copies. -/
def pT : SecOp n q p p' α →ₗ[ℂ] SecOp n q (p + p') 0 α where
  toFun X := Matrix.of fun x y =>
    X ((fun c => x.1.1 (Fin.castAdd p' c), fun c => y.1.1 (Fin.natAdd p c)), x.2)
      ((fun c => y.1.1 (Fin.castAdd p' c), fun c => x.1.1 (Fin.natAdd p c)), y.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The permutation `π` of the `p + p'` copies maps the first `p` copies to themselves. -/
def IsThrough (p p' : ℕ) (π : Equiv.Perm (Fin (p + p'))) : Prop := ∀ c : Fin p, (π (Fin.castAdd p' c)).val < p

/-- The sites are relabelled by `ν` in all copies. -/
def siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) : SecOp n q p p' α :=
  X.submatrix (fun x => ((fun c i => x.1.1 c (ν i), fun c i => x.1.2 c (ν i)), x.2))
    (fun x => ((fun c i => x.1.1 c (ν i), fun c i => x.1.2 c (ν i)), x.2))

/-- `X` is invariant under all relabellings of the sites. -/
def SiteInv (X : SecOp n q p p' α) : Prop := ∀ ν : Equiv.Perm (Fin n), siteShift ν X = X

variable [Fintype α] [DecidableEq α]

/-- **`x`-typical operators**: for every pair of a forward and a conjugate copy and every set `V` with at most `x` sites
outside, the projection onto the maximally entangled state of the pair on `V` vanishes. -/
def Typ (x : ℝ) (Y : SecOp n q (r + 1) (r' + 1) α) : Prop :=
  ∀ (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)), ((Vᶜ).card : ℝ) ≤ x → latPair α V i j * Y = 0

/-! ## The partial transposition -/

/-- A sum over pairs, after an involution of the pairs. -/
theorem sum_sum_involutive {I M : Type*} [Fintype I] [AddCommMonoid M] (f : I × I → I × I)
    (hf : Function.Involutive f) (K : I → I → M) :
    ∑ v, ∑ u, K v u = ∑ v, ∑ u, K (f (v, u)).1 (f (v, u)).2 := by
  have h1 : ∑ x : I × I, K (f x).1 (f x).2 = ∑ x : I × I, K x.1 x.2 :=
    Equiv.sum_comp (hf.toPerm f) fun x : I × I => K x.1 x.2
  have h2 : ∑ x : I × I, K x.1 x.2 = ∑ v, ∑ u, K v u := Fintype.sum_prod_type _
  have h3 : ∑ x : I × I, K (f x).1 (f x).2 = ∑ v, ∑ u, K (f (v, u)).1 (f (v, u)).2 := Fintype.sum_prod_type _
  exact h2.symm.trans (h1.symm.trans h3)

/-- The `p + p'` copies as `p` copies and `p'` copies. -/
def splitP (n q p p' : ℕ) : PReg n q (p + p') 0 ≃ PReg n q p p' where
  toFun x := (fun c => x.1 (Fin.castAdd p' c), fun c => x.1 (Fin.natAdd p c))
  invFun y := (Fin.append y.1 y.2, fun c => c.elim0)
  left_inv x := by
    have h : ∀ c : Fin (p + p'), Fin.append (fun c => x.1 (Fin.castAdd p' c)) (fun c => x.1 (Fin.natAdd p c)) c =
        x.1 c := by
      intro c
      refine Fin.addCases (fun i => ?_) (fun i => ?_) c
      · exact Fin.append_left _ _ i
      · exact Fin.append_right _ _ i
    exact Prod.ext (funext h) (Subsingleton.elim _ _)
  right_inv y := Prod.ext (funext fun c => Fin.append_left _ _ c) (funext fun c => Fin.append_right _ _ c)

/-- `splitP` with the reference. -/
def splitPA (n q p p' : ℕ) (α : Type) : PReg n q (p + p') 0 × α ≃ PReg n q p p' × α :=
  (splitP n q p p').prodCongr (Equiv.refl α)

omit [Fintype α] [DecidableEq α] in
theorem pT_apply (X : SecOp n q p p' α) (x y : PReg n q (p + p') 0 × α) :
    pT X x y = X (((splitPA n q p p' α x).1.1, (splitPA n q p p' α y).1.2), (splitPA n q p p' α x).2)
      (((splitPA n q p p' α y).1.1, (splitPA n q p p' α x).1.2), (splitPA n q p p' α y).2) := rfl

omit [DecidableEq α] in
theorem hsN_pT (X : SecOp n q p p' α) : hsN (pT X) = hsN X := by
  have h0 : ∀ F : PReg n q p p' × α → PReg n q p p' × α → ℝ,
      ∑ y, ∑ x, F (splitPA n q p p' α x) (splitPA n q p p' α y) = ∑ b, ∑ a, F a b := fun F =>
    (Finset.sum_congr rfl fun y _ => Equiv.sum_comp (splitPA n q p p' α) fun a => F a (splitPA n q p p' α y)).trans
      (Equiv.sum_comp (splitPA n q p p' α) fun b => ∑ a, F a b)
  have hinv : Function.Involutive fun w : (PReg n q p p' × α) × (PReg n q p p' × α) =>
      ((((w.1.1.1, w.2.1.2), w.1.2), ((w.2.1.1, w.1.1.2), w.2.2)) :
        (PReg n q p p' × α) × (PReg n q p p' × α)) := fun _ => rfl
  have h1 := sum_sum_involutive _ hinv fun b a : PReg n q p p' × α => ‖X a b‖ ^ 2
  rw [hsN_eq_sum, hsN_eq_sum, h1]
  exact h0 fun a b => ‖X ((a.1.1, b.1.2), a.2) ((b.1.1, a.1.2), b.2)‖ ^ 2

omit [Fintype α] [DecidableEq α] in
theorem traceOut_pT (X : SecOp n q p p' α) : traceOut (pT X) = traceOut X := by
  ext a b
  exact Equiv.sum_comp (splitP n q p p') fun x => X (x, a) (x, b)

/-- The entries of `A X Aᴴ` for an operator `A` that is the identity on the reference. -/
theorem kronOne_conj_apply {P : Type*} [Fintype P] (A : Matrix P P ℂ) (X : Matrix (P × α) (P × α) ℂ) (x : P) (s : α)
    (y : P) (t : α) : ((A ⊗ₖ (1 : Matrix α α ℂ)) * X * (A ⊗ₖ (1 : Matrix α α ℂ))ᴴ) (x, s) (y, t) =
      ∑ v, ∑ u, A x u * X (u, s) (v, t) * star (A y v) := by
  rw [conjTranspose_kronecker, conjTranspose_one, Ops.mul_kronOne_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Ops.kronOne_mul_apply, Finset.sum_mul, conjTranspose_apply]

theorem parRep_mk_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (a c : Fin p → Reg n q) (b d : Fin p' → Reg n q) :
    parRep p p' U (a, b) (c, d) = (∏ i, U (a i) (c i)) * star (∏ j, U (b j) (d j)) := by
  rw [star_prod]
  rfl

theorem parRep_add_zero_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (x u : PReg n q (p + p') 0) :
    parRep (p + p') 0 U x u = (∏ i, U ((splitP n q p p' x).1 i) ((splitP n q p p' u).1 i)) *
      ∏ j, U ((splitP n q p p' x).2 j) ((splitP n q p p' u).2 j) := by
  show (∏ c : Fin (p + p'), U (x.1 c) (u.1 c)) * ∏ j : Fin 0, star (U (x.2 j) (u.2 j)) = _
  rw [Fin.prod_univ_zero, mul_one, Fin.prod_univ_add]
  rfl

/-- The partial transposition turns `U^{⊗p} ⊗ Ū^{⊗p'}` into `U^{⊗(p + p')}`. -/
theorem pT_conj (U : Matrix (Reg n q) (Reg n q) ℂ) (X : SecOp n q p p' α) :
    pT ((parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * X * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ) =
      (parRep (p + p') 0 U ⊗ₖ (1 : Matrix α α ℂ)) * pT X * (parRep (p + p') 0 U ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  ext ⟨x, s⟩ ⟨y, t⟩
  have h1 : pT ((parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * X * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ) (x, s) (y, t) =
      ∑ v, ∑ u, parRep p p' U ((splitP n q p p' x).1, (splitP n q p p' y).2) u * X (u, s) (v, t) *
        star (parRep p p' U ((splitP n q p p' y).1, (splitP n q p p' x).2) v) :=
    kronOne_conj_apply (parRep p p' U) X ((splitP n q p p' x).1, (splitP n q p p' y).2) s
      ((splitP n q p p' y).1, (splitP n q p p' x).2) t
  have h2 := kronOne_conj_apply (parRep (p + p') 0 U) (pT X) x s y t
  obtain ⟨G, hG⟩ : ∃ G : PReg n q p p' → PReg n q p p' → ℂ, ∀ v u, G v u =
      ((∏ i, U ((splitP n q p p' x).1 i) (u.1 i)) * ∏ j, U ((splitP n q p p' x).2 j) (u.2 j)) *
        X ((u.1, v.2), s) ((v.1, u.2), t) *
          star ((∏ i, U ((splitP n q p p' y).1 i) (v.1 i)) * ∏ j, U ((splitP n q p p' y).2 j) (v.2 j)) :=
    ⟨_, fun _ _ => rfl⟩
  have h3 : ∑ v, ∑ u, parRep (p + p') 0 U x u * pT X (u, s) (v, t) * star (parRep (p + p') 0 U y v) =
      ∑ v, ∑ u, G v u := by
    calc ∑ v, ∑ u, parRep (p + p') 0 U x u * pT X (u, s) (v, t) * star (parRep (p + p') 0 U y v)
        = ∑ v, ∑ u, G (splitP n q p p' v) (splitP n q p p' u) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          rw [parRep_add_zero_apply, parRep_add_zero_apply, hG]
          rfl
      _ = ∑ v, ∑ u, G (splitP n q p p' v) u :=
          Finset.sum_congr rfl fun v _ => Equiv.sum_comp (splitP n q p p') fun u => G (splitP n q p p' v) u
      _ = ∑ v, ∑ u, G v u := Equiv.sum_comp (splitP n q p p') fun v => ∑ u, G v u
  have hinv : Function.Involutive fun w : PReg n q p p' × PReg n q p p' =>
      (((w.1.1, w.2.2), (w.2.1, w.1.2)) : PReg n q p p' × PReg n q p p') := fun _ => rfl
  rw [h1, h2, h3, sum_sum_involutive _ hinv]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  show parRep p p' U ((splitP n q p p' x).1, (splitP n q p p' y).2) (u.1, v.2) * X ((u.1, v.2), s) ((v.1, u.2), t) *
    star (parRep p p' U ((splitP n q p p' y).1, (splitP n q p p' x).2) (v.1, u.2)) = G v u
  rw [parRep_mk_apply, parRep_mk_apply, hG]
  simp only [star_mul', star_star]
  ring

theorem gateCE_entry (e : Edge n) (Z : SecOp n q p p' α) (x y : PReg n q p p' × α) :
    gateCE p p' α e Z x y = ∫ u : UG (Fin q × Fin q),
      ((parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) * Z *
        (parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) x y
          ∂haar (Fin q × Fin q) := rfl

theorem haarCE_entry (Z : SecOp n q p p' α) (x y : PReg n q p p' × α) :
    haarCE p p' α Z x y = ∫ u : UG (Reg n q),
      ((parRep p p' (u : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * Z *
        (parRep p p' (u : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) x y ∂haar (Reg n q) := rfl

theorem pT_gateCE (e : Edge n) (X : SecOp n q p p' α) :
    pT (gateCE p p' α e X) = gateCE (p + p') 0 α e (pT X) := by
  ext x y
  rw [pT_apply, gateCE_entry, gateCE_entry]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact congrFun (congrFun (pT_conj (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) X) x) y

theorem pT_chanList (l : List (Edge n)) (X : SecOp n q p p' α) :
    pT (chanList p p' α l X) = chanList (p + p') 0 α l (pT X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, pT_gateCE]

theorem pT_layerAvg (X : SecOp n q p p' α) : pT (layerAvg p p' α X) = layerAvg (p + p') 0 α (pT X) := by
  unfold layerAvg
  rw [map_smul, map_sum]
  exact congrArg (fun w => (n.factorial : ℂ)⁻¹ • w) (Finset.sum_congr rfl fun σ _ => pT_chanList _ _)

theorem pT_matchOut (T : ℕ) (X : SecOp n q p p' α) :
    pT (matchOut p p' α n T X) = matchOut (p + p') 0 α n T (pT X) := by
  induction T with
  | zero => rw [matchOut_zero, matchOut_zero]
  | succ T ih => rw [matchOut_succ, matchOut_succ, pT_layerAvg, ih]

theorem pT_haarCE (X : SecOp n q p p' α) : pT (haarCE p p' α X) = haarCE (p + p') 0 α (pT X) := by
  ext x y
  rw [pT_apply, haarCE_entry, haarCE_entry]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact congrFun (congrFun (pT_conj (u : Matrix (Reg n q) (Reg n q) ℂ) X) x) y

/-- The reduced state on the reference. -/
theorem hsN_traceOut_eq_refNorm (hq : 1 ≤ q) (Y : SecOp n q p p' α) :
    hsN (traceOut Y) = (q : ℝ) ^ ((p + p') * n) * refNorm (pT Y) ^ 2 := by
  rw [← traceOut_pT]
  exact MatchWeak.hsN_traceOut_eq hq (pT Y)

theorem depol_univ_chanList {t : ℕ} (hq : 1 ≤ q) (l : List (Edge n)) (Z : SecOp n q t 0 α) :
    depol Finset.univ (chanList t 0 α l Z) = depol Finset.univ Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, ih, depol_gateCE_of_mem hq (Finset.mem_univ _) (Finset.mem_univ _)]

theorem refNorm_pT_matchOut (hq : 1 ≤ q) (T : ℕ) (Y : SecOp n q p p' α) :
    refNorm (pT (matchOut p p' α n T Y)) = refNorm (pT Y) := by
  have h : depol Finset.univ (matchOut (p + p') 0 α n T (pT Y)) = depol Finset.univ (pT Y) := by
    have h1 : ∀ σ : Fin T → Equiv.Perm (Fin n),
        depol Finset.univ ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ •
          chanList (p + p') 0 α (matchSched σ) (pT Y)) =
        (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • depol Finset.univ (pT Y) := fun σ => by
      rw [LinearMap.map_smul_of_tower, depol_univ_chanList hq]
    rw [matchOut_apply, map_sum, Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.sum_smul, sum_matchWeight, one_smul]
  unfold refNorm
  rw [pT_matchOut, h]

/-! ## Permutations that are not through -/

/-- The family `z` with the values of the copy `k` on the sites of `V` replaced by `b`. -/
def setK {t : ℕ} (V : Finset (Fin n)) (k : Fin t) (b : {s // s ∈ V} → Fin q) (z : Fin t → Reg n q) : Fin t → Reg n q :=
  Function.update z k fun s => if h : s ∈ V then b ⟨s, h⟩ else z k s

theorem setK_of_ne {t : ℕ} {V : Finset (Fin n)} {k d : Fin t} (hd : d ≠ k) (b : {s // s ∈ V} → Fin q)
    (z : Fin t → Reg n q) : setK V k b z d = z d := Function.update_of_ne hd _ _

theorem setK_mem {t : ℕ} {V : Finset (Fin n)} (k : Fin t) (b : {s // s ∈ V} → Fin q) (z : Fin t → Reg n q) {s : Fin n}
    (h : s ∈ V) : setK V k b z k s = b ⟨s, h⟩ := by
  unfold setK
  rw [Function.update_self]
  exact dite_eq_left h

theorem setK_off {t : ℕ} {V : Finset (Fin n)} (k d : Fin t) (b : {s // s ∈ V} → Fin q) (z : Fin t → Reg n q) {s : Fin n}
    (h : s ∉ V) : setK V k b z d s = z d s := by
  by_cases hd : d = k
  · subst hd
    unfold setK
    rw [Function.update_self]
    exact dite_eq_right h
  · rw [setK_of_ne hd]

/-- The configuration `w` with the copies `i` and `j` replaced by `b` on the sites of `V`. -/
def fillP (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) (b : {s // s ∈ V} → Fin q)
    (w : PReg n q (r + 1) (r' + 1) × α) : PReg n q (r + 1) (r' + 1) × α :=
  ((setK V i b w.1.1, setK V j b w.1.2), w.2)

/-- A row of `Ω_{ij,V}`: the average over the common values of the two copies on `V`. -/
theorem sum_latPair_mul (hq : 1 ≤ q) (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (f : PReg n q (r + 1) (r' + 1) × α → ℂ) {w : PReg n q (r + 1) (r' + 1) × α}
    (hw : ∀ s ∈ V, w.1.1 i s = w.1.2 j s) :
    ∑ w', latPair α V i j w w' * f w' =
      ((q ^ V.card : ℕ) : ℂ)⁻¹ * ∑ b : {s // s ∈ V} → Fin q, f (fillP V i j b w) := by
  have hfill : ∀ b : {s // s ∈ V} → Fin q, PairOn V i j w (fillP V i j b w) ∧
      AgreeOffP (r + 1) (r' + 1) α V w (fillP V i j b w) := by
    intro b
    refine ⟨⟨hw, fun s hs => ?_, fun m hm s _ => ?_, fun m hm s _ => ?_⟩, fun m s hs => ?_, fun m s hs => ?_, rfl⟩
    · exact (setK_mem i b w.1.1 hs).trans (setK_mem j b w.1.2 hs).symm
    · exact (congrFun (setK_of_ne hm b w.1.1) s).symm
    · exact (congrFun (setK_of_ne hm b w.1.2) s).symm
    · exact (setK_off i m b w.1.1 hs).symm
    · exact (setK_off j m b w.1.2 hs).symm
  have hinj : Function.Injective fun b : {s // s ∈ V} → Fin q => fillP V i j b w := by
    intro b b' h
    funext s
    have h1 : (fillP V i j b w).1.1 i s.1 = (fillP V i j b' w).1.1 i s.1 :=
      congrArg (fun x : PReg n q (r + 1) (r' + 1) × α => x.1.1 i s.1) h
    exact (setK_mem i b w.1.1 s.2).symm.trans (h1.trans (setK_mem i b' w.1.1 s.2))
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (fun b : {s // s ∈ V} → Fin q => fillP V i j b w) hinj _ _ (fun w' hw' => ?_)
    fun b => ?_).symm
  · have hn : ¬ (PairOn V i j w w' ∧ AgreeOffP (r + 1) (r' + 1) α V w w') := by
      intro h
      refine hw' ⟨fun s => w'.1.1 i s.1, Prod.ext (Prod.ext (funext fun m => funext fun s => ?_)
        (funext fun m => funext fun s => ?_)) h.2.2.2⟩
      · show setK V i (fun s => w'.1.1 i s.1) w.1.1 m s = w'.1.1 m s
        by_cases hs : s ∈ V
        · by_cases hm : m = i
          · subst hm
            exact setK_mem _ _ w.1.1 hs
          · rw [setK_of_ne hm]
            exact h.1.2.2.1 m hm s hs
        · rw [setK_off i m _ w.1.1 hs]
          exact h.2.1 m s hs
      · show setK V j (fun s => w'.1.1 i s.1) w.1.2 m s = w'.1.2 m s
        by_cases hs : s ∈ V
        · by_cases hm : m = j
          · subst hm
            exact (setK_mem _ _ w.1.2 hs).trans (h.1.2.1 s hs)
          · rw [setK_of_ne hm]
            exact h.1.2.2.2 m hm s hs
        · rw [setK_off j m _ w.1.2 hs]
          exact h.2.2.1 m s hs
    show latPair α V i j w w' * f w' = 0
    rw [latPair_apply_pairOn hq, ite_eq_right hn, zero_mul]
  · show ((q ^ V.card : ℕ) : ℂ)⁻¹ * f (fillP V i j b w) = latPair α V i j w (fillP V i j b w) * f (fillP V i j b w)
    rw [latPair_apply_pairOn hq, ite_eq_left (hfill b)]

/-- If `π` moves the forward copy `c` to the conjugate copy `j`, and `Y` has no maximally entangled state of these two
copies on `V`, then `π (pT Y)` vanishes after the sites of `V` are depolarized. -/
theorem depol_permR_pT_eq_zero (hq : 1 ≤ q) {V : Finset (Fin n)} {Y : SecOp n q (r + 1) (r' + 1) α}
    {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} {c : Fin (r + 1)} {j : Fin (r' + 1)}
    (hc : π (Fin.castAdd (r' + 1) c) = Fin.natAdd (r + 1) j) (h : latPair α V c j * Y = 0) :
    depol V (permR n q α π * pT Y) = 0 := by
  ext x y
  obtain ⟨k, hk⟩ : ∃ k : Fin (r + 1 + (r' + 1)), k = Fin.natAdd (r + 1) j := ⟨_, rfl⟩
  have hm : ∀ (d : Fin (r + 1 + (r' + 1))) (s : Fin n), s ∈ V →
      (d, s) ∈ (Finset.univ : Finset (Fin (r + 1 + (r' + 1)))) ×ˢ V := fun d s hs =>
    Finset.mem_product.2 ⟨Finset.mem_univ d, hs⟩
  have hm' : ∀ (d : Fin (r + 1 + (r' + 1))) (s : Fin n), s ∉ V →
      (d, s) ∉ (Finset.univ : Finset (Fin (r + 1 + (r' + 1)))) ×ˢ V := fun d s hs hh =>
    hs (Finset.mem_product.1 hh).2
  obtain ⟨u, hu⟩ : ∃ u : (Fin (r + 1 + (r' + 1)) → Reg n q) → PReg n q (r + 1 + (r' + 1)) 0 × α,
      ∀ z, u z = putCells (Finset.univ ×ˢ V) z x := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (Fin (r + 1 + (r' + 1)) → Reg n q) → PReg n q (r + 1 + (r' + 1)) 0 × α,
      ∀ z, v z = putCells (Finset.univ ×ˢ V) z y := ⟨_, fun _ => rfl⟩
  -- the values of the two configurations
  have put_ne : ∀ (w : PReg n q (r + 1 + (r' + 1)) 0 × α) (d : Fin (r + 1 + (r' + 1))) (_ : d ≠ k)
      (b : {s // s ∈ V} → Fin q) (z : Fin (r + 1 + (r' + 1)) → Reg n q),
      (putCells (Finset.univ ×ˢ V) (setK V k b z) w).1.1 d = (putCells (Finset.univ ×ˢ V) z w).1.1 d := by
    intro w d hd b z
    funext s
    rw [putCells_val, putCells_val, setK_of_ne hd]
  have put_eq : ∀ (w : PReg n q (r + 1 + (r' + 1)) 0 × α) (b : {s // s ∈ V} → Fin q)
      (z : Fin (r + 1 + (r' + 1)) → Reg n q) (s : Fin n) (hs : s ∈ V),
      (putCells (Finset.univ ×ˢ V) (setK V k b z) w).1.1 k s = b ⟨s, hs⟩ := by
    intro w b z s hs
    rw [putCells_mem _ _ (hm k s hs), setK_mem k b z hs]
  obtain ⟨R, hR⟩ : ∃ R : (Fin (r + 1 + (r' + 1)) → Reg n q) → PReg n q (r + 1) (r' + 1) × α, ∀ z, R z =
      ((fun a => (u z).1.1 (π (Fin.castAdd (r' + 1) a)), fun a => (v z).1.1 (Fin.natAdd (r + 1) a)), x.2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : (Fin (r + 1 + (r' + 1)) → Reg n q) → PReg n q (r + 1) (r' + 1) × α, ∀ z, C z =
      ((fun a => (v z).1.1 (Fin.castAdd (r' + 1) a), fun a => (u z).1.1 (π (Fin.natAdd (r + 1) a))), y.2) :=
    ⟨_, fun _ => rfl⟩
  have hentry : ∀ z, (permR n q α π * pT Y) (putCells (Finset.univ ×ˢ V) z x) (putCells (Finset.univ ×ˢ V) z y) =
      Y (R z) (C z) := by
    intro z
    rw [permR_mul_apply, hR, hC, hu, hv]
    rfl
  have hne1 : ∀ a : Fin (r + 1), a ≠ c → π (Fin.castAdd (r' + 1) a) ≠ k := by
    intro a ha e
    rw [hk, ← hc] at e
    have e' : a.val = c.val := congrArg (fun x : Fin (r + 1 + (r' + 1)) => x.val) (π.injective e)
    exact ha (Fin.ext e')
  have hne2 : ∀ a : Fin (r' + 1), a ≠ j → Fin.natAdd (r + 1) a ≠ k := by
    intro a ha e
    rw [hk] at e
    have e' : r + 1 + a.val = r + 1 + j.val := congrArg Fin.val e
    exact ha (Fin.ext (by omega))
  have hne3 : ∀ a : Fin (r + 1), Fin.castAdd (r' + 1) a ≠ k := by
    intro a e
    rw [hk] at e
    have e' : a.val = r + 1 + j.val := congrArg Fin.val e
    have := a.isLt
    omega
  have hne4 : ∀ a : Fin (r' + 1), π (Fin.natAdd (r + 1) a) ≠ k := by
    intro a e
    rw [hk, ← hc] at e
    have e' : r + 1 + a.val = c.val := congrArg Fin.val (π.injective e)
    have := c.isLt
    omega
  have hck : π (Fin.castAdd (r' + 1) c) = k := by rw [hc, hk]
  have hA : ∀ (b : {s // s ∈ V} → Fin q) (z), R (setK V k b z) = fillP V c j b (R z) := by
    intro b z
    rw [hR, hR, hu, hv, hu, hv]
    refine Prod.ext (Prod.ext (funext fun a => ?_) (funext fun a => ?_)) rfl
    · show (putCells (Finset.univ ×ˢ V) (setK V k b z) x).1.1 (π (Fin.castAdd (r' + 1) a)) =
        setK V c b (fun a => (putCells (Finset.univ ×ˢ V) z x).1.1 (π (Fin.castAdd (r' + 1) a))) a
      by_cases ha : a = c
      · subst ha
        funext s
        by_cases hs : s ∈ V
        · rw [hck]
          exact (put_eq x b z s hs).trans (setK_mem _ _ _ hs).symm
        · rw [setK_off _ _ _ _ hs]
          exact (putCells_notMem _ _ (hm' _ s hs)).trans (putCells_notMem _ _ (hm' _ s hs)).symm
      · rw [setK_of_ne ha]
        exact put_ne x _ (hne1 a ha) b z
    · show (putCells (Finset.univ ×ˢ V) (setK V k b z) y).1.1 (Fin.natAdd (r + 1) a) =
        setK V j b (fun a => (putCells (Finset.univ ×ˢ V) z y).1.1 (Fin.natAdd (r + 1) a)) a
      by_cases ha : a = j
      · subst ha
        funext s
        by_cases hs : s ∈ V
        · rw [← hk]
          exact (put_eq y b z s hs).trans (setK_mem _ _ _ hs).symm
        · rw [setK_off _ _ _ _ hs]
          exact (putCells_notMem _ _ (hm' _ s hs)).trans (putCells_notMem _ _ (hm' _ s hs)).symm
      · rw [setK_of_ne ha]
        exact put_ne y _ (hne2 a ha) b z
  have hB : ∀ (b : {s // s ∈ V} → Fin q) (z), C (setK V k b z) = C z := by
    intro b z
    rw [hC, hC, hu, hv, hu, hv]
    refine Prod.ext (Prod.ext (funext fun a => ?_) (funext fun a => ?_)) rfl
    · exact put_ne y _ (hne3 a) b z
    · exact put_ne x _ (hne4 a) b z
  have hpos : ((q ^ V.card : ℕ) : ℂ)⁻¹ ≠ 0 := by
    have hq0 : 0 < q ^ V.card := pow_pos (by omega) _
    exact inv_ne_zero (Nat.cast_ne_zero.2 hq0.ne')
  -- the sum over the values on `V` of the copy `k`
  have h1 : ∀ z, ∑ b : {s // s ∈ V} → Fin q, Y (R (setK V k b z)) (C (setK V k b z)) = 0 := by
    intro z
    have hw : ∀ s ∈ V, (R z).1.1 c s = (R z).1.2 j s := by
      intro s hs
      rw [hR, hu, hv]
      show (putCells (Finset.univ ×ˢ V) z x).1.1 (π (Fin.castAdd (r' + 1) c)) s =
        (putCells (Finset.univ ×ˢ V) z y).1.1 (Fin.natAdd (r + 1) j) s
      rw [putCells_mem _ _ (hm _ s hs), putCells_mem _ _ (hm _ s hs), hc]
    have h2 : (latPair α V c j * Y : SecOp n q (r + 1) (r' + 1) α) (R z) (C z) = 0 := by rw [h, Matrix.zero_apply]
    rw [Matrix.mul_apply, sum_latPair_mul hq V c j (fun w' => Y w' (C z)) hw] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hpos
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h3
    rw [hA, hB]
  have h2 : ∑ z, Y (R z) (C z) = 0 := by
    have hres : ∀ (b : {s // s ∈ V} → Fin q) (z : Fin (r + 1 + (r' + 1)) → Reg n q),
        (fun s : {s // s ∈ V} => setK V k b z k s.1) = b := fun b z => funext fun s => setK_mem k b z s.2
    have hfill : ∀ (b : {s // s ∈ V} → Fin q) (z : Fin (r + 1 + (r' + 1)) → Reg n q),
        setK V k (fun s : {s // s ∈ V} => z k s.1) (setK V k b z) = z := by
      intro b z
      funext d s
      by_cases hs : s ∈ V
      · by_cases hd : d = k
        · subst hd
          exact setK_mem _ _ _ hs
        · rw [setK_of_ne hd, setK_of_ne hd]
      · rw [setK_off _ _ _ _ hs, setK_off _ _ _ _ hs]
    have h3 := sum_sum_fill (fun (z : Fin (r + 1 + (r' + 1)) → Reg n q) (s : {s // s ∈ V}) => z k s.1)
      (fun b z => setK V k b z) hres hfill (fun z _ => Y (R z) (C z))
    have h4 : ∑ z, ∑ _b : {s // s ∈ V} → Fin q, Y (R z) (C z) = 0 :=
      h3.symm.trans (Finset.sum_eq_zero fun z _ => h1 z)
    have h5 : ∑ z, ∑ _b : {s // s ∈ V} → Fin q, Y (R z) (C z) =
        (Fintype.card ({s // s ∈ V} → Fin q) : ℂ) * ∑ z, Y (R z) (C z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h5] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 (card_region_pos hq V).ne')
  have h3 : ∑ z, (permR n q α π * pT Y) (putCells (Finset.univ ×ˢ V) z x) (putCells (Finset.univ ×ˢ V) z y) = 0 :=
    (Finset.sum_congr rfl fun z _ => hentry z).trans h2
  rw [Ops.depol_apply, h3, mul_zero, ite_self, Matrix.zero_apply]

/-- **Permutations that are not through see only the pair weights.** -/
theorem compNorm_pT_eq_zero (hq : 1 ≤ q) {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y)
    {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} (hπ : ¬ IsThrough (r + 1) (r' + 1) π) {B : Finset (Fin n)}
    (hB : (B.card : ℝ) ≤ x) : compNorm π B (pT Y) = 0 := by
  have hπ' : ¬ ∀ c : Fin (r + 1), (π (Fin.castAdd (r' + 1) c)).val < r + 1 := hπ
  obtain ⟨c, hc⟩ := not_forall.1 hπ'
  have hlt := (π (Fin.castAdd (r' + 1) c)).isLt
  have hcj : π (Fin.castAdd (r' + 1) c) =
      Fin.natAdd (r + 1) (⟨(π (Fin.castAdd (r' + 1) c)).val - (r + 1), by omega⟩ : Fin (r' + 1)) := by
    apply Fin.ext
    show (π (Fin.castAdd (r' + 1) c)).val = r + 1 + ((π (Fin.castAdd (r' + 1) c)).val - (r + 1))
    omega
  have h0 : depol Bᶜ (permR n q α π * pT Y) = 0 :=
    depol_permR_pT_eq_zero hq hcj (hY Bᶜ c _ (by rw [compl_compl]; exact hB))
  have h1 : siteComp B (permR n q α π * pT Y) = 0 := by
    rw [siteComp_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Finset.union_comm, ← depol_depol hq, h0, map_zero, smul_zero]
  have h2 : hsN (0 : SecOp n q (r + 1 + (r' + 1)) 0 α) = 0 := by
    unfold hsN
    rw [Matrix.mul_zero, trace_zero, Complex.zero_re]
  unfold compNorm
  rw [h1, hsNorm, h2, Real.sqrt_zero]

/-! ## Typical operators -/

theorem Typ.mono {x x' : ℝ} (h : x' ≤ x) {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y) : Typ x' Y :=
  fun V i j hV => hY V i j (hV.trans h)

theorem Typ.mul_right {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y) (Z : SecOp n q (r + 1) (r' + 1) α) :
    Typ x (Y * Z) := fun V i j hV => by rw [← Matrix.mul_assoc, hY V i j hV, Matrix.zero_mul]

omit [Fintype α] in
/-- The pair projections are the identity on the reference. -/
theorem latPair_eq_kron_unit (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α V i j =
      (Matrix.of fun x x' : PReg n q (r + 1) (r' + 1) => latPair Unit V i j (x, ()) (x', ())) ⊗ₖ
        (1 : Matrix α α ℂ) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [kroneckerMap_apply, of_apply, latPair_apply, latPair_apply, one_apply]
  by_cases hs : s = s'
  · simp [hs]
  · simp [hs]

/-- An operator on the reference keeps an operator typical. -/
theorem Typ.ref_mul (hq : 1 ≤ q) {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y) (g : Matrix α α ℂ) :
    Typ x (((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * Y) := by
  have _ := hq
  intro V i j hV
  have hcomm : latPair (q := q) α V i j *
      ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) =
      ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * latPair α V i j := by
    rw [latPair_eq_kron_unit, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hY V i j hV, Matrix.mul_zero]

omit [DecidableEq α] in
/-- An operator with Hilbert–Schmidt norm `0` vanishes. -/
theorem eq_zero_of_hsN {X : SecOp n q p p' α} (h : hsN X = 0) : X = 0 := by
  rw [hsN_eq_sum] at h
  have hnn : ∀ b a, 0 ≤ ‖X a b‖ ^ 2 := fun _ _ => sq_nonneg _
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun a _ => hnn b a).1 h b (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn b a).1 h1 a (Finset.mem_univ _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- The harmonic operators are the `0`-typical ones. -/
theorem typ_zero_of_harm (hq : 1 ≤ q) {Y : SecOp n q (r + 1) (r' + 1) α}
    (hY : harmProj n q (r + 1) (r' + 1) α * Y = Y) : Typ 0 Y := by
  intro V i j hV
  have hV0 : (Vᶜ).card = 0 := Nat.le_zero.1 (by exact_mod_cast hV)
  have hVu : V = Finset.univ := by
    rw [← compl_compl V, Finset.card_eq_zero.1 hV0, Finset.compl_empty]
  have hY' : (1 - pairProj (n := n) (q := q) r r' α) * Y = Y := hY
  have h1 : (globalPair α i j * (Y * Yᴴ)).trace.re = 0 :=
    globalPair_weight_eq_zero (posSemidef_self_mul_conjTranspose Y) (by rw [← Matrix.mul_assoc, hY']) i j
  rw [← SweepColour.latPair_univ] at h1
  have h2 : (latPair α Finset.univ i j * Y)ᴴ * (latPair α Finset.univ i j * Y) =
      Yᴴ * (latPair α Finset.univ i j * Y) := by
    rw [conjTranspose_mul, conjTranspose_latPair, Matrix.mul_assoc, ← Matrix.mul_assoc (latPair α Finset.univ i j),
      latPair_mul_self α hq]
  have h3 : hsN (latPair α Finset.univ i j * Y) = 0 := by
    unfold hsN
    rw [h2, Matrix.trace_mul_comm, Matrix.mul_assoc]
    exact h1
  rw [hVu]
  exact eq_zero_of_hsN h3

theorem harm_of_typ (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y) :
    (1 - pairProj (n := n) (q := q) r r' α) * Y = Y := by
  have _ := hq
  have h : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)), globalPair (n := n) (q := q) α i j * Y = 0 := by
    intro i j
    rw [← SweepColour.latPair_univ]
    refine hY Finset.univ i j ?_
    rw [Finset.compl_univ, Finset.card_empty, Nat.cast_zero]
    exact hx
  rw [Matrix.sub_mul, Matrix.one_mul, SweepColour.pairProj_mul_eq_zero h, sub_zero]

/-! ## Relabelling the sites -/

/-- The relabelling of the sites, on configurations. -/
def siteEquiv (n q p p' : ℕ) (α : Type) (ν : Equiv.Perm (Fin n)) : (PReg n q p p' × α) ≃ (PReg n q p p' × α) where
  toFun x := ((fun c i => x.1.1 c (ν i), fun c i => x.1.2 c (ν i)), x.2)
  invFun x := ((fun c i => x.1.1 c (ν.symm i), fun c i => x.1.2 c (ν.symm i)), x.2)
  left_inv x := Prod.ext (Prod.ext (funext fun c => funext fun i => congrArg (x.1.1 c) (ν.apply_symm_apply i))
    (funext fun c => funext fun i => congrArg (x.1.2 c) (ν.apply_symm_apply i))) rfl
  right_inv x := Prod.ext (Prod.ext (funext fun c => funext fun i => congrArg (x.1.1 c) (ν.symm_apply_apply i))
    (funext fun c => funext fun i => congrArg (x.1.2 c) (ν.symm_apply_apply i))) rfl

omit [Fintype α] [DecidableEq α] in
theorem siteShift_eq (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    siteShift ν X = X.submatrix (siteEquiv n q p p' α ν) (siteEquiv n q p p' α ν) := rfl

omit [Fintype α] [DecidableEq α] in
theorem siteShift_apply (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) (x y : PReg n q p p' × α) :
    siteShift ν X x y = X (siteEquiv n q p p' α ν x) (siteEquiv n q p p' α ν y) := rfl

omit [DecidableEq α] in
theorem siteShift_mul (ν : Equiv.Perm (Fin n)) (X Y : SecOp n q p p' α) :
    siteShift ν (X * Y) = siteShift ν X * siteShift ν Y :=
  (submatrix_mul_equiv X Y (siteEquiv n q p p' α ν) (siteEquiv n q p p' α ν) (siteEquiv n q p p' α ν)).symm

omit [DecidableEq α] in
theorem trace_siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) : (siteShift ν X).trace = X.trace :=
  Rqc.trace_submatrix_equiv X (siteEquiv n q p p' α ν)

omit [Fintype α] [DecidableEq α] in
theorem siteShift_conjTranspose (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    siteShift ν Xᴴ = (siteShift ν X)ᴴ := rfl

omit [Fintype α] [DecidableEq α] in
theorem siteShift_zero (ν : Equiv.Perm (Fin n)) : siteShift ν (0 : SecOp n q p p' α) = 0 := rfl

omit [Fintype α] [DecidableEq α] in
theorem siteShift_sum {ι : Type*} (ν : Equiv.Perm (Fin n)) (s : Finset ι) (f : ι → SecOp n q p p' α) :
    siteShift ν (∑ a ∈ s, f a) = ∑ a ∈ s, siteShift ν (f a) := by
  ext x y
  rw [siteShift_apply, Matrix.sum_apply, Matrix.sum_apply]
  rfl

theorem embedGate_shift (ν : Equiv.Perm (Fin n)) (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (a b : Reg n q) : embedGate e u (fun k => a (ν k)) (fun k => b (ν k)) = embedGate (posEdge ν e) u a b := by
  show (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a (ν k) = b (ν k) then
      u (a (ν e.1.1), a (ν e.1.2)) (b (ν e.1.1), b (ν e.1.2)) else 0) =
    if ∀ k, k ≠ ν e.1.1 → k ≠ ν e.1.2 → a k = b k then
      u (a (ν e.1.1), a (ν e.1.2)) (b (ν e.1.1), b (ν e.1.2)) else 0
  refine if_congr ⟨fun h k h1 h2 => ?_, fun h k h1 h2 => ?_⟩ rfl rfl
  · have h3 := h (ν.symm k) (fun h' => h1 (by rw [← h', ν.apply_symm_apply])) fun h' =>
      h2 (by rw [← h', ν.apply_symm_apply])
    rwa [ν.apply_symm_apply] at h3
  · exact h (ν k) (fun h' => h1 (ν.injective h')) fun h' => h2 (ν.injective h')

omit [Fintype α] in
theorem siteShift_parRep (ν : Equiv.Perm (Fin n)) (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    siteShift ν (parRep p p' (embedGate e u) ⊗ₖ (1 : Matrix α α ℂ)) =
      parRep p p' (embedGate (posEdge ν e) u) ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨x, s⟩ ⟨y, t⟩
  show ((∏ i, embedGate e u (fun k => x.1 i (ν k)) (fun k => y.1 i (ν k))) *
      ∏ j, star (embedGate e u (fun k => x.2 j (ν k)) (fun k => y.2 j (ν k)))) * (1 : Matrix α α ℂ) s t =
    ((∏ i, embedGate (posEdge ν e) u (x.1 i) (y.1 i)) * ∏ j, star (embedGate (posEdge ν e) u (x.2 j) (y.2 j))) *
      (1 : Matrix α α ℂ) s t
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ => embedGate_shift ν e u (x.1 i) (y.1 i))
    (Finset.prod_congr rfl fun j _ => congrArg star (embedGate_shift ν e u (x.2 j) (y.2 j)))) rfl

theorem siteShift_gateCE (ν : Equiv.Perm (Fin n)) (e : Edge n) (X : SecOp n q p p' α) :
    siteShift ν (gateCE p p' α e X) = gateCE p p' α (posEdge ν e) (siteShift ν X) := by
  ext x y
  rw [siteShift_apply, gateCE_entry, gateCE_entry]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have h : siteShift ν ((parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ)) * X *
        (parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) =
      (parRep p p' (embedGate (posEdge ν e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) *
        siteShift ν X *
        (parRep p p' (embedGate (posEdge ν e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
          (1 : Matrix α α ℂ))ᴴ := by
    rw [siteShift_mul, siteShift_mul, siteShift_conjTranspose, siteShift_parRep]
  exact congrFun (congrFun h x) y

theorem siteShift_chanList (ν : Equiv.Perm (Fin n)) (l : List (Edge n)) (X : SecOp n q p p' α) :
    siteShift ν (chanList p p' α l X) = chanList p p' α (l.map (posEdge ν)) (siteShift ν X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, chanList_cons, chanList_cons, ih, siteShift_gateCE]

theorem matchLayer_mul (ν σ : Equiv.Perm (Fin n)) : matchLayer (ν * σ) = (matchLayer σ).map (posEdge ν) := by
  unfold matchLayer
  rw [List.map_map]
  exact List.map_congr_left fun i _ => rfl

theorem layerAvg_siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    layerAvg p p' α (siteShift ν X) = siteShift ν (layerAvg p p' α X) := by
  have h1 : siteShift ν (layerAvg p p' α X) = (n.factorial : ℂ)⁻¹ •
      siteShift ν (∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer σ) X) := rfl
  have h2 : siteShift ν (∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer σ) X) =
      ∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer (ν * σ)) (siteShift ν X) := by
    rw [siteShift_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [siteShift_chanList, matchLayer_mul]
  have h3 : ∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer (ν * σ)) (siteShift ν X) =
      ∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer σ) (siteShift ν X) :=
    Equiv.sum_comp (Equiv.mulLeft ν) fun σ => chanList p p' α (matchLayer σ) (siteShift ν X)
  rw [h1, h2, h3]
  rfl

theorem matchOut_siteShift (ν : Equiv.Perm (Fin n)) (T : ℕ) (X : SecOp n q p p' α) :
    matchOut p p' α n T (siteShift ν X) = siteShift ν (matchOut p p' α n T X) := by
  induction T with
  | zero => rw [matchOut_zero, matchOut_zero]
  | succ T ih => rw [matchOut_succ, matchOut_succ, ih, layerAvg_siteShift]

/-! ### Conditions on the sites of a set, after relabelling -/

theorem forall_map_iff (ν : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) :
    (∀ t ∈ S, P (ν t)) ↔ ∀ t ∈ S.map ν.toEmbedding, P t := by
  constructor
  · intro h t ht
    have h1 := h (ν.symm t) (Finset.mem_map_equiv.1 ht)
    rwa [ν.apply_symm_apply] at h1
  · intro h t ht
    exact h (ν t) (Finset.mem_map_equiv.2 (by rw [ν.symm_apply_apply]; exact ht))

theorem forall_not_map_iff (ν : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) :
    (∀ t, t ∉ S → P (ν t)) ↔ ∀ t, t ∉ S.map ν.toEmbedding → P t := by
  constructor
  · intro h t ht
    have h1 := h (ν.symm t) fun hs => ht (Finset.mem_map_equiv.2 hs)
    rwa [ν.apply_symm_apply] at h1
  · intro h t ht
    refine h (ν t) fun hs => ht ?_
    have h1 := Finset.mem_map_equiv.1 hs
    rwa [ν.symm_apply_apply] at h1

theorem removeNth_shift_iff {m : ℕ} (ν : Equiv.Perm (Fin n)) (i : Fin (m + 1)) (a b : Fin (m + 1) → Reg n q) :
    Fin.removeNth i ((fun c k => a c (ν k)) : Fin (m + 1) → Reg n q) =
        Fin.removeNth i ((fun c k => b c (ν k)) : Fin (m + 1) → Reg n q) ↔
      Fin.removeNth i a = Fin.removeNth i b := by
  constructor
  · intro h
    funext c k
    have h1 : a (i.succAbove c) (ν (ν.symm k)) = b (i.succAbove c) (ν (ν.symm k)) :=
      congrFun (congrFun h c) (ν.symm k)
    rw [ν.apply_symm_apply] at h1
    exact h1
  · intro h
    funext c k
    exact congrFun (congrFun h c) (ν k)

omit [Fintype α] in
theorem siteShift_latPair (ν : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    siteShift ν (latPair (q := q) α S i j) = latPair α (S.map ν.toEmbedding) i j := by
  have hcard : (Fintype.card ({t // t ∈ S} → Fin q) : ℂ) =
      (Fintype.card ({t // t ∈ S.map ν.toEmbedding} → Fin q) : ℂ) := by
    rw [card_region, card_region, Finset.card_map]
  ext ⟨x, s⟩ ⟨x', s'⟩
  have h1 : siteShift ν (latPair (q := q) α S i j) (x, s) (x', s') =
      latPair α S i j ((fun c k => x.1 c (ν k), fun c k => x.2 c (ν k)), s)
        ((fun c k => x'.1 c (ν k), fun c k => x'.2 c (ν k)), s') := rfl
  rw [h1, latPair_apply, latPair_apply, hcard]
  exact if_congr (and_congr
    (and_congr (forall_map_iff ν S fun t => x.1 i t = x.2 j t) (forall_map_iff ν S fun t => x'.1 i t = x'.2 j t))
    (and_congr (and_congr (forall_not_map_iff ν S fun t => x.1 i t = x'.1 i t)
      (forall_not_map_iff ν S fun t => x.2 j t = x'.2 j t))
      (and_congr (and_congr (removeNth_shift_iff ν i x.1 x'.1) (removeNth_shift_iff ν j x.2 x'.2)) Iff.rfl))) rfl rfl

theorem map_symm_map (ν : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    (V.map ν.symm.toEmbedding).map ν.toEmbedding = V := by
  ext t
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, ν.apply_symm_apply]

theorem typ_siteShift {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Typ x Y) (ν : Equiv.Perm (Fin n)) :
    Typ x (siteShift ν Y) := by
  intro V i j hV
  have hcard : (((V.map ν.symm.toEmbedding)ᶜ).card : ℝ) ≤ x := by
    rw [Finset.card_compl, Finset.card_map, ← Finset.card_compl]
    exact hV
  have h : latPair α V i j = siteShift ν (latPair (q := q) α (V.map ν.symm.toEmbedding) i j) := by
    rw [siteShift_latPair, map_symm_map]
  rw [h, ← siteShift_mul, hY _ i j hcard, siteShift_zero]

omit [Fintype α] [DecidableEq α] in
theorem agreeOffP_siteEquiv (ν : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (z w : PReg n q p p' × α) :
    AgreeOffP p p' α W (siteEquiv n q p p' α ν z) (siteEquiv n q p p' α ν w) ↔
      AgreeOffP p p' α (W.map ν.toEmbedding) z w :=
  and_congr (forall_congr' fun i => forall_not_map_iff ν W fun k => z.1.1 i k = w.1.1 i k)
    (and_congr (forall_congr' fun j => forall_not_map_iff ν W fun k => z.1.2 j k = w.1.2 j k) Iff.rfl)

omit [Fintype α] [DecidableEq α] in
theorem agreeOnP_siteEquiv (ν : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (z w : PReg n q p p' × α) :
    AgreeOnP p p' α W (siteEquiv n q p p' α ν z) (siteEquiv n q p p' α ν w) ↔
      AgreeOnP p p' α (W.map ν.toEmbedding) z w :=
  and_congr (forall_congr' fun i => forall_map_iff ν W fun k => z.1.1 i k = w.1.1 i k)
    (forall_congr' fun j => forall_map_iff ν W fun k => z.1.2 j k = w.1.2 j k)

omit [Fintype α] [DecidableEq α] in
theorem actsOn_siteShift {W : Finset (Fin n)} {X : SecOp n q p p' α} (hX : ActsOn p p' α W X) (ν : Equiv.Perm (Fin n)) :
    ActsOn p p' α (W.map ν.toEmbedding) (siteShift ν X) where
  supp z w h := (agreeOffP_siteEquiv ν W z w).1 (hX.supp _ _ h)
  dep z w z₁ w₁ h1 h2 h3 h4 := hX.dep _ _ _ _ ((agreeOffP_siteEquiv ν W z w).2 h1)
    ((agreeOffP_siteEquiv ν W z₁ w₁).2 h2) ((agreeOnP_siteEquiv ν W z z₁).2 h3) ((agreeOnP_siteEquiv ν W w w₁).2 h4)

end StrongKDesign.MatchAdd

end
