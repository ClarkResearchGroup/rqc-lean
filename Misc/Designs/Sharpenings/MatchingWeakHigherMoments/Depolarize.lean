import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import RqcLean.Entropy.DPI

/-!
# Depolarizing sites

Operators on `t` copies of a register of `n` sites and a reference `α`. A *cell* `(c, i)` is the site `i` of the copy `c`.

## Main definitions

* `depolC C X`: the cells of `C` are replaced by the maximally mixed state; `depol V` does this for all copies of the
  sites of `V`. It is the average over independent unitaries on the cells.
* `permR π`: the permutation `π` of the copies, on all sites.

## Main results

* `isCondExp_depolC`, `depolC_depolC`, and the rules for gates and region twirls;
* `posSemidef_pull`, `posSemidef_pull_sub`: positive matrices built from a positive matrix by moving basis vectors;
* `posSemidef_index_depol`: `ρ ≤ q^(2t) depol {i} ρ`;
* `vnEntropy_depol_swap`: after a gate on `(i, j)` the two sites have the same entropies.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

variable {n q t : ℕ} {α : Type*}

/-! ## Definitions -/

/-- The configuration `x` with the values of `z` on the cells of `C`. -/
def putCells (C : Finset (Fin t × Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × α) : PReg n q t 0 × α :=
  ((fun c i => if (c, i) ∈ C then z c i else x.1.1 c i, x.1.2), x.2)

/-- `x` and `y` agree on the cells of `C`. -/
def AgreeCells (C : Finset (Fin t × Fin n)) (x y : PReg n q t 0 × α) : Prop :=
  ∀ p ∈ C, x.1.1 p.1 p.2 = y.1.1 p.1 p.2

instance (C : Finset (Fin t × Fin n)) (x y : PReg n q t 0 × α) : Decidable (AgreeCells C x y) := by
  unfold AgreeCells
  infer_instance

/-- The cells of `C` are replaced by the maximally mixed state. -/
def depolC (C : Finset (Fin t × Fin n)) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ where
  toFun X := Matrix.of fun x y => if AgreeCells C x y then
    ((q : ℂ) ^ (n * t))⁻¹ * ∑ z : Fin t → Reg n q, X (putCells C z x) (putCells C z y) else 0
  map_add' X Y := by
    ext x y
    by_cases h : AgreeCells C x y
    · simp only [Matrix.of_apply, Matrix.add_apply, h, ite_true, Finset.sum_add_distrib, mul_add]
    · simp only [Matrix.of_apply, Matrix.add_apply, h, ite_false, add_zero]
  map_smul' a X := by
    ext x y
    by_cases h : AgreeCells C x y
    · simp only [Matrix.of_apply, Matrix.smul_apply, h, ite_true, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
      ring
    · simp only [Matrix.of_apply, Matrix.smul_apply, h, ite_false, smul_eq_mul, mul_zero, RingHom.id_apply]

/-- All copies of the sites of `V` are replaced by the maximally mixed state. -/
def depol (V : Finset (Fin n)) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  depolC (Finset.univ ×ˢ V)

/-- The permutation `π` of the copies: the entry at `x, y` is `1` if `y = x ∘ π`. -/
def permR (n q : ℕ) (α : Type*) [DecidableEq α] (π : Equiv.Perm (Fin t)) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  Matrix.of fun x y => if y = ((fun c => x.1.1 (π c), x.1.2), x.2) then 1 else 0

/-! ## Configurations -/

theorem cfg_ext {x y : PReg n q t 0 × α} (h : ∀ c i, x.1.1 c i = y.1.1 c i) (h2 : x.2 = y.2) : x = y :=
  Prod.ext (Prod.ext (funext fun c => funext fun i => h c i) (Subsingleton.elim _ _)) h2

theorem putCells_val (C : Finset (Fin t × Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × α) (c : Fin t) (i : Fin n) :
    (putCells C z x).1.1 c i = if (c, i) ∈ C then z c i else x.1.1 c i := rfl

theorem putCells_mem {C : Finset (Fin t × Fin n)} (z : Fin t → Reg n q) (x : PReg n q t 0 × α) {c : Fin t} {i : Fin n}
    (h : (c, i) ∈ C) : (putCells C z x).1.1 c i = z c i := by
  rw [putCells_val, ite_eq_left h]

theorem putCells_notMem {C : Finset (Fin t × Fin n)} (z : Fin t → Reg n q) (x : PReg n q t 0 × α) {c : Fin t}
    {i : Fin n} (h : (c, i) ∉ C) : (putCells C z x).1.1 c i = x.1.1 c i := by
  rw [putCells_val, ite_eq_right h]

/-- Agreement on `C`, cell by cell. -/
theorem agreeCells_iff {C : Finset (Fin t × Fin n)} {x y : PReg n q t 0 × α} :
    AgreeCells C x y ↔ ∀ c i, (c, i) ∈ C → x.1.1 c i = y.1.1 c i :=
  ⟨fun h c i hc => h (c, i) hc, fun h p hp => h p.1 p.2 hp⟩

theorem agreeCells_symm {C : Finset (Fin t × Fin n)} {x y : PReg n q t 0 × α} (h : AgreeCells C x y) :
    AgreeCells C y x := fun p hp => (h p hp).symm

theorem agreeCells_trans {C : Finset (Fin t × Fin n)} {x y w : PReg n q t 0 × α} (h : AgreeCells C x y)
    (h' : AgreeCells C y w) : AgreeCells C x w := fun p hp => (h p hp).trans (h' p hp)

theorem agreeCells_put (C : Finset (Fin t × Fin n)) (z : Fin t → Reg n q) (x y : PReg n q t 0 × α) :
    AgreeCells C (putCells C z x) (putCells C z y) :=
  agreeCells_iff.2 fun c i hc => by rw [putCells_mem z x hc, putCells_mem z y hc]

/-- Values on `C` that are already there change nothing. -/
theorem putCells_eq_self {C : Finset (Fin t × Fin n)} {z : Fin t → Reg n q} {y : PReg n q t 0 × α}
    (h : ∀ c i, (c, i) ∈ C → z c i = y.1.1 c i) : putCells C z y = y := by
  refine cfg_ext (fun c i => ?_) rfl
  by_cases hc : (c, i) ∈ C
  · rw [putCells_mem z y hc, h c i hc]
  · rw [putCells_notMem z y hc]

theorem putCells_putCells (C : Finset (Fin t × Fin n)) (z z' : Fin t → Reg n q) (x : PReg n q t 0 × α) :
    putCells C z (putCells C z' x) = putCells C z x := by
  refine cfg_ext (fun c i => ?_) rfl
  by_cases hc : (c, i) ∈ C
  · rw [putCells_mem _ _ hc, putCells_mem _ _ hc]
  · rw [putCells_notMem _ _ hc, putCells_notMem _ _ hc, putCells_notMem _ _ hc]

theorem putCells_restore {C : Finset (Fin t × Fin n)} (z : Fin t → Reg n q) {x y : PReg n q t 0 × α}
    (h : AgreeCells C x y) : putCells C x.1.1 (putCells C z y) = y := by
  rw [putCells_putCells]
  exact putCells_eq_self (agreeCells_iff.1 h)

theorem putCells_injOn {C : Finset (Fin t × Fin n)} {z : Fin t → Reg n q} {x y : PReg n q t 0 × α}
    (h : AgreeCells C x y) (e : putCells C z x = putCells C z y) : x = y :=
  (putCells_restore z (C := C) (x := x) (y := x) fun _ _ => rfl).symm.trans
    ((congrArg (putCells C x.1.1) e).trans (putCells_restore z h))

/-! ## Sums over the values of the cells -/

/-- The family with the values of `a` on the cells of `C` and those of `b` elsewhere. -/
def mixCells (C : Finset (Fin t × Fin n)) (a b : Fin t → Reg n q) : Fin t → Reg n q :=
  fun c i => if (c, i) ∈ C then a c i else b c i

theorem mixCells_val (C : Finset (Fin t × Fin n)) (a b : Fin t → Reg n q) (c : Fin t) (i : Fin n) :
    mixCells C a b c i = if (c, i) ∈ C then a c i else b c i := rfl

theorem mixCells_mem {C : Finset (Fin t × Fin n)} (a b : Fin t → Reg n q) {c : Fin t} {i : Fin n} (h : (c, i) ∈ C) :
    mixCells C a b c i = a c i := by
  rw [mixCells_val, ite_eq_left h]

theorem mixCells_notMem {C : Finset (Fin t × Fin n)} (a b : Fin t → Reg n q) {c : Fin t} {i : Fin n}
    (h : (c, i) ∉ C) : mixCells C a b c i = b c i := by
  rw [mixCells_val, ite_eq_right h]

theorem mixCells_mixCells (C : Finset (Fin t × Fin n)) (a b : Fin t → Reg n q) :
    mixCells C (mixCells C a b) (mixCells C b a) = a := by
  funext c i
  by_cases h : (c, i) ∈ C
  · rw [mixCells_mem _ _ h, mixCells_mem _ _ h]
  · rw [mixCells_notMem _ _ h, mixCells_notMem _ _ h]

theorem card_cells (n q t : ℕ) : Fintype.card (Fin t → Reg n q) = q ^ (n * t) := by
  have h : Fintype.card (Reg n q) = q ^ n := by simp [Reg]
  rw [Fintype.card_fun, h, Fintype.card_fin, ← pow_mul]

theorem cells_ne_zero_of_le (hq : 1 ≤ q) (n t : ℕ) : (q : ℂ) ^ (n * t) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))

theorem inv_mul_eq_inv_mul_of {A B x y : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (h : A * x = B * y) : B⁻¹ * x = A⁻¹ * y := by
  have h1 : A⁻¹ * (B⁻¹ * (A * x)) = B⁻¹ * x := by rw [mul_left_comm B⁻¹ A x, inv_mul_cancel_left₀ hA]
  rw [← h1, h, inv_mul_cancel_left₀ hB]

/-- A sum over a family and new values, after the old and the new values are exchanged. -/
theorem sum_sum_fill {Z K M : Type*} [Fintype Z] [Fintype K] [AddCommMonoid M] (res : Z → K) (fill : K → Z → Z)
    (h1 : ∀ v z, res (fill v z) = v) (h2 : ∀ v z, fill (res z) (fill v z) = z) (G : Z → K → M) :
    ∑ z, ∑ v, G (fill v z) (res z) = ∑ z, ∑ v, G z v := by
  have hinv : Function.Involutive fun p : Z × K => (fill p.2 p.1, res p.1) := fun p => Prod.ext (h2 p.2 p.1) (h1 p.2 p.1)
  have e1 : ∑ p : Z × K, G (fill p.2 p.1) (res p.1) = ∑ p : Z × K, G p.1 p.2 :=
    Equiv.sum_comp (hinv.toPerm _) fun p : Z × K => G p.1 p.2
  have e2 : ∑ p : Z × K, G (fill p.2 p.1) (res p.1) = ∑ z, ∑ v, G (fill v z) (res z) := Fintype.sum_prod_type _
  have e3 : ∑ p : Z × K, G p.1 p.2 = ∑ z, ∑ v, G z v := Fintype.sum_prod_type _
  rw [← e2, e1, e3]

/-- The average over a family of a function of its restriction. -/
theorem card_mul_sum_res {Z K : Type*} [Fintype Z] [Fintype K] (res : Z → K) (fill : K → Z → Z)
    (h1 : ∀ v z, res (fill v z) = v) (h2 : ∀ v z, fill (res z) (fill v z) = z) (F : K → ℂ) :
    (Fintype.card K : ℂ) * ∑ z, F (res z) = (Fintype.card Z : ℂ) * ∑ v, F v := by
  have h := sum_sum_fill res fill h1 h2 fun _ v => F v
  have e1 : ∑ z : Z, ∑ _v : K, F (res z) = (Fintype.card K : ℂ) * ∑ z, F (res z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : ∑ _z : Z, ∑ v : K, F v = (Fintype.card Z : ℂ) * ∑ v, F v := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← e1, ← e2]
  exact h

theorem sum_sum_mixCells (C : Finset (Fin t × Fin n)) (F : (Fin t → Reg n q) → ℂ) :
    ∑ z, ∑ z', F (mixCells C z' z) = (q : ℂ) ^ (n * t) * ∑ w, F w := by
  have hinv : Function.Involutive fun p : (Fin t → Reg n q) × (Fin t → Reg n q) =>
      (mixCells C p.2 p.1, mixCells C p.1 p.2) := fun p =>
    Prod.ext (mixCells_mixCells C p.1 p.2) (mixCells_mixCells C p.2 p.1)
  have h1 : ∑ p : (Fin t → Reg n q) × (Fin t → Reg n q), F (mixCells C p.2 p.1) =
      ∑ p : (Fin t → Reg n q) × (Fin t → Reg n q), F p.1 :=
    Equiv.sum_comp (hinv.toPerm _) fun p : (Fin t → Reg n q) × (Fin t → Reg n q) => F p.1
  have h2 : ∑ p : (Fin t → Reg n q) × (Fin t → Reg n q), F (mixCells C p.2 p.1) =
      ∑ z, ∑ z', F (mixCells C z' z) := Fintype.sum_prod_type _
  have h3 : ∑ p : (Fin t → Reg n q) × (Fin t → Reg n q), F p.1 =
      ∑ z : Fin t → Reg n q, ∑ _z' : Fin t → Reg n q, F z := Fintype.sum_prod_type _
  rw [← h2, h1, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_const, Finset.card_univ, card_cells, nsmul_eq_mul, Nat.cast_pow]

theorem sum_sum_putCells [Fintype α] (C : Finset (Fin t × Fin n)) (F : PReg n q t 0 × α → ℂ) :
    ∑ x, ∑ z, F (putCells C z x) = (q : ℂ) ^ (n * t) * ∑ x, F x := by
  have e1 : ∀ G : PReg n q t 0 × α → ℂ, ∑ x, G x =
      ∑ b : Fin 0 → Reg n q, ∑ s : α, ∑ a : Fin t → Reg n q, G ((a, b), s) := by
    intro G
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [e1 fun x => ∑ z, F (putCells C z x), e1 F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact sum_sum_mixCells C fun a => F ((a, b), s)

/-- A sum over the configurations with the values of `z` on `C`, as a sum over those that agree with `x` on `C`. -/
theorem sum_agree_put [Fintype α] (C : Finset (Fin t × Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × α)
    (g : PReg n q t 0 × α → ℂ) (hg : ∀ w, ¬ AgreeCells C (putCells C z x) w → g w = 0) :
    ∑ w, g w = ∑ v, if AgreeCells C x v then g (putCells C z v) else 0 := by
  have h1 : ∑ w, g w = ∑ w ∈ Finset.univ.filter (fun w => AgreeCells C (putCells C z x) w), g w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : AgreeCells C (putCells C z x) w
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hg w h]
  have h2 : (∑ v, if AgreeCells C x v then g (putCells C z v) else 0) =
      ∑ v ∈ Finset.univ.filter (fun v => AgreeCells C x v), g (putCells C z v) := (Finset.sum_filter _ _).symm
  have h3 : ∀ w, AgreeCells C (putCells C z x) w → putCells C z (putCells C x.1.1 w) = w := by
    intro w hw
    rw [putCells_putCells]
    refine putCells_eq_self fun c i hc => ?_
    rw [← agreeCells_iff.1 hw c i hc, putCells_mem z x hc]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun w => putCells C x.1.1 w) (fun v => putCells C z v) ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, agreeCells_iff.2 fun c i hc => (putCells_mem x.1.1 w hc).symm⟩
  · intro v _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, agreeCells_put C z x v⟩
  · intro w hw
    exact h3 w (Finset.mem_filter.1 hw).2
  · intro v hv
    exact putCells_restore z (Finset.mem_filter.1 hv).2
  · intro w hw
    exact congrArg g (h3 w (Finset.mem_filter.1 hw).2).symm

/-! ## Entries of `depolC`, and matrices that are the identity on some cells -/

theorem depolC_apply (C : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (x y : PReg n q t 0 × α) : depolC C X x y = if AgreeCells C x y then
      ((q : ℂ) ^ (n * t))⁻¹ * ∑ z : Fin t → Reg n q, X (putCells C z x) (putCells C z y) else 0 := rfl

theorem depolC_of_agree {C : Finset (Fin t × Fin n)} (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    {x y : PReg n q t 0 × α} (h : AgreeCells C x y) : depolC C X x y =
      ((q : ℂ) ^ (n * t))⁻¹ * ∑ z : Fin t → Reg n q, X (putCells C z x) (putCells C z y) := by
  rw [depolC_apply, ite_eq_left h]

theorem depolC_of_not {C : Finset (Fin t × Fin n)} (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    {x y : PReg n q t 0 × α} (h : ¬ AgreeCells C x y) : depolC C X x y = 0 := by
  rw [depolC_apply, ite_eq_right h]

/-- `X` is the identity on the cells of `C`. -/
def IdOn (C : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  (∀ x y, ¬ AgreeCells C x y → X x y = 0) ∧
    ∀ z x y, AgreeCells C x y → X (putCells C z x) (putCells C z y) = X x y

theorem idOn_depolC (C : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    IdOn C (depolC C X) := by
  refine ⟨fun x y h => depolC_of_not X h, fun z x y h => ?_⟩
  rw [depolC_of_agree X (agreeCells_put C z x y), depolC_of_agree X h]
  simp only [putCells_putCells]

theorem IdOn.depolC_eq (hq : 1 ≤ q) {C : Finset (Fin t × Fin n)} {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : IdOn C X) : depolC C X = X := by
  ext x y
  by_cases hxy : AgreeCells C x y
  · rw [depolC_of_agree X hxy, Finset.sum_congr rfl fun z _ => h.2 z x y hxy, Finset.sum_const, Finset.card_univ,
      card_cells, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (cells_ne_zero_of_le hq n t)]
  · rw [depolC_of_not X hxy, h.1 x y hxy]

theorem idOn_one [DecidableEq α] (C : Finset (Fin t × Fin n)) :
    IdOn C (1 : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) := by
  refine ⟨fun x y h => Matrix.one_apply_ne fun e => h (by rw [e]; exact fun _ _ => rfl), fun z x y h => ?_⟩
  by_cases e : x = y
  · rw [e, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne fun e' => e (putCells_injOn h e')]

/-- `depolC C` is a left module map over the matrices that are the identity on `C`. -/
theorem IdOn.depolC_mul [Fintype α] {C : Finset (Fin t × Fin n)}
    {A : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hA : IdOn C A)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : depolC C (A * X) = A * depolC C X := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : AgreeCells C x y
  · have h1 : ∀ z, (A * X) (putCells C z x) (putCells C z y) =
        ∑ v, if AgreeCells C x v then A x v * X (putCells C z v) (putCells C z y) else 0 := by
      intro z
      have h0 : ∀ w, ¬ AgreeCells C (putCells C z x) w → A (putCells C z x) w * X w (putCells C z y) = 0 := by
        intro w hw
        rw [hA.1 _ _ hw, zero_mul]
      rw [Matrix.mul_apply]
      refine (sum_agree_put C z x (fun w => A (putCells C z x) w * X w (putCells C z y)) h0).trans ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : AgreeCells C x v
      · refine (ite_eq_left hv).trans (Eq.trans ?_ (ite_eq_left hv).symm)
        exact congrArg (fun a => a * X (putCells C z v) (putCells C z y)) (hA.2 z x v hv)
      · exact (ite_eq_right hv).trans (ite_eq_right hv).symm
    rw [depolC_of_agree _ hxy, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : AgreeCells C x v
    · have h2 : ∀ z : Fin t → Reg n q, (if AgreeCells C x v then A x v * X (putCells C z v) (putCells C z y) else 0) =
          A x v * X (putCells C z v) (putCells C z y) := fun z => ite_eq_left hv
      rw [Finset.sum_congr rfl fun z _ => h2 z, ← Finset.mul_sum,
        depolC_of_agree X (agreeCells_trans (agreeCells_symm hv) hxy)]
      ring
    · have h2 : ∀ z : Fin t → Reg n q, (if AgreeCells C x v then A x v * X (putCells C z v) (putCells C z y) else 0) =
          0 := fun z => ite_eq_right hv
      rw [Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const_zero, mul_zero, hA.1 x v hv, zero_mul]
  · rw [depolC_of_not _ hxy]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    by_cases hv : AgreeCells C x v
    · rw [depolC_of_not X fun h => hxy (agreeCells_trans hv h), mul_zero]
    · rw [hA.1 x v hv, zero_mul]

theorem depolC_conjTranspose (C : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depolC C Xᴴ = (depolC C X)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases h : AgreeCells C x y
  · have hs : star ((q : ℂ) ^ (n * t))⁻¹ = ((q : ℂ) ^ (n * t))⁻¹ := by simp
    rw [depolC_of_agree _ h, depolC_of_agree _ (agreeCells_symm h), star_mul', hs, star_sum]
    simp only [Matrix.conjTranspose_apply]
  · rw [depolC_of_not _ h, depolC_of_not _ fun h' => h (agreeCells_symm h'), star_zero]

theorem depolC_mul_idOn [Fintype α] {C : Finset (Fin t × Fin n)}
    {B : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hB : IdOn C Bᴴ)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : depolC C (X * B) = depolC C X * B := by
  have h := congrArg Matrix.conjTranspose (hB.depolC_mul Xᴴ)
  rw [← Matrix.conjTranspose_mul, depolC_conjTranspose, depolC_conjTranspose, ← Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem trace_depolC [Fintype α] (hq : 1 ≤ q) (C : Finset (Fin t × Fin n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : (depolC C X).trace = X.trace := by
  have h : ∀ x, depolC C X x x = ((q : ℂ) ^ (n * t))⁻¹ * ∑ z, X (putCells C z x) (putCells C z x) := fun x =>
    depolC_of_agree X fun _ _ => rfl
  have h1 : (depolC C X).trace = ∑ x, depolC C X x x := rfl
  have h2 : X.trace = ∑ x, X x x := rfl
  have h3 : ∑ x, ∑ z, X (putCells C z x) (putCells C z x) = (q : ℂ) ^ (n * t) * ∑ x, X x x :=
    sum_sum_putCells C fun x => X x x
  rw [h1, h2, Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, h3,
    inv_mul_cancel_left₀ (cells_ne_zero_of_le hq n t)]

/-! ## Positive matrices built from a positive matrix -/

section Pull

variable {I : Type*} [DecidableEq I]

/-- The matrix that moves the basis vector `x` to `c x` times the basis vector `f x`. -/
def pullM (c : I → ℂ) (f : I → I) : Matrix I I ℂ := Matrix.of fun w x => if w = f x then c x else 0

theorem pullM_apply (c : I → ℂ) (f : I → I) (w x : I) : pullM c f w x = if w = f x then c x else 0 := rfl

theorem pullM_mul_mul_apply [Fintype I] (Z : Matrix I I ℂ) (c d : I → ℂ) (f g : I → I) (x y : I) :
    ((pullM c f)ᴴ * Z * pullM d g) x y = star (c x) * Z (f x) (g y) * d y := by
  have h1 : ∀ w, ((pullM c f)ᴴ * Z) x w = star (c x) * Z (f x) w := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
    · rw [Matrix.conjTranspose_apply, pullM_apply, ite_eq_left rfl]
    · intro w' _ hw'
      rw [Matrix.conjTranspose_apply, pullM_apply, ite_eq_right hw', star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · rw [h1, pullM_apply, ite_eq_left rfl]
  · intro w _ hw
    rw [pullM_apply, ite_eq_right hw, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem posSemidef_pull [Fintype I] {Z : Matrix I I ℂ} (hZ : Z.PosSemidef) (c : I → ℂ) (f : I → I) :
    (Matrix.of fun x y => star (c x) * Z (f x) (f y) * c y).PosSemidef := by
  have e : (Matrix.of fun x y => star (c x) * Z (f x) (f y) * c y) = (pullM c f)ᴴ * Z * pullM c f := by
    ext x y
    rw [pullM_mul_mul_apply, Matrix.of_apply]
  rw [e]
  exact hZ.conjTranspose_mul_mul_same _

theorem posSemidef_pull_sub [Fintype I] {Z : Matrix I I ℂ} (hZ : Z.PosSemidef) (c d : I → ℂ) (f g : I → I) :
    (Matrix.of fun x y => star (c x) * Z (f x) (f y) * c y - star (c x) * Z (f x) (g y) * d y -
      star (d x) * Z (g x) (f y) * c y + star (d x) * Z (g x) (g y) * d y).PosSemidef := by
  have e : (Matrix.of fun x y => star (c x) * Z (f x) (f y) * c y - star (c x) * Z (f x) (g y) * d y -
      star (d x) * Z (g x) (f y) * c y + star (d x) * Z (g x) (g y) * d y) =
      (pullM c f - pullM d g)ᴴ * Z * (pullM c f - pullM d g) := by
    ext x y
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, pullM_mul_mul_apply,
      Matrix.of_apply]
    ring
  rw [e]
  exact hZ.conjTranspose_mul_mul_same _

theorem sum_indicator {K : Type*} [Fintype K] [DecidableEq K] (k k' : K) (a : ℂ) :
    ∑ v, star (if k = v then (1 : ℂ) else 0) * a * (if k' = v then 1 else 0) = if k = k' then a else 0 := by
  rw [Finset.sum_eq_single k]
  · by_cases h : k = k'
    · rw [ite_eq_left rfl, ite_eq_left h.symm, ite_eq_left h, star_one, one_mul, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), star_zero, zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_star_indicator {K : Type*} [Fintype K] [DecidableEq K] (k : K) :
    ∑ v, star (if k = v then (1 : ℂ) else 0) = 1 := by
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, star_one]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), star_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_indicator_one {K : Type*} [Fintype K] [DecidableEq K] (k : K) :
    ∑ v, (if k = v then (1 : ℂ) else 0) = 1 := by
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv)]
  · exact fun h => absurd (Finset.mem_univ _) h

end Pull

/-- The values of `x` on the cells of `C`. -/
def cellKey (C : Finset (Fin t × Fin n)) (x : PReg n q t 0 × α) : ↥C → Fin q := fun p => x.1.1 p.1.1 p.1.2

theorem cellKey_eq_iff {C : Finset (Fin t × Fin n)} {x y : PReg n q t 0 × α} :
    cellKey C x = cellKey C y ↔ AgreeCells C x y :=
  ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p.1 p.2⟩

/-- `depolC` as a sum of compressions. -/
theorem depolC_eq_sum (C : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depolC C X = ((q : ℝ) ^ (n * t))⁻¹ • ∑ z : Fin t → Reg n q, ∑ v : ↥C → Fin q,
      Matrix.of fun x y : PReg n q t 0 × α =>
        star (if cellKey C x = v then (1 : ℂ) else 0) * X (putCells C z x) (putCells C z y) *
          (if cellKey C y = v then 1 else 0) := by
  ext x y
  have h1 : (∑ z : Fin t → Reg n q, ∑ v : ↥C → Fin q, Matrix.of fun x y : PReg n q t 0 × α =>
      star (if cellKey C x = v then (1 : ℂ) else 0) * X (putCells C z x) (putCells C z y) *
        (if cellKey C y = v then 1 else 0)) x y =
      ∑ z : Fin t → Reg n q, if cellKey C x = cellKey C y then X (putCells C z x) (putCells C z y) else 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.sum_apply]
    exact sum_indicator (cellKey C x) (cellKey C y) _
  rw [Matrix.smul_apply, h1, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  by_cases h : AgreeCells C x y
  · rw [depolC_of_agree X h]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    rw [ite_eq_left (cellKey_eq_iff.2 h)]
  · have h0 : (∑ z : Fin t → Reg n q, if cellKey C x = cellKey C y then X (putCells C z x) (putCells C z y) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => ite_eq_right fun h' => h (cellKey_eq_iff.1 h')
    rw [depolC_of_not X h, h0, mul_zero]

theorem posSemidef_depolC [Fintype α] [DecidableEq α] (C : Finset (Fin t × Fin n))
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : X.PosSemidef) : (depolC C X).PosSemidef := by
  rw [depolC_eq_sum]
  exact (Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_sum _ fun v _ =>
    posSemidef_pull hX (fun x => if cellKey C x = v then (1 : ℂ) else 0) (putCells C z)).smul
      (inv_nonneg.2 (by positivity))

/-! ## The index of `depolC` -/

/-- The configuration `x` with the values `v` on the cells of `C`. -/
def setKey (C : Finset (Fin t × Fin n)) (v : ↥C → Fin q) (x : PReg n q t 0 × α) : PReg n q t 0 × α :=
  ((fun c i => if h : (c, i) ∈ C then v ⟨(c, i), h⟩ else x.1.1 c i, x.1.2), x.2)

theorem setKey_cellKey {C : Finset (Fin t × Fin n)} (x : PReg n q t 0 × α) : setKey C (cellKey C x) x = x := by
  refine cfg_ext (fun c i => ?_) rfl
  show (if h : (c, i) ∈ C then cellKey C x ⟨(c, i), h⟩ else x.1.1 c i) = x.1.1 c i
  by_cases h : (c, i) ∈ C
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]

theorem setKey_congr {C : Finset (Fin t × Fin n)} {v : ↥C → Fin q} {x : PReg n q t 0 × α} (h : cellKey C x = v) :
    setKey C v x = x := by
  rw [← h, setKey_cellKey]

theorem depolC_of_agree_key (hq : 1 ≤ q) {C : Finset (Fin t × Fin n)}
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {x y : PReg n q t 0 × α} (h : AgreeCells C x y) :
    depolC C X x y = (Fintype.card (↥C → Fin q) : ℂ)⁻¹ * ∑ v : ↥C → Fin q, X (setKey C v x) (setKey C v y) := by
  have hput : ∀ (z : Fin t → Reg n q) (w : PReg n q t 0 × α),
      putCells C z w = setKey C (fun p => z p.1.1 p.1.2) w := by
    intro z w
    refine cfg_ext (fun c i => ?_) rfl
    show (if (c, i) ∈ C then z c i else w.1.1 c i) = if h : (c, i) ∈ C then z c i else w.1.1 c i
    by_cases hc : (c, i) ∈ C
    · rw [ite_eq_left hc, dite_eq_left hc]
    · rw [ite_eq_right hc, dite_eq_right hc]
  let res : (Fin t → Reg n q) → ↥C → Fin q := fun z p => z p.1.1 p.1.2
  let fill : (↥C → Fin q) → (Fin t → Reg n q) → Fin t → Reg n q := fun v z c i =>
    if h : (c, i) ∈ C then v ⟨(c, i), h⟩ else z c i
  have fill_mem : ∀ v z c i (hc : (c, i) ∈ C), fill v z c i = v ⟨(c, i), hc⟩ := fun v z c i hc => dite_eq_left hc
  have fill_not : ∀ v z c i, (c, i) ∉ C → fill v z c i = z c i := fun v z c i hc => dite_eq_right hc
  have hr1 : ∀ v z, res (fill v z) = v := fun v z => funext fun p => fill_mem v z p.1.1 p.1.2 p.2
  have hr2 : ∀ v z, fill (res z) (fill v z) = z := by
    intro v z
    funext c i
    by_cases hc : (c, i) ∈ C
    · exact fill_mem (res z) (fill v z) c i hc
    · exact (fill_not (res z) (fill v z) c i hc).trans (fill_not v z c i hc)
  have h1 : (Fintype.card (↥C → Fin q) : ℂ) *
      ∑ z : Fin t → Reg n q, X (setKey C (fun p => z p.1.1 p.1.2) x) (setKey C (fun p => z p.1.1 p.1.2) y) =
      (Fintype.card (Fin t → Reg n q) : ℂ) * ∑ v : ↥C → Fin q, X (setKey C v x) (setKey C v y) :=
    card_mul_sum_res res fill hr1 hr2 fun v => X (setKey C v x) (setKey C v y)
  rw [card_cells, Nat.cast_pow] at h1
  have hN := cells_ne_zero_of_le hq n t
  have hK : (Fintype.card (↥C → Fin q) : ℂ) ≠ 0 := by
    have h2 : 0 < Fintype.card (↥C → Fin q) := Fintype.card_pos_iff.2 ⟨cellKey C x⟩
    exact_mod_cast h2.ne'
  have h3 : ∑ z : Fin t → Reg n q, X (putCells C z x) (putCells C z y) =
      ∑ z : Fin t → Reg n q, X (setKey C (fun p => z p.1.1 p.1.2) x) (setKey C (fun p => z p.1.1 p.1.2) y) :=
    Finset.sum_congr rfl fun z _ => by rw [hput z x, hput z y]
  rw [depolC_of_agree X h, h3]
  exact inv_mul_eq_inv_mul_of hK hN h1

/-- `ρ ≤ q^(2 |C|) depolC C ρ`: a positive matrix is at most `|K|` times its pinching to the `|K|` values on `C`, and each
block of the pinching is one of the `|K|` terms of the average. -/
theorem posSemidef_index_depolC [Fintype α] [DecidableEq α] (hq : 1 ≤ q) (C : Finset (Fin t × Fin n))
    {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosSemidef) :
    ((Fintype.card (↥C → Fin q) : ℝ) ^ 2 • depolC C ρ - ρ).PosSemidef := by
  set m : ℝ := (Fintype.card (↥C → Fin q) : ℝ) with hm
  let a : (↥C → Fin q) → PReg n q t 0 × α → ℂ := fun v x => if cellKey C x = v then 1 else 0
  let T : (↥C → Fin q) → (↥C → Fin q) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ := fun u v =>
    Matrix.of fun x y => star (a u x) * ρ (setKey C v x) (setKey C v y) * a u y
  let P : (↥C → Fin q) → (↥C → Fin q) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ := fun u v =>
    Matrix.of fun x y => star (a u x) * ρ x y * a u y - star (a u x) * ρ x y * a v y - star (a v x) * ρ x y * a u y +
      star (a v x) * ρ x y * a v y
  have hT : (∑ u, ∑ v ∈ Finset.univ.erase u, T u v).PosSemidef :=
    Matrix.posSemidef_sum _ fun u _ => Matrix.posSemidef_sum _ fun v _ => posSemidef_pull hρ (a u) (setKey C v)
  have hP : (∑ u, ∑ v, P u v).PosSemidef :=
    Matrix.posSemidef_sum _ fun u _ => Matrix.posSemidef_sum _ fun v _ =>
      posSemidef_pull_sub hρ (a u) (a v) (fun x => x) fun x => x
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h := (hT.smul hm0).add (hP.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  have e : m ^ 2 • depolC C ρ - ρ =
      m • (∑ u, ∑ v ∈ Finset.univ.erase u, T u v) + (1 / 2 : ℝ) • ∑ u, ∑ v, P u v := by
    ext x y
    have hmc : ((m : ℝ) : ℂ) = (Fintype.card (↥C → Fin q) : ℂ) := by rw [hm, Complex.ofReal_natCast]
    have hm1 : ((m : ℝ) : ℂ) ≠ 0 := by
      have h2 : 0 < Fintype.card (↥C → Fin q) := Fintype.card_pos_iff.2 ⟨cellKey C x⟩
      rw [hmc]
      exact_mod_cast h2.ne'
    -- the two sums of the pinching
    have t1 : ∑ u, star (a u x) * ρ x y * a u y = if cellKey C x = cellKey C y then ρ x y else 0 :=
      sum_indicator (cellKey C x) (cellKey C y) (ρ x y)
    have t2 : ∑ u, ∑ v, star (a u x) * ρ x y * a v y = ρ x y := by
      have h1 : ∀ u, ∑ v, star (a u x) * ρ x y * a v y = star (a u x) * ρ x y := fun u => by
        rw [← Finset.mul_sum]
        refine (congrArg (fun s => star (a u x) * ρ x y * s) (sum_indicator_one (cellKey C y))).trans (mul_one _)
      rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.sum_mul]
      exact (congrArg (fun s => s * ρ x y) (sum_star_indicator (cellKey C x))).trans (one_mul _)
    have eT : (∑ u, ∑ v ∈ Finset.univ.erase u, T u v) x y =
        (∑ v, if cellKey C x = cellKey C y then ρ (setKey C v x) (setKey C v y) else 0) -
          if cellKey C x = cellKey C y then ρ x y else 0 := by
      have h1 : ∀ u, (∑ v ∈ Finset.univ.erase u, T u v) x y =
          (∑ v, star (a u x) * ρ (setKey C v x) (setKey C v y) * a u y) - star (a u x) * ρ x y * a u y := by
        intro u
        rw [Matrix.sum_apply, Finset.sum_erase_eq_sub (Finset.mem_univ u)]
        refine congrArg₂ (· - ·) rfl ?_
        show star (a u x) * ρ (setKey C u x) (setKey C u y) * a u y = star (a u x) * ρ x y * a u y
        by_cases hx : cellKey C x = u
        · by_cases hy : cellKey C y = u
          · rw [setKey_congr hx, setKey_congr hy]
          · have h0 : a u y = 0 := ite_eq_right hy
            rw [h0, mul_zero, mul_zero]
        · have h0 : a u x = 0 := ite_eq_right hx
          rw [h0, star_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [Matrix.sum_apply, Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_sub_distrib, t1, Finset.sum_comm]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun v _ => ?_) rfl
      exact sum_indicator (cellKey C x) (cellKey C y) _
    have eP : (∑ u, ∑ v, P u v) x y =
        2 * ((m : ℂ) * if cellKey C x = cellKey C y then ρ x y else 0) - 2 * ρ x y := by
      have h1 : (∑ u, ∑ v, P u v) x y = ∑ u, ∑ v, (star (a u x) * ρ x y * a u y - star (a u x) * ρ x y * a v y -
          star (a v x) * ρ x y * a u y + star (a v x) * ρ x y * a v y) := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.sum_apply]
        rfl
      have s1 : ∑ u, ∑ _v : ↥C → Fin q, star (a u x) * ρ x y * a u y =
          (m : ℂ) * if cellKey C x = cellKey C y then ρ x y else 0 := by
        rw [← t1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmc]
      have s3 : ∑ u, ∑ v, star (a v x) * ρ x y * a u y = ρ x y := by rw [Finset.sum_comm, t2]
      have s4 : ∑ _u : ↥C → Fin q, ∑ v, star (a v x) * ρ x y * a v y =
          (m : ℂ) * if cellKey C x = cellKey C y then ρ x y else 0 := by
        rw [t1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmc]
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [s1, t2, s3, s4]
      ring
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, eT, eP,
      Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_pow]
    have hhalf : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    by_cases hxy : AgreeCells C x y
    · have hk := cellKey_eq_iff.2 hxy
      have h1 : (∑ v, if cellKey C x = cellKey C y then ρ (setKey C v x) (setKey C v y) else 0) =
          ∑ v, ρ (setKey C v x) (setKey C v y) := Finset.sum_congr rfl fun v _ => ite_eq_left hk
      rw [h1, ite_eq_left hk, depolC_of_agree_key hq ρ hxy, ← hmc]
      have h2 : (m : ℂ) ^ 2 * ((m : ℂ)⁻¹ * ∑ v, ρ (setKey C v x) (setKey C v y)) =
          (m : ℂ) * ∑ v, ρ (setKey C v x) (setKey C v y) := by
        rw [pow_two, mul_assoc, mul_inv_cancel_left₀ hm1]
      rw [h2]
      ring
    · have hk : ¬ cellKey C x = cellKey C y := fun h' => hxy (cellKey_eq_iff.1 h')
      have h1 : (∑ v, if cellKey C x = cellKey C y then ρ (setKey C v x) (setKey C v y) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => ite_eq_right hk
      rw [h1, ite_eq_right hk, depolC_of_not ρ hxy]
      ring
  rw [e]
  exact h

/-! ## Operators on a region -/

theorem mem_rows {V : Finset (Fin n)} {c : Fin t} {i : Fin n} :
    (c, i) ∈ (Finset.univ : Finset (Fin t)) ×ˢ V ↔ i ∈ V := by simp

/-- The entries of `M^{⊗t} ⊗ 1`. -/
theorem parRep_one_apply [DecidableEq α] (M : Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q t 0 × α) :
    (parRep t 0 M ⊗ₖ (1 : Matrix α α ℂ)) x y = (∏ c, M (x.1.1 c) (y.1.1 c)) * if x.2 = y.2 then 1 else 0 := by
  show ((∏ c, M (x.1.1 c) (y.1.1 c)) * ∏ j : Fin 0, star (M (x.1.2 j) (y.1.2 j))) * (1 : Matrix α α ℂ) x.2 y.2 = _
  rw [Fin.prod_univ_zero, mul_one, Matrix.one_apply]

theorem embedRegion_congr {A : Finset (Fin n)} (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) {a b a' b' : Reg n q}
    (h : AgreeOff A a' b' ↔ AgreeOff A a b) (h1 : ∀ k ∈ A, a' k = a k) (h2 : ∀ k ∈ A, b' k = b k) :
    embedRegion A u a' b' = embedRegion A u a b := by
  have e1 : restrictB A a' = restrictB A a := funext fun k => h1 k.1 k.2
  have e2 : restrictB A b' = restrictB A b := funext fun k => h2 k.1 k.2
  show (if AgreeOff A a' b' then u (restrictB A a') (restrictB A b') else 0) =
    if AgreeOff A a b then u (restrictB A a) (restrictB A b) else 0
  rw [e1, e2]
  exact if_congr h rfl rfl

theorem agreeOff_of_ne_zero {A : Finset (Fin n)} {u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ} {a b : Reg n q}
    (h : embedRegion A u a b ≠ 0) : AgreeOff A a b := by
  by_contra hA
  exact h (ite_eq_right hA)

/-- An operator on the region `A` is the identity on the cells off `A`. -/
theorem idOn_parRep_embedRegion [DecidableEq α] {A V : Finset (Fin n)} (h : Disjoint A V)
    (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) :
    IdOn (Finset.univ ×ˢ V) (parRep t 0 (embedRegion A u) ⊗ₖ (1 : Matrix α α ℂ)) := by
  have hV : ∀ k ∈ A, ∀ c : Fin t, (c, k) ∉ (Finset.univ : Finset (Fin t)) ×ˢ V := fun k hk c hc =>
    Finset.disjoint_left.1 h hk (mem_rows.1 hc)
  constructor
  · intro x y hxy
    by_contra h0
    rw [parRep_one_apply] at h0
    refine hxy (agreeCells_iff.2 fun c i hc => ?_)
    have h1 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) c (Finset.mem_univ c)
    exact agreeOff_of_ne_zero h1 i fun hi => hV i hi c hc
  · intro z x y hxy
    rw [parRep_one_apply, parRep_one_apply]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_) rfl
    refine embedRegion_congr u ⟨fun h1 k hk => ?_, fun h1 k hk => ?_⟩ (fun k hk => putCells_notMem z x (hV k hk c))
      fun k hk => putCells_notMem z y (hV k hk c)
    · by_cases hc : (c, k) ∈ (Finset.univ : Finset (Fin t)) ×ˢ V
      · exact agreeCells_iff.1 hxy c k hc
      · have h2 := h1 k hk
        rwa [putCells_notMem z x hc, putCells_notMem z y hc] at h2
    · by_cases hc : (c, k) ∈ (Finset.univ : Finset (Fin t)) ×ˢ V
      · rw [putCells_mem z x hc, putCells_mem z y hc]
      · rw [putCells_notMem z x hc, putCells_notMem z y hc]
        exact h1 k hk

/-- A matrix that is the identity on the cells of `C` commutes with an operator that is the identity on all other cells and
on the reference. -/
theorem comm_of_idOn [Fintype α] [DecidableEq α] {C D : Finset (Fin t × Fin n)} (hCD : ∀ c i, (c, i) ∉ C ↔ (c, i) ∈ D)
    {R Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hR : IdOn D R)
    (r : (Fin t → Reg n q) → (Fin t → Reg n q) → ℂ)
    (hr : ∀ x y, R x y = r x.1.1 y.1.1 * if x.2 = y.2 then 1 else 0) (hY : IdOn C Y) : R * Y = Y * R := by
  have hR2 : ∀ x y, R x y ≠ 0 → x.2 = y.2 := fun x y h0 => by
    by_contra h
    refine h0 ?_
    rw [hr, ite_eq_right h, mul_zero]
  have hR1 : ∀ x y, R x y ≠ 0 → AgreeCells D x y := fun x y h0 => by
    by_contra h
    exact h0 (hR.1 x y h)
  ext x y
  have h1 : (R * Y) x y = R x (putCells C y.1.1 x) * Y (putCells C y.1.1 x) y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single _ (fun w _ hw => ?_) fun h => absurd (Finset.mem_univ _) h
    by_cases hwy : AgreeCells C w y
    · have h0 : R x w = 0 := by
        by_contra h0
        refine hw (cfg_ext (fun c i => ?_) (hR2 x w h0).symm)
        by_cases hc : (c, i) ∈ C
        · rw [putCells_mem _ _ hc]
          exact agreeCells_iff.1 hwy c i hc
        · rw [putCells_notMem _ _ hc]
          exact (agreeCells_iff.1 (hR1 x w h0) c i ((hCD c i).1 hc)).symm
      rw [h0, zero_mul]
    · rw [hY.1 w y hwy, mul_zero]
  have h2 : (Y * R) x y = Y x (putCells C x.1.1 y) * R (putCells C x.1.1 y) y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single _ (fun w _ hw => ?_) fun h => absurd (Finset.mem_univ _) h
    by_cases hxw : AgreeCells C x w
    · have h0 : R w y = 0 := by
        by_contra h0
        refine hw (cfg_ext (fun c i => ?_) (hR2 w y h0))
        by_cases hc : (c, i) ∈ C
        · rw [putCells_mem _ _ hc]
          exact (agreeCells_iff.1 hxw c i hc).symm
        · rw [putCells_notMem _ _ hc]
          exact agreeCells_iff.1 (hR1 w y h0) c i ((hCD c i).1 hc)
      rw [h0, mul_zero]
    · rw [hY.1 x w hxw, zero_mul]
  have h3 : Y (putCells C y.1.1 x) y = Y x (putCells C x.1.1 y) := by
    have hag : AgreeCells C x (putCells C x.1.1 y) := agreeCells_iff.2 fun c i hc => (putCells_mem _ _ hc).symm
    have h := hY.2 y.1.1 x (putCells C x.1.1 y) hag
    rwa [putCells_restore (C := C) (x := y) (y := y) x.1.1 fun _ _ => rfl] at h
  have h4 : R x (putCells C y.1.1 x) = R (putCells C x.1.1 y) y := by
    have hag : AgreeCells D x (putCells C y.1.1 x) :=
      agreeCells_iff.2 fun c i hc => (putCells_notMem _ _ ((hCD c i).2 hc)).symm
    have a1 : (putCells D y.1.1 x).1.1 = (putCells C x.1.1 y).1.1 := by
      funext c i
      by_cases hc : (c, i) ∈ C
      · have hD : (c, i) ∉ D := fun h => (hCD c i).2 h hc
        rw [putCells_notMem _ _ hD, putCells_mem _ _ hc]
      · rw [putCells_mem _ _ ((hCD c i).1 hc), putCells_notMem _ _ hc]
    have a2 : (putCells D y.1.1 (putCells C y.1.1 x)).1.1 = y.1.1 := by
      funext c i
      by_cases hc : (c, i) ∈ C
      · have hD : (c, i) ∉ D := fun h => (hCD c i).2 h hc
        rw [putCells_notMem _ _ hD, putCells_mem _ _ hc]
      · rw [putCells_mem _ _ ((hCD c i).1 hc)]
    have b1 : (putCells D y.1.1 x).2 = (putCells D y.1.1 (putCells C y.1.1 x)).2 := rfl
    have b2 : (putCells C x.1.1 y).2 = y.2 := rfl
    rw [← hR.2 y.1.1 x (putCells C y.1.1 x) hag, hr (putCells D y.1.1 x), hr (putCells C x.1.1 y) y, a1, a2,
      ite_eq_left b1, ite_eq_left b2]
  rw [h1, h2, h3, h4, mul_comm]

/-! ## Permutations of the copies and of the sites -/

/-- The configuration with the copies permuted by `π`. -/
def permC (π : Equiv.Perm (Fin t)) (x : PReg n q t 0 × α) : PReg n q t 0 × α :=
  ((fun c => x.1.1 (π c), x.1.2), x.2)

theorem permC_permC_symm (π : Equiv.Perm (Fin t)) (x : PReg n q t 0 × α) : permC π (permC π.symm x) = x :=
  cfg_ext (fun c i => congrArg (fun d => x.1.1 d i) (π.symm_apply_apply c)) rfl

theorem permC_injective (π : Equiv.Perm (Fin t)) : Function.Injective (permC (n := n) (q := q) (α := α) π) := by
  intro x y h
  have h0 : ∀ c, x.1.1 (π c) = y.1.1 (π c) := fun c =>
    congrFun (congrArg (fun w : PReg n q t 0 × α => w.1.1) h) c
  have h2 := congrArg (fun w : PReg n q t 0 × α => w.2) h
  refine cfg_ext (fun c i => ?_) h2
  have h1 := congrFun (h0 (π.symm c)) i
  rwa [π.apply_symm_apply] at h1

theorem permR_apply [DecidableEq α] (π : Equiv.Perm (Fin t)) (x y : PReg n q t 0 × α) :
    permR n q α π x y = if y = permC π x then 1 else 0 := rfl

theorem permR_mul_apply [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (x y : PReg n q t 0 × α) :
    (permR n q α π * X) x y = X (permC π x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (permC π x)]
  · rw [permR_apply, ite_eq_left rfl, one_mul]
  · intro w _ hw
    rw [permR_apply, ite_eq_right hw, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mul_permR_apply [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (x y : PReg n q t 0 × α) :
    (X * permR n q α π) x y = X x (permC π.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (permC π.symm y)]
  · rw [permR_apply, ite_eq_left (permC_permC_symm π y).symm, mul_one]
  · intro w _ hw
    have hw' : ¬ y = permC π w := fun h => hw (permC_injective π (h.symm.trans (permC_permC_symm π y).symm))
    rw [permR_apply, ite_eq_right hw', mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `M^{⊗t} ⊗ 1` commutes with the permutations of the copies. -/
theorem parRep_mul_permR [Fintype α] [DecidableEq α] (M : Matrix (Reg n q) (Reg n q) ℂ) (π : Equiv.Perm (Fin t)) :
    (parRep t 0 M ⊗ₖ (1 : Matrix α α ℂ)) * permR n q α π =
      permR n q α π * (parRep t 0 M ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext x y
  rw [mul_permR_apply, permR_mul_apply, parRep_one_apply, parRep_one_apply]
  refine congrArg₂ (· * ·) ?_ rfl
  show ∏ c, M (x.1.1 c) (y.1.1 (π.symm c)) = ∏ c, M (x.1.1 (π c)) (y.1.1 c)
  refine (Equiv.prod_comp π fun c => M (x.1.1 c) (y.1.1 (π.symm c))).symm.trans ?_
  exact Finset.prod_congr rfl fun c _ => congrArg (fun d => M (x.1.1 (π c)) (y.1.1 d)) (π.symm_apply_apply c)

/-- The configuration with the sites permuted by `σ` in every copy. -/
def siteEqv (σ : Equiv.Perm (Fin n)) : (PReg n q t 0 × α) ≃ (PReg n q t 0 × α) where
  toFun x := ((fun c k => x.1.1 c (σ k), x.1.2), x.2)
  invFun x := ((fun c k => x.1.1 c (σ.symm k), x.1.2), x.2)
  left_inv x := cfg_ext (fun c k => congrArg (x.1.1 c) (σ.apply_symm_apply k)) rfl
  right_inv x := cfg_ext (fun c k => congrArg (x.1.1 c) (σ.symm_apply_apply k)) rfl

/-- Depolarizing sites after a permutation of the sites. -/
theorem depol_siteEqv {σ : Equiv.Perm (Fin n)} {W W' : Finset (Fin n)} (hW : ∀ k, σ k ∈ W' ↔ k ∈ W)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (x y : PReg n q t 0 × α) :
    depol W Y (siteEqv σ x) (siteEqv σ y) = depol W' (Y.submatrix (siteEqv σ) (siteEqv σ)) x y := by
  have hag : AgreeCells (Finset.univ ×ˢ W) (siteEqv σ x) (siteEqv σ y) ↔ AgreeCells (Finset.univ ×ˢ W') x y := by
    rw [agreeCells_iff, agreeCells_iff]
    constructor
    · intro h c i hc
      have h1 : σ (σ.symm i) ∈ W' := by
        rw [σ.apply_symm_apply]
        exact mem_rows.1 hc
      have h2 : x.1.1 c (σ (σ.symm i)) = y.1.1 c (σ (σ.symm i)) := h c (σ.symm i) (mem_rows.2 ((hW _).1 h1))
      rwa [σ.apply_symm_apply] at h2
    · intro h c i hc
      exact h c (σ i) (mem_rows.2 ((hW i).2 (mem_rows.1 hc)))
  have hput : ∀ (z : Fin t → Reg n q) (w : PReg n q t 0 × α), putCells (Finset.univ ×ˢ W) z (siteEqv σ w) =
      siteEqv σ (putCells (Finset.univ ×ˢ W') (fun c k => z c (σ.symm k)) w) := by
    intro z w
    refine cfg_ext (fun c k => ?_) rfl
    show _ = (putCells (Finset.univ ×ˢ W') (fun c k => z c (σ.symm k)) w).1.1 c (σ k)
    by_cases hk : k ∈ W
    · rw [putCells_mem _ _ (mem_rows.2 hk), putCells_mem _ _ (mem_rows.2 ((hW k).2 hk)), σ.symm_apply_apply]
    · rw [putCells_notMem _ _ fun h => hk (mem_rows.1 h),
        putCells_notMem _ _ fun h => hk ((hW k).1 (mem_rows.1 h))]
      rfl
  by_cases h : AgreeCells (Finset.univ ×ˢ W') x y
  · refine (depolC_of_agree Y (hag.2 h)).trans (Eq.trans ?_ (depolC_of_agree _ h).symm)
    refine congrArg _ ?_
    let s : (Fin t → Reg n q) ≃ (Fin t → Reg n q) :=
      { toFun := fun z c k => z c (σ.symm k)
        invFun := fun z c k => z c (σ k)
        left_inv := fun z => funext fun c => funext fun k => congrArg (z c) (σ.symm_apply_apply k)
        right_inv := fun z => funext fun c => funext fun k => congrArg (z c) (σ.apply_symm_apply k) }
    refine Fintype.sum_equiv s _ _ fun z => ?_
    exact congrArg₂ Y (hput z x) (hput z y)
  · exact (depolC_of_not Y fun h' => h (hag.1 h')).trans (depolC_of_not _ h).symm

/-- The entropy does not depend on the order of the basis. -/
theorem vnEntropy_submatrix {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ I) (M : Matrix I I ℂ) :
    Rqc.vnEntropy (M.submatrix e e) = Rqc.vnEntropy M := by
  by_cases h : M.IsHermitian
  · have h' : (M.submatrix e e).IsHermitian := h.submatrix e
    have hc : (M.submatrix e e).charpoly = M.charpoly := by
      have h1 := Matrix.charpoly_reindex e.symm M
      rwa [Matrix.reindex_apply, Equiv.symm_symm] at h1
    rw [Rqc.vnEntropy_of_isHermitian h, Rqc.vnEntropy_of_isHermitian h', (h'.eigenvalues_eq_eigenvalues_iff h).mpr hc]
  · have h' : ¬ (M.submatrix e e).IsHermitian := by
      intro h'
      refine h ?_
      show Mᴴ = M
      ext x y
      have h1 := congrFun (congrFun h'.eq (e.symm x)) (e.symm y)
      simpa only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] using h1
    simp [Rqc.vnEntropy, h, h']

/-- The gate that swaps its two sites. -/
def siteSwapU (q : ℕ) : UG (Fin q × Fin q) :=
  ⟨Matrix.of fun a b => if b = a.swap then 1 else 0, by
    rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a.swap]
    · rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ite_eq_left rfl, one_mul]
      by_cases h : a = b
      · rw [h, ite_eq_left rfl, star_one, Matrix.one_apply_eq]
      · rw [ite_eq_right fun h' => h (Prod.swap_injective h'), star_zero, Matrix.one_apply_ne h]
    · intro w _ hw
      rw [Matrix.of_apply, ite_eq_right hw, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h⟩

theorem siteSwapU_apply (a b : Fin q × Fin q) :
    (siteSwapU q : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) a b = if b = a.swap then 1 else 0 := rfl

/-- All copies of the swap gate on `e` permute the configurations. -/
theorem parRep_siteSwapU_apply [DecidableEq α] (e : Edge n) (x w : PReg n q t 0 × α) :
    (parRep t 0 (embedGate e (siteSwapU q : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) x w =
      if w = siteEqv (Equiv.swap e.1.1 e.1.2) x then 1 else 0 := by
  have hG : ∀ a b : Reg n q, embedGate e (siteSwapU q : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) a b =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = b k then
        (if (b e.1.1, b e.1.2) = (a e.1.2, a e.1.1) then 1 else 0) else 0 := fun a b => rfl
  rw [parRep_one_apply]
  by_cases hw : w = siteEqv (Equiv.swap e.1.1 e.1.2) x
  · subst hw
    have h2 : x.2 = (siteEqv (Equiv.swap e.1.1 e.1.2) x).2 := rfl
    rw [ite_eq_left h2, ite_eq_left rfl, mul_one]
    refine Finset.prod_eq_one fun c _ => ?_
    have hval : ∀ k, (siteEqv (Equiv.swap e.1.1 e.1.2) x).1.1 c k = x.1.1 c (Equiv.swap e.1.1 e.1.2 k) := fun k => rfl
    have hoff : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 →
        x.1.1 c k = (siteEqv (Equiv.swap e.1.1 e.1.2) x).1.1 c k := fun k h1 h2 => by
      rw [hval, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hG, ite_eq_left hoff, hval, hval, Equiv.swap_apply_left, Equiv.swap_apply_right, ite_eq_left rfl]
  · rw [ite_eq_right hw]
    by_contra h0
    refine hw ?_
    have h2 : x.2 = w.2 := by
      by_contra h
      exact h0 (by rw [ite_eq_right h, mul_zero])
    refine cfg_ext (fun c k => ?_) h2.symm
    have h1 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) c (Finset.mem_univ c)
    rw [hG] at h1
    have h3 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x.1.1 c k = w.1.1 c k := by
      by_contra h
      exact h1 (ite_eq_right h)
    rw [ite_eq_left h3] at h1
    have h4 : (w.1.1 c e.1.1, w.1.1 c e.1.2) = (x.1.1 c e.1.2, x.1.1 c e.1.1) := by
      by_contra h
      exact h1 (ite_eq_right h)
    show w.1.1 c k = x.1.1 c (Equiv.swap e.1.1 e.1.2 k)
    by_cases hk1 : k = e.1.1
    · rw [hk1, Equiv.swap_apply_left]
      exact congrArg Prod.fst h4
    · by_cases hk2 : k = e.1.2
      · rw [hk2, Equiv.swap_apply_right]
        exact congrArg Prod.snd h4
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
        exact (h3 k hk1 hk2).symm

variable [Fintype α] [DecidableEq α]

local notation "MatR" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Algebra of the maps `depolC` -/

omit [DecidableEq α] [Fintype α] in
theorem idOn_depolC_conjTranspose (C : Finset (Fin t × Fin n)) (B : MatR) : IdOn C (depolC C B)ᴴ := by
  rw [← depolC_conjTranspose]
  exact idOn_depolC C Bᴴ

omit [DecidableEq α] in
theorem trace_depolC_mul (hq : 1 ≤ q) (C : Finset (Fin t × Fin n)) (X Y : MatR) :
    (depolC C X * Y).trace = (X * depolC C Y).trace := by
  have h1 : depolC C (depolC C X * Y) = depolC C X * depolC C Y := (idOn_depolC C X).depolC_mul Y
  have h2 : depolC C (X * depolC C Y) = depolC C X * depolC C Y := depolC_mul_idOn (idOn_depolC_conjTranspose C Y) X
  rw [← trace_depolC hq C (depolC C X * Y), h1, ← h2, trace_depolC hq C (X * depolC C Y)]

theorem isCondExp_depolC (hq : 1 ≤ q) (C : Finset (Fin t × Fin n)) :
    Rqc.IsCondExp (depolC (q := q) (α := α) C) where
  idem X := (idOn_depolC C X).depolC_eq hq
  map_one := (idOn_one C).depolC_eq hq
  map_conjTranspose X := depolC_conjTranspose C X
  posSemidef _ hX := posSemidef_depolC C hX
  mul_left A X := (idOn_depolC C A).depolC_mul X
  mul_right X B := depolC_mul_idOn (idOn_depolC_conjTranspose C B) X
  trace_mul X Y := trace_depolC_mul hq C X Y

theorem isCondExp_depol (hq : 1 ≤ q) (V : Finset (Fin n)) : Rqc.IsCondExp (depol (q := q) (t := t) (α := α) V) :=
  isCondExp_depolC hq _

omit [Fintype α] [DecidableEq α] in
theorem depolC_empty (hq : 1 ≤ q) (X : MatR) : depolC ∅ X = X := by
  have hput : ∀ (z : Fin t → Reg n q) (x : PReg n q t 0 × α), putCells ∅ z x = x := fun z x =>
    putCells_eq_self fun c i hc => absurd hc (Finset.notMem_empty _)
  have h : IdOn ∅ X :=
    ⟨fun x y h => absurd (show AgreeCells ∅ x y from fun p hp => absurd hp (Finset.notMem_empty p)) h,
      fun z x y _ => by rw [hput, hput]⟩
  exact h.depolC_eq hq

omit [Fintype α] [DecidableEq α] in
theorem depolC_depolC (hq : 1 ≤ q) (C C' : Finset (Fin t × Fin n)) (X : MatR) :
    depolC C (depolC C' X) = depolC (C ∪ C') X := by
  have hput : ∀ (z z' : Fin t → Reg n q) (x : PReg n q t 0 × α),
      putCells C' z' (putCells C z x) = putCells (C ∪ C') (mixCells C' z' z) x := by
    intro z z' x
    refine cfg_ext (fun c i => ?_) rfl
    by_cases h' : (c, i) ∈ C'
    · rw [putCells_mem _ _ h', putCells_mem _ _ (Finset.mem_union_right C h'), mixCells_mem _ _ h']
    · by_cases h : (c, i) ∈ C
      · rw [putCells_notMem _ _ h', putCells_mem _ _ h, putCells_mem _ _ (Finset.mem_union_left C' h),
          mixCells_notMem _ _ h']
      · have h0 : (c, i) ∉ C ∪ C' := fun h1 => (Finset.mem_union.1 h1).elim h h'
        rw [putCells_notMem _ _ h', putCells_notMem _ _ h, putCells_notMem _ _ h0]
  ext x y
  by_cases hU : AgreeCells (C ∪ C') x y
  · have hC : AgreeCells C x y := fun p hp => hU p (Finset.mem_union_left C' hp)
    have hC' : ∀ z : Fin t → Reg n q, AgreeCells C' (putCells C z x) (putCells C z y) := by
      intro z
      refine agreeCells_iff.2 fun c i h' => ?_
      by_cases h : (c, i) ∈ C
      · rw [putCells_mem _ _ h, putCells_mem _ _ h]
      · rw [putCells_notMem _ _ h, putCells_notMem _ _ h]
        exact agreeCells_iff.1 hU c i (Finset.mem_union_right C h')
    have h1 : ∀ z : Fin t → Reg n q, depolC C' X (putCells C z x) (putCells C z y) = ((q : ℂ) ^ (n * t))⁻¹ *
        ∑ z' : Fin t → Reg n q, X (putCells (C ∪ C') (mixCells C' z' z) x) (putCells (C ∪ C') (mixCells C' z' z) y) := by
      intro z
      rw [depolC_of_agree X (hC' z)]
      refine congrArg (fun s => ((q : ℂ) ^ (n * t))⁻¹ * s) (Finset.sum_congr rfl fun z' _ => ?_)
      rw [hput z z' x, hput z z' y]
    have h2 : ∑ z : Fin t → Reg n q, ∑ z' : Fin t → Reg n q,
        X (putCells (C ∪ C') (mixCells C' z' z) x) (putCells (C ∪ C') (mixCells C' z' z) y) =
        (q : ℂ) ^ (n * t) * ∑ w : Fin t → Reg n q, X (putCells (C ∪ C') w x) (putCells (C ∪ C') w y) :=
      sum_sum_mixCells C' fun w => X (putCells (C ∪ C') w x) (putCells (C ∪ C') w y)
    rw [depolC_of_agree _ hC, Finset.sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum, h2,
      inv_mul_cancel_left₀ (cells_ne_zero_of_le hq n t), depolC_of_agree X hU]
  · rw [depolC_of_not X hU]
    by_cases hC : AgreeCells C x y
    · have h0 : ∀ z : Fin t → Reg n q, depolC C' X (putCells C z x) (putCells C z y) = 0 := by
        intro z
        refine depolC_of_not X fun h' => hU (agreeCells_iff.2 fun c i hc => ?_)
        by_cases h : (c, i) ∈ C
        · exact agreeCells_iff.1 hC c i h
        · have h1 := agreeCells_iff.1 h' c i ((Finset.mem_union.1 hc).resolve_left h)
          rwa [putCells_notMem _ _ h, putCells_notMem _ _ h] at h1
      rw [depolC_of_agree _ hC, Finset.sum_congr rfl fun z _ => h0 z, Finset.sum_const_zero, mul_zero]
    · exact depolC_of_not _ hC

omit [Fintype α] [DecidableEq α] in
theorem depol_depol (hq : 1 ≤ q) (V W : Finset (Fin n)) (X : MatR) : depol V (depol W X) = depol (V ∪ W) X := by
  have e : (Finset.univ : Finset (Fin t)) ×ˢ V ∪ Finset.univ ×ˢ W = Finset.univ ×ˢ (V ∪ W) := by
    ext p
    simp
  show depolC _ (depolC _ X) = depolC _ X
  rw [depolC_depolC hq, e]

/-! ## Gates, regions and permutations of the copies -/

/-- Depolarizing `V` commutes with the twirl of a region that is disjoint from `V`. -/
theorem depol_regionCE_of_disjoint {A V : Finset (Fin n)} (h : Disjoint A V) (X : MatR) :
    depol V (regionCE t 0 α A X) = regionCE t 0 α A (depol V X) := by
  refine Rqc.map_groupTwirl (haar (↥A → Fin q)) (depol V) (fun u Y => ?_) X
  rw [coe_parRepA_comp_regionRep]
  have h1 : IdOn (Finset.univ ×ˢ V)
      (parRep t 0 (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) :=
    idOn_parRep_embedRegion h _
  set R : MatR := parRep t 0 (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)
  have h2 : IdOn (Finset.univ ×ˢ V) Rᴴᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact h1
  show depolC _ (R * Y * Rᴴ) = R * depolC _ Y * Rᴴ
  rw [depolC_mul_idOn h2, h1.depolC_mul]

/-- The twirl of a region inside `V` fixes the operators that are the identity on `V`. -/
theorem regionCE_depol_of_subset {A V : Finset (Fin n)} (h : A ⊆ V) (X : MatR) :
    regionCE t 0 α A (depol V X) = depol V X := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  rw [coe_parRepA_comp_regionRep]
  have hd : Disjoint A Vᶜ := Finset.disjoint_left.2 fun k hk hk' => Finset.mem_compl.1 hk' (h hk)
  have hCD : ∀ (c : Fin t) (i : Fin n), (c, i) ∉ (Finset.univ : Finset (Fin t)) ×ˢ V ↔
      (c, i) ∈ (Finset.univ : Finset (Fin t)) ×ˢ Vᶜ := by
    intro c i
    rw [mem_rows, mem_rows, Finset.mem_compl]
  exact comm_of_idOn hCD (idOn_parRep_embedRegion hd _)
    (fun a b => ∏ c, embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) (a c) (b c))
    (fun x y => parRep_one_apply _ x y) (idOn_depolC _ X)

theorem depol_gateCE_of_disjoint {V : Finset (Fin n)} {e : Edge n} (h₁ : e.1.1 ∉ V) (h₂ : e.1.2 ∉ V) (X : MatR) :
    depol V (gateCE t 0 α e X) = gateCE t 0 α e (depol V X) := by
  have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) V := by
    refine Finset.disjoint_left.2 fun k hk => ?_
    rcases Finset.mem_insert.1 hk with hk | hk
    · rw [hk]
      exact h₁
    · rw [Finset.mem_singleton.1 hk]
      exact h₂
  rw [gateCE_eq_regionCE_pair]
  exact depol_regionCE_of_disjoint hd X

theorem depol_regionCE_of_subset (hq : 1 ≤ q) {A V : Finset (Fin n)} (h : A ⊆ V) (X : MatR) :
    depol V (regionCE t 0 α A X) = depol V X :=
  (isCondExp_regionCE t 0 α A).comp_eq_of_comp_eq (isCondExp_depol hq V) (fun Y => regionCE_depol_of_subset h Y) X

theorem depol_gateCE_of_mem (hq : 1 ≤ q) {V : Finset (Fin n)} {e : Edge n} (h₁ : e.1.1 ∈ V) (h₂ : e.1.2 ∈ V)
    (X : MatR) : depol V (gateCE t 0 α e X) = depol V X := by
  rw [gateCE_eq_regionCE_pair]
  exact depol_regionCE_of_subset hq (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂)) X

theorem gateCE_depol_of_mem (_hq : 1 ≤ q) {V : Finset (Fin n)} {e : Edge n} (h₁ : e.1.1 ∈ V) (h₂ : e.1.2 ∈ V)
    (X : MatR) : gateCE t 0 α e (depol V X) = depol V X := by
  rw [gateCE_eq_regionCE_pair]
  exact regionCE_depol_of_subset (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂)) X

/-- The squared norm after all sites are depolarized is at most the one after the global twirl. -/
theorem hsN_depol_univ_le (hq : 1 ≤ q) (Y : MatR) : hsN (depol Finset.univ Y) ≤ hsN (haarCE t 0 α Y) := by
  have h : depol Finset.univ (haarCE t 0 α Y) = depol Finset.univ Y := by
    rw [haarCE_eq_regionCE_univ]
    exact depol_regionCE_of_subset hq (Finset.Subset.refl _) Y
  have h1 := hsN_map_le (isCondExp_depol hq Finset.univ) (haarCE t 0 α Y)
  rwa [h] at h1

theorem permR_mul_self_conjTranspose (π : Equiv.Perm (Fin t)) :
    permR n q α π * (permR n q α π)ᴴ = 1 := by
  ext x y
  rw [permR_mul_apply, Matrix.conjTranspose_apply, permR_apply]
  by_cases h : x = y
  · rw [h, ite_eq_left rfl, star_one, Matrix.one_apply_eq]
  · rw [ite_eq_right fun h' => h (permC_injective π h'), star_zero, Matrix.one_apply_ne h]

theorem permR_conjTranspose_mul_self (π : Equiv.Perm (Fin t)) :
    (permR n q α π)ᴴ * permR n q α π = 1 := mul_eq_one_comm.1 (permR_mul_self_conjTranspose π)

theorem gateCE_permR_mul (e : Edge n) (π : Equiv.Perm (Fin t)) (X : MatR) :
    gateCE t 0 α e (permR n q α π * X) = permR n q α π * gateCE t 0 α e X := by
  rw [gateCE_eq_regionCE_pair]
  refine Rqc.groupTwirl_mul_left _ (fun u => ?_) X
  rw [coe_parRepA_comp_regionRep]
  exact parRep_mul_permR _ π

theorem chanList_permR_mul (l : List (Edge n)) (π : Equiv.Perm (Fin t)) (X : MatR) :
    chanList t 0 α l (permR n q α π * X) = permR n q α π * chanList t 0 α l X := by
  induction l generalizing X with
  | nil => rw [chanList_nil, chanList_nil]
  | cons e l ih => rw [chanList_cons, chanList_cons, gateCE_permR_mul, ih]

/-- `ρ ≤ q^(2t) depol {i} ρ`. -/
theorem posSemidef_index_depol (hq : 1 ≤ q) (i : Fin n) {ρ : MatR} (hρ : ρ.PosSemidef) :
    ((q : ℝ) ^ (2 * t) • depol {i} ρ - ρ).PosSemidef := by
  have h := posSemidef_index_depolC hq ((Finset.univ : Finset (Fin t)) ×ˢ ({i} : Finset (Fin n))) hρ
  have hc : Fintype.card (↥((Finset.univ : Finset (Fin t)) ×ˢ ({i} : Finset (Fin n))) → Fin q) = q ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, mul_one]
  have hc2 : ((q ^ t : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ (2 * t) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm t 2]
  rw [hc, hc2] at h
  exact h

/-- The output of a gate does not change when its two sites are exchanged. -/
theorem submatrix_gateCE (e : Edge n) (X : MatR) :
    (gateCE t 0 α e X).submatrix (siteEqv (Equiv.swap e.1.1 e.1.2)) (siteEqv (Equiv.swap e.1.1 e.1.2)) =
      gateCE t 0 α e X := by
  set Y : MatR := gateCE t 0 α e X
  set τ : (PReg n q t 0 × α) ≃ (PReg n q t 0 × α) := siteEqv (Equiv.swap e.1.1 e.1.2)
  let R : MatR :=
    parRep t 0 (embedGate e (siteSwapU q : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)
  have hR : ∀ x w, R x w = if w = τ x then 1 else 0 := fun x w => parRep_siteSwapU_apply e x w
  have hc : R * Y = Y * R :=
    Rqc.inRepCommutant_groupTwirl (haar (Fin q × Fin q)) ((parRepA t 0 α).comp (gateRep e)) X (siteSwapU q)
  ext x y
  have h1 : (R * Y) x (τ y) = Y (τ x) (τ y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ x)]
    · rw [hR, ite_eq_left rfl, one_mul]
    · intro w _ hw
      rw [hR, ite_eq_right hw, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : (Y * R) x (τ y) = Y x y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [hR, ite_eq_left rfl, mul_one]
    · intro w _ hw
      rw [hR, ite_eq_right fun h => hw (τ.injective h).symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Matrix.submatrix_apply, ← h1, hc, h2]

/-- **The two sites of a gate are exchangeable.** -/
theorem vnEntropy_depol_swap {e : Edge n} {V : Finset (Fin n)} (h₁ : e.1.1 ∉ V) (h₂ : e.1.2 ∉ V) (X : MatR) :
    Rqc.vnEntropy (depol (insert e.1.1 V) (gateCE t 0 α e X)) =
      Rqc.vnEntropy (depol (insert e.1.2 V) (gateCE t 0 α e X)) := by
  have hW : ∀ k, Equiv.swap e.1.1 e.1.2 k ∈ insert e.1.2 V ↔ k ∈ insert e.1.1 V := by
    intro k
    by_cases hk1 : k = e.1.1
    · rw [hk1, Equiv.swap_apply_left]
      exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => Finset.mem_insert_self _ _⟩
    · by_cases hk2 : k = e.1.2
      · rw [hk2, Equiv.swap_apply_right, Finset.mem_insert, Finset.mem_insert]
        exact ⟨fun h => (h.elim (fun h => e.2 h) h₁).elim, fun h => (h.elim (fun h => e.2 h.symm) h₂).elim⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Finset.mem_insert, Finset.mem_insert]
        exact ⟨fun h => Or.inr (h.resolve_left hk2), fun h => Or.inr (h.resolve_left hk1)⟩
  have h : (depol (insert e.1.1 V) (gateCE t 0 α e X)).submatrix (siteEqv (Equiv.swap e.1.1 e.1.2))
      (siteEqv (Equiv.swap e.1.1 e.1.2)) = depol (insert e.1.2 V) (gateCE t 0 α e X) := by
    ext x y
    rw [Matrix.submatrix_apply, depol_siteEqv hW, submatrix_gateCE]
  rw [← h, vnEntropy_submatrix]

end StrongKDesign.MatchWeak

end
