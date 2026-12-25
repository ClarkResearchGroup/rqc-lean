import RqcLean.Haar.PauliTwirl
import RqcLean.Pauli.Weyl
import Designs.Model.TwoQueries.CircuitMeasure

/-!
# Strong designs: the Pauli twirl of Haar and of one gate (Lemma 1)

Note `Designs/TwoCopies/note/strong_additive.md` §2, Lemma 1.

* `haarPauliTwirl : HaarPauliTwirl`: the Haar twirl of `X ↦ (U† s U) X (U† t U)†` on the whole register, from
  `Rqc.integral_conj_basis` for the Pauli basis.
* For an edge `e = (i, j)`: `upd e x a` overwrites the two sites of `e`; `embedGate_mul`,
  `conjTranspose_embedGate`, and the block formula `embedGate_mul_mul_apply`
  (`(G_A Y G_B†)_{xy} = (A · Y|_{e-block} · B†)_{x_e y_e}`); `pauli_eq_embedGate_mul`
  (`s = G_{wpair (s_i, s_j)} · s[e:=0]`), `pauli_comm_embedGate` (strings that are the identity on `e` commute with
  gates on `e`), `conj_pauli_embedGate`.
* The two-site Weyl basis `wpair` is an orthogonal unitary basis with completeness (`wpair_zero`,
  `trace_conjTranspose_wpair_mul`, `sum_wpair_mul_mul_conjTranspose`).
* **Lemma 1 for one gate**: `gate_twirl_conj` (`G† s G`) and `gate_twirl_cj` (`G s G†`): the Haar average of
  `(G† s G) X (G† t G)†` is `gateRHS e s t X`, i.e. `0` if `s|_e ≠ t|_e`, `s X t†` if `s|_e = t|_e = 0`, and
  `(q⁴ − 1)⁻¹ ∑_{r ≠ 0} s[e:=r] X t[e:=r]†` otherwise.
* The pair kernel of one gate `pairGate e` on `PString × PString` (`pairGate_stay`, `pairGate_move`,
  `pairGate_kill`), `gateRHS_eq_sum`, the pair-kernel forms `gate_twirl_conj_pair`, `gate_twirl_cj_pair`, and
  `pairGate_diag` (on the diagonal `pairGate` is `gateKernel`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

theorem pauli_eq_pauliStr (s : PString n q) : pauli s = Rqc.pauliStr s := rfl

theorem card_reg_cast (n q : ℕ) : (Fintype.card (Reg n q) : ℂ) = (q : ℂ) ^ n := by
  simp

/-! ## Haar on the whole register -/

theorem haarPauliTwirl : HaarPauliTwirl := by
  intro n q _ hq hn s t X
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have h := Rqc.integral_conj_basis hd (fun s : PString n q => pauli s) 0 Rqc.pauliStr_zero
    (by intro b c; rw [card_reg_cast]; exact Rqc.trace_conjTranspose_pauliStr_mul b c)
    (by intro Y; rw [card_reg_cast]; exact Rqc.sum_pauliStr_mul_mul_conjTranspose Y) s t X
  rw [card_reg_cast] at h
  unfold haarAvgMat
  rw [haar_eq_haarι, h]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (0 : PString n q)]
      · simp [haarKernel, pauli_eq_pauliStr, Rqc.pauliStr_zero]
      · intro b _ hb; simp [haarKernel, hb]
      · simp
    · simp only [hs, ↓reduceIte]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : PString n q))]
      simp only [haarKernel, hs, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.ne_of_mem_erase hb, ↓reduceIte]
      congr 1
      push_cast
      ring
  · simp [hst]

/-- Two-site operators. -/
abbrev M2 (q : ℕ) := Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ

/-! ## Overwriting the two sites of an edge -/

section Gate

variable (e : Edge n)

/-- `x` with its values on the two sites `e = (i, j)` replaced by `a = (a₁, a₂)`. -/
def upd {α : Type*} (x : Fin n → α) (a : α × α) : Fin n → α :=
  fun k => if k = e.1.1 then a.1 else if k = e.1.2 then a.2 else x k

variable {e}

@[simp] theorem upd_fst {α : Type*} (x : Fin n → α) (a : α × α) : upd e x a e.1.1 = a.1 := by
  simp [upd]

@[simp] theorem upd_snd {α : Type*} (x : Fin n → α) (a : α × α) : upd e x a e.1.2 = a.2 := by
  simp [upd, Ne.symm e.2]

theorem upd_off {α : Type*} (x : Fin n → α) (a : α × α) {k : Fin n} (hi : k ≠ e.1.1) (hj : k ≠ e.1.2) :
    upd e x a k = x k := by
  simp [upd, hi, hj]

@[simp] theorem upd_self {α : Type*} (x : Fin n → α) : upd e x (x e.1.1, x e.1.2) = x := by
  funext k
  by_cases hi : k = e.1.1
  · subst hi; simp
  by_cases hj : k = e.1.2
  · subst hj; simp
  exact upd_off x _ hi hj

@[simp] theorem upd_upd {α : Type*} (x : Fin n → α) (a b : α × α) : upd e (upd e x a) b = upd e x b := by
  funext k
  by_cases hi : k = e.1.1
  · subst hi; simp
  by_cases hj : k = e.1.2
  · subst hj; simp
  rw [upd_off _ _ hi hj, upd_off _ _ hi hj, upd_off _ _ hi hj]

theorem upd_eq_iff {α : Type*} (x y : Fin n → α) (a : α × α) :
    upd e x a = y ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) ∧ a = (y e.1.1, y e.1.2) := by
  constructor
  · rintro rfl
    exact ⟨fun k hi hj => (upd_off x a hi hj).symm, by simp⟩
  · rintro ⟨h, rfl⟩
    funext k
    by_cases hi : k = e.1.1
    · subst hi; simp
    by_cases hj : k = e.1.2
    · subst hj; simp
    rw [upd_off _ _ hi hj, h k hi hj]

/-- Summing over the basis vectors that agree with `x` off `e` is summing over their values on `e`. -/
theorem sum_agree_off (x : Reg n q) (g : Reg n q → ℂ) :
    ∑ x', (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = x' k then g x' else 0) =
      ∑ a : Fin q × Fin q, g (upd e x a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x' => (x' e.1.1, x' e.1.2)) (upd e x) (by simp) ?_ ?_ (by simp) ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hi hj
    rw [upd_off x a hi hj]
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    exact (upd_eq_iff x x' _).mpr ⟨hx', rfl⟩
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [(upd_eq_iff x x' _).mpr ⟨hx', rfl⟩]

theorem sum_agree_off' (y : Reg n q) (g : Reg n q → ℂ) :
    ∑ x', (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x' k = y k then g x' else 0) =
      ∑ a : Fin q × Fin q, g (upd e y a) := by
  rw [← sum_agree_off y g]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [eq_comm]

/-! ## Algebra of embedded gates -/

theorem embedGate_apply (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    embedGate e A x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then A (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0 := rfl

theorem agree_upd_iff (x y : Reg n q) (a : Fin q × Fin q) :
    (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → upd e x a k = y k) ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) := by
  refine forall_congr' fun k => imp_congr_right fun hi => imp_congr_right fun hj => ?_
  rw [upd_off x a hi hj]

theorem agree_upd_iff' (x y : Reg n q) (a : Fin q × Fin q) :
    (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = upd e y a k) ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) := by
  refine forall_congr' fun k => imp_congr_right fun hi => imp_congr_right fun hj => ?_
  rw [upd_off y a hi hj]

theorem embedGate_mul (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e A * embedGate e B = embedGate e (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [embedGate_apply, ite_mul, zero_mul]
  rw [sum_agree_off x]
  simp only [agree_upd_iff, upd_fst, upd_snd, mul_ite, mul_zero]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply]

theorem conjTranspose_embedGate (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (embedGate e A)ᴴ = embedGate e Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedGate_apply]
  have : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → y k = x k) ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) :=
    forall_congr' fun k => by simp only [eq_comm]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h, star_zero]

/-- The `e`-block of `Y` at the off-`e` labels of `x` and `y`. -/
def blkE (x y : Reg n q) (Y : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun a b => Y (upd e x a) (upd e y b)

/-- `G_A Y G_B†` acts on the `e`-block of `Y`. -/
theorem embedGate_mul_mul_apply (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (Y : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    (embedGate e A * Y * (embedGate e B)ᴴ) x y =
      (A * blkE (e := e) x y Y * Bᴴ) (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) := by
  rw [conjTranspose_embedGate]
  simp only [Matrix.mul_apply, embedGate_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_agree_off' y]
  simp only [sum_agree_off, upd_fst, upd_snd, blkE, Matrix.of_apply]

/-! ## Pauli strings around an edge -/

theorem weyl_zero' [NeZero q] : weyl q 0 = 1 := Rqc.weyl_zero

/-- the two-site Weyl operator `X^{a₁}Z^{b₁} ⊗ X^{a₂}Z^{b₂}` of a label `r = (r₁, r₂)` -/
def wpair (q : ℕ) (r : (Fin q × Fin q) × (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  weyl q r.1 ⊗ₖ weyl q r.2

theorem prod_split (g : Fin n → ℂ) :
    ∏ k, g k = g e.1.1 * g e.1.2 * ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else g k) := by
  have h : ∀ k, g k = (if k = e.1.1 then g e.1.1 else 1) * (if k = e.1.2 then g e.1.2 else 1) *
      (if k = e.1.1 ∨ k = e.1.2 then 1 else g k) := by
    intro k
    by_cases hi : k = e.1.1
    · subst hi; simp [e.2]
    by_cases hj : k = e.1.2
    · subst hj; simp [hi]
    simp [hi, hj]
  conv_lhs => rw [Finset.prod_congr rfl fun k _ => h k]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

variable [NeZero q]

theorem pauli_upd_left {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0) (x y : Reg n q)
    (a : Fin q × Fin q) :
    pauli z (upd e x a) y = if a = (y e.1.1, y e.1.2) then pauli z (upd e x (y e.1.1, y e.1.2)) y else 0 := by
  split_ifs with h
  · rw [h]
  · simp only [pauli, Matrix.of_apply]
    have h' : a.1 ≠ y e.1.1 ∨ a.2 ≠ y e.1.2 := by
      by_contra hc; push Not at hc; exact h (Prod.ext hc.1 hc.2)
    rcases h' with h' | h'
    · exact Finset.prod_eq_zero (Finset.mem_univ e.1.1) (by simp [hz.1, weyl_zero', h'])
    · exact Finset.prod_eq_zero (Finset.mem_univ e.1.2) (by simp [hz.2, weyl_zero', h'])

theorem pauli_upd_right {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0) (x y : Reg n q)
    (a : Fin q × Fin q) :
    pauli z x (upd e y a) = if a = (x e.1.1, x e.1.2) then pauli z x (upd e y (x e.1.1, x e.1.2)) else 0 := by
  split_ifs with h
  · rw [h]
  · simp only [pauli, Matrix.of_apply]
    have h' : x e.1.1 ≠ a.1 ∨ x e.1.2 ≠ a.2 := by
      by_contra hc; push Not at hc; exact h (Prod.ext hc.1.symm hc.2.symm)
    rcases h' with h' | h'
    · exact Finset.prod_eq_zero (Finset.mem_univ e.1.1) (by simp [hz.1, weyl_zero', h'])
    · exact Finset.prod_eq_zero (Finset.mem_univ e.1.2) (by simp [hz.2, weyl_zero', h'])

theorem embedGate_mul_pauli_apply {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0)
    (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    (embedGate e M * pauli z) x y =
      M (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) * pauli z (upd e x (y e.1.1, y e.1.2)) y := by
  rw [Matrix.mul_apply]
  simp only [embedGate_apply, ite_mul, zero_mul]
  rw [sum_agree_off x]
  simp only [upd_fst, upd_snd]
  rw [Finset.sum_congr rfl fun a _ => by rw [pauli_upd_left hz x y a, mul_ite, mul_zero]]
  rw [Finset.sum_ite_eq']
  simp

theorem pauli_mul_embedGate_apply {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0)
    (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    (pauli z * embedGate e M) x y =
      pauli z x (upd e y (x e.1.1, x e.1.2)) * M (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) := by
  rw [Matrix.mul_apply]
  simp only [embedGate_apply, mul_ite, mul_zero]
  rw [sum_agree_off' y]
  simp only [upd_fst, upd_snd]
  rw [Finset.sum_congr rfl fun a _ => by rw [pauli_upd_right hz x y a, ite_mul, zero_mul]]
  rw [Finset.sum_ite_eq']
  simp

theorem pauli_mix {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0) (x y : Reg n q) :
    pauli z (upd e x (y e.1.1, y e.1.2)) y = pauli z x (upd e y (x e.1.1, x e.1.2)) := by
  simp only [pauli, Matrix.of_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hi : k = e.1.1
  · subst hi; simp [hz.1, weyl_zero']
  by_cases hj : k = e.1.2
  · subst hj; simp [hz.2, weyl_zero']
  rw [upd_off _ _ hi hj, upd_off _ _ hi hj]

/-- A Pauli string that is the identity on `e` commutes with every gate on `e`. -/
theorem pauli_comm_embedGate {z : PString n q} (hz : z e.1.1 = 0 ∧ z e.1.2 = 0)
    (M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    pauli z * embedGate e M = embedGate e M * pauli z := by
  ext x y
  rw [embedGate_mul_pauli_apply hz, pauli_mul_embedGate_apply hz, pauli_mix hz, mul_comm]

theorem upd_zero_spec (s : PString n q) : upd e s 0 e.1.1 = 0 ∧ upd e s 0 e.1.2 = 0 := by simp

/-- `s = s|_e ⊗ s|_{e^c}`: the Pauli string is the gate `wpair (s i, s j)` on `e` times the string with `e`
cleared. -/
theorem pauli_eq_embedGate_mul (s : PString n q) :
    pauli s = embedGate e (wpair q (s e.1.1, s e.1.2)) * pauli (upd e s 0) := by
  ext x y
  rw [embedGate_mul_pauli_apply (upd_zero_spec s)]
  simp only [wpair, Matrix.kroneckerMap_apply, pauli, Matrix.of_apply]
  rw [prod_split (e := e)]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hi : k = e.1.1
  · subst hi; simp [weyl_zero']
  by_cases hj : k = e.1.2
  · subst hj; simp [weyl_zero']
  simp [hi, hj, upd_off _ _ hi hj]

/-- `G_V† s G_V = G_{V† w V} · s|_{e^c}`. -/
theorem conj_pauli_embedGate (V : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (s : PString n q) :
    (embedGate e V)ᴴ * pauli s * embedGate e V =
      embedGate e (Vᴴ * wpair q (s e.1.1, s e.1.2) * V) * pauli (upd e s 0) := by
  rw [pauli_eq_embedGate_mul (e := e) s, conjTranspose_embedGate, Matrix.mul_assoc, Matrix.mul_assoc,
    pauli_comm_embedGate (upd_zero_spec s), ← Matrix.mul_assoc, ← Matrix.mul_assoc, embedGate_mul,
    embedGate_mul]

/-! ## The two-site Weyl basis -/

omit [NeZero q] in
theorem card_pair_cast : (Fintype.card (Fin q × Fin q) : ℂ) = (q : ℂ) ^ 2 := by
  simp [sq]

theorem wpair_zero : wpair q 0 = 1 := by
  simp [wpair, weyl_zero']

theorem trace_conjTranspose_wpair_mul (b c : (Fin q × Fin q) × (Fin q × Fin q)) :
    ((wpair q b)ᴴ * wpair q c).trace = if b = c then (Fintype.card (Fin q × Fin q) : ℂ) else 0 := by
  rw [card_pair_cast, wpair, wpair, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  have h1 : ((weyl q b.1)ᴴ * weyl q c.1).trace = if b.1 = c.1 then (q : ℂ) else 0 :=
    Rqc.trace_conjTranspose_weyl_mul b.1 c.1
  have h2 : ((weyl q b.2)ᴴ * weyl q c.2).trace = if b.2 = c.2 then (q : ℂ) else 0 :=
    Rqc.trace_conjTranspose_weyl_mul b.2 c.2
  rw [h1, h2]
  by_cases hb1 : b.1 = c.1 <;> by_cases hb2 : b.2 = c.2 <;> simp [hb1, hb2, Prod.ext_iff, sq]

theorem sum_wpair_mul_star (x y x' y' : Fin q × Fin q) :
    ∑ b, wpair q b x y * star (wpair q b x' y') = if x = x' ∧ y = y' then (q : ℂ) ^ 2 else 0 := by
  have h : ∀ b : (Fin q × Fin q) × (Fin q × Fin q), wpair q b x y * star (wpair q b x' y') =
      (weyl q b.1 x.1 y.1 * star (weyl q b.1 x'.1 y'.1)) * (weyl q b.2 x.2 y.2 * star (weyl q b.2 x'.2 y'.2)) := by
    intro b
    simp only [wpair, Matrix.kroneckerMap_apply, star_mul']
    ring
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum]
  have h1 : ∑ l, weyl q l x.1 y.1 * star (weyl q l x'.1 y'.1) =
      if x.1 = x'.1 ∧ y.1 = y'.1 then (q : ℂ) else 0 := Rqc.sum_weyl_mul_star x.1 y.1 x'.1 y'.1
  have h2 : ∑ l, weyl q l x.2 y.2 * star (weyl q l x'.2 y'.2) =
      if x.2 = x'.2 ∧ y.2 = y'.2 then (q : ℂ) else 0 := Rqc.sum_weyl_mul_star x.2 y.2 x'.2 y'.2
  rw [h1, h2]
  by_cases a1 : x.1 = x'.1 <;> by_cases a2 : x.2 = x'.2 <;> by_cases a3 : y.1 = y'.1 <;>
    by_cases a4 : y.2 = y'.2 <;> simp [a1, a2, a3, a4, Prod.ext_iff, sq]

theorem sum_wpair_mul_mul_conjTranspose (Y : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ b, wpair q b * Y * (wpair q b)ᴴ =
      ((Fintype.card (Fin q × Fin q) : ℂ) * Y.trace) • (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by
  rw [card_pair_cast]
  exact Rqc.sum_mul_mul_conjTranspose (wpair q) _ sum_wpair_mul_star Y

/-! ## The one-gate twirl -/

omit [NeZero q] in
theorem mul_mul_conjTranspose_mul {ι : Type*} [Fintype ι] (A P B Q X : Matrix ι ι ℂ) :
    A * P * X * (B * Q)ᴴ = A * (P * X * Qᴴ) * Bᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable (e) in
/-- The right-hand side of the one-gate twirl (Lemma 1): `0` if `s|_e ≠ t|_e`, `s X t†` if `s|_e = t|_e = 0`,
and otherwise the average of `s[e:=r] X t[e:=r]†` over the `q⁴ − 1` non-identity two-site labels `r`. -/
def gateRHS (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  if (s e.1.1, s e.1.2) = (t e.1.1, t e.1.2) then
    (if (s e.1.1, s e.1.2) = 0 then pauli s * X * (pauli t)ᴴ
     else ((q : ℂ) ^ 4 - 1)⁻¹ • ∑ r ∈ Finset.univ.erase 0, pauli (upd e s r) * X * (pauli (upd e t r))ᴴ)
  else 0

theorem gate_entry (V : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (s t : PString n q)
    (X : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    ((embedGate e V)ᴴ * pauli s * embedGate e V * X * ((embedGate e V)ᴴ * pauli t * embedGate e V)ᴴ) x y =
      ((Vᴴ * wpair q (s e.1.1, s e.1.2) * V) *
        blkE (e := e) x y (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ) *
        (Vᴴ * wpair q (t e.1.1, t e.1.2) * V)ᴴ) (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) := by
  rw [conj_pauli_embedGate, conj_pauli_embedGate, mul_mul_conjTranspose_mul, embedGate_mul_mul_apply]

theorem pauli_upd_mul (s t : PString n q) (r : (Fin q × Fin q) × (Fin q × Fin q))
    (X : Matrix (Reg n q) (Reg n q) ℂ) :
    pauli (upd e s r) * X * (pauli (upd e t r))ᴴ =
      embedGate e (wpair q r) * (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ) *
        (embedGate e (wpair q r))ᴴ := by
  rw [pauli_eq_embedGate_mul (e := e) (upd e s r), pauli_eq_embedGate_mul (e := e) (upd e t r)]
  simp only [upd_fst, upd_snd, Prod.mk.eta, upd_upd]
  exact mul_mul_conjTranspose_mul _ _ _ _ _

theorem rhs_entry (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    (if (s e.1.1, s e.1.2) = (t e.1.1, t e.1.2) then
      (if (s e.1.1, s e.1.2) = 0 then blkE (e := e) x y (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ)
       else (((q : ℂ) ^ 2) ^ 2 - 1)⁻¹ • ∑ r ∈ Finset.univ.erase 0,
         wpair q r * blkE (e := e) x y (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ) * (wpair q r)ᴴ)
     else 0) (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) = gateRHS e s t X x y := by
  unfold gateRHS
  split_ifs with h1 h2
  · have hs : upd e s 0 = s := by rw [← h2]; exact upd_self s
    have h3 : (t e.1.1, t e.1.2) = 0 := h1 ▸ h2
    have ht : upd e t 0 = t := by rw [← h3]; exact upd_self t
    simp [blkE, hs, ht]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    · ring_nf
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← embedGate_mul_mul_apply, ← pauli_upd_mul]
  · simp

omit [NeZero q] in
theorem two_le_card_pair (hq : 2 ≤ q) : 2 ≤ Fintype.card (Fin q × Fin q) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith

/-- **Lemma 1, one gate, `U† s U` form.** -/
theorem gate_twirl_conj (hq : 2 ≤ q) (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    (Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
      ((embedGate e (u : M2 q))ᴴ * pauli s * embedGate e (u : M2 q) * X *
        ((embedGate e (u : M2 q))ᴴ * pauli t * embedGate e (u : M2 q))ᴴ : Matrix (Reg n q) (Reg n q) ℂ) x y
        ∂haar (Fin q × Fin q)) = gateRHS e s t X := by
  ext x y
  rw [Matrix.of_apply, ← rhs_entry]
  have h := Rqc.integral_conj_basis (two_le_card_pair hq) (wpair q) 0 wpair_zero trace_conjTranspose_wpair_mul
    sum_wpair_mul_mul_conjTranspose (s e.1.1, s e.1.2) (t e.1.1, t e.1.2)
    (blkE (e := e) x y (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ))
  rw [card_pair_cast] at h
  rw [← h, Matrix.of_apply, haar_eq_haarι]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => gate_entry _ s t X x y)

/-- **Lemma 1, one gate, `U s U†` form.** -/
theorem gate_twirl_cj (hq : 2 ≤ q) (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    (Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
      (embedGate e (u : M2 q) * pauli s * (embedGate e (u : M2 q))ᴴ * X *
        (embedGate e (u : M2 q) * pauli t * (embedGate e (u : M2 q))ᴴ)ᴴ : Matrix (Reg n q) (Reg n q) ℂ) x y
        ∂haar (Fin q × Fin q)) = gateRHS e s t X := by
  ext x y
  rw [Matrix.of_apply, ← rhs_entry]
  have h := Rqc.integral_cj_basis (two_le_card_pair hq) (wpair q) 0 wpair_zero trace_conjTranspose_wpair_mul
    sum_wpair_mul_mul_conjTranspose (s e.1.1, s e.1.2) (t e.1.1, t e.1.2)
    (blkE (e := e) x y (pauli (upd e s 0) * X * (pauli (upd e t 0))ᴴ))
  rw [card_pair_cast] at h
  rw [← h, Matrix.of_apply, haar_eq_haarι]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hu : embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ)ᴴ := by
    rw [conjTranspose_embedGate, Matrix.conjTranspose_conjTranspose]
  simp only
  rw [hu, Matrix.conjTranspose_conjTranspose, gate_entry, Matrix.conjTranspose_conjTranspose]

/-! ## The pair kernel of one gate -/

variable (e) in
/-- The one-gate kernel on pairs of strings: `(s, t)` goes to `0` if `s|_e ≠ t|_e`, stays if
`s|_e = t|_e = 0`, and otherwise moves to `(s[e:=r], t[e:=r])` with `r` uniform over the `q⁴ − 1` non-identity
two-site labels. -/
def pairGate : Matrix (PString n q × PString n q) (PString n q × PString n q) ℝ := fun p p' =>
  if p.1 e.1.1 = p.2 e.1.1 ∧ p.1 e.1.2 = p.2 e.1.2 then
    (if p.1 e.1.1 = 0 ∧ p.1 e.1.2 = 0 then (if p' = p then 1 else 0)
     else if (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → p'.1 k = p.1 k ∧ p'.2 k = p.2 k) ∧
         p'.1 e.1.1 = p'.2 e.1.1 ∧ p'.1 e.1.2 = p'.2 e.1.2 ∧ ¬(p'.1 e.1.1 = 0 ∧ p'.1 e.1.2 = 0) then
       1 / ((q : ℝ) ^ 4 - 1)
     else 0)
  else 0

theorem pairGate_stay {s t : PString n q} (h1 : s e.1.1 = t e.1.1 ∧ s e.1.2 = t e.1.2)
    (h2 : s e.1.1 = 0 ∧ s e.1.2 = 0) (p : PString n q × PString n q) :
    pairGate e (s, t) p = if p = (s, t) then 1 else 0 := by
  simp only [pairGate]; rw [ite_eq_left h1, ite_eq_left h2]

theorem pairGate_move {s t : PString n q} (h1 : s e.1.1 = t e.1.1 ∧ s e.1.2 = t e.1.2)
    (h2 : ¬(s e.1.1 = 0 ∧ s e.1.2 = 0)) (p : PString n q × PString n q) :
    pairGate e (s, t) p =
      if (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → p.1 k = s k ∧ p.2 k = t k) ∧
         p.1 e.1.1 = p.2 e.1.1 ∧ p.1 e.1.2 = p.2 e.1.2 ∧ ¬(p.1 e.1.1 = 0 ∧ p.1 e.1.2 = 0) then
       1 / ((q : ℝ) ^ 4 - 1) else 0 := by
  simp only [pairGate]; rw [ite_eq_left h1, ite_eq_right h2]

theorem pairGate_kill {s t : PString n q} (h1 : ¬(s e.1.1 = t e.1.1 ∧ s e.1.2 = t e.1.2))
    (p : PString n q × PString n q) : pairGate e (s, t) p = 0 := by
  simp only [pairGate]; rw [ite_eq_right h1]

theorem gateRHS_eq_sum (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    gateRHS e s t X =
      ∑ p : PString n q × PString n q, ((pairGate e (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ) := by
  unfold gateRHS
  by_cases h1 : s e.1.1 = t e.1.1 ∧ s e.1.2 = t e.1.2
  · have h1' : (s e.1.1, s e.1.2) = (t e.1.1, t e.1.2) := by rw [h1.1, h1.2]
    rw [ite_eq_left h1']
    by_cases h2 : s e.1.1 = 0 ∧ s e.1.2 = 0
    · have h2' : (s e.1.1, s e.1.2) = 0 := by rw [h2.1, h2.2]; rfl
      rw [ite_eq_left h2', Finset.sum_eq_single (s, t)]
      · simp [pairGate_stay h1 h2]
      · intro p _ hp
        simp [pairGate_stay h1 h2, hp]
      · simp
    · have h2' : (s e.1.1, s e.1.2) ≠ 0 := fun h => h2 (Prod.mk_eq_zero.mp h)
      rw [ite_eq_right h2']
      have hterm : ∀ p : PString n q × PString n q,
          ((pairGate e (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ) =
            if (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → p.1 k = s k ∧ p.2 k = t k) ∧
              p.1 e.1.1 = p.2 e.1.1 ∧ p.1 e.1.2 = p.2 e.1.2 ∧ ¬(p.1 e.1.1 = 0 ∧ p.1 e.1.2 = 0) then
              ((q : ℂ) ^ 4 - 1)⁻¹ • (pauli p.1 * X * (pauli p.2)ᴴ) else 0 := by
        intro p
        rw [pairGate_move h1 h2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_filter, ← Finset.smul_sum]
      congr 1
      refine Finset.sum_nbij' (fun r => (upd e s r, upd e t r)) (fun p => (p.1 e.1.1, p.1 e.1.2))
        ?_ ?_ ?_ ?_ ?_
      · intro r hr
        have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd_fst, upd_snd]
        exact ⟨fun k hi hj => ⟨upd_off _ _ hi hj, upd_off _ _ hi hj⟩, fun hab => hr0 (Prod.ext hab.1 hab.2)⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        exact hp.2.2.2 (Prod.mk_eq_zero.mp h0)
      · intro r _
        simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine Prod.ext ?_ ?_
        · exact (upd_eq_iff s p.1 _).mpr ⟨fun k hi hj => (hp.1 k hi hj).1.symm, rfl⟩
        · exact (upd_eq_iff t p.2 _).mpr ⟨fun k hi hj => (hp.1 k hi hj).2.symm, by rw [hp.2.1, hp.2.2.1]⟩
      · intro r _
        rfl
  · have h1' : (s e.1.1, s e.1.2) ≠ (t e.1.1, t e.1.2) := fun h => h1 (Prod.mk.inj h)
    rw [ite_eq_right h1']
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [pairGate_kill h1]

/-- **Lemma 1 (one gate, `U† s U`), pair-kernel form.** -/
theorem gate_twirl_conj_pair (hq : 2 ≤ q) (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    (Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
      ((embedGate e (u : M2 q))ᴴ * pauli s * embedGate e (u : M2 q) * X *
        ((embedGate e (u : M2 q))ᴴ * pauli t * embedGate e (u : M2 q))ᴴ : Matrix (Reg n q) (Reg n q) ℂ) x y
        ∂haar (Fin q × Fin q)) =
      ∑ p : PString n q × PString n q, ((pairGate e (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ) := by
  rw [gate_twirl_conj hq, gateRHS_eq_sum]

/-- **Lemma 1 (one gate, `U s U†`), pair-kernel form.** -/
theorem gate_twirl_cj_pair (hq : 2 ≤ q) (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    (Matrix.of fun x y => ∫ u : UG (Fin q × Fin q),
      (embedGate e (u : M2 q) * pauli s * (embedGate e (u : M2 q))ᴴ * X *
        (embedGate e (u : M2 q) * pauli t * (embedGate e (u : M2 q))ᴴ)ᴴ : Matrix (Reg n q) (Reg n q) ℂ) x y
        ∂haar (Fin q × Fin q)) =
      ∑ p : PString n q × PString n q, ((pairGate e (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ) := by
  rw [gate_twirl_cj hq, gateRHS_eq_sum]

/-- On the diagonal the pair kernel is the gate kernel. -/
theorem pairGate_diag (s : PString n q) (p : PString n q × PString n q) :
    pairGate e (s, s) p = if p.1 = p.2 then gateKernel e s p.1 else 0 := by
  obtain ⟨s', t'⟩ := p
  simp only [pairGate, gateKernel, and_self, ite_true]
  by_cases hst : s' = t'
  · subst hst
    simp only [ite_true, Prod.mk.injEq, and_self, true_and]
  · simp only [hst, ite_false]
    split_ifs with h2 h3 h4 <;> try rfl
    · exact absurd ((Prod.mk.inj h3).1.trans (Prod.mk.inj h3).2.symm) hst
    · exfalso
      refine hst (funext fun k => ?_)
      by_cases hi : k = e.1.1
      · subst hi; exact h4.2.1
      by_cases hj : k = e.1.2
      · subst hj; exact h4.2.2.1
      exact (h4.1 k hi hj).1.trans (h4.1 k hi hj).2.symm

end Gate

end StrongDesign
