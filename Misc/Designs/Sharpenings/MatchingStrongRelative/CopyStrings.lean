import Designs.Strong.Relative.DegreeDecay.Matchings.LayerNorm
import RqcLean.Haar.Weingarten.FormulaIndex
import RqcLean.Pauli.Weyl
import Designs.Model.TwoQueries.GateTwirl

/-!
# Pauli strings on `j` copies of the register

An operator on `j` copies of `n` sites is expanded in tensor products of Weyl operators, one for each copy and each site.
A site is excited in such a string if the string is not the identity there in every copy.

## Main definitions

* `copyPauli s`, `coef X s`: the strings and the coefficients of `X`.
* `copySupp s x`: the copies in which `s` is not the identity at the site `x`. `excited s`: the excited sites.
* `Covers s`: in every copy some site is excited.
* `lowOps n q j J`: the span of the strings with at most `J` excited sites.
* `nearPerm n q j J`: the span of the operators `π X`, `π` a permutation of the copies and `X ∈ lowOps n q j J`.

## Main results

* `hsRe_eq_sum_coef`: the pairing in terms of the coefficients.
* `layT_permOpι_mul`: a layer commutes with the permutations of the copies.
* `layT_mem_lowOps`: a layer at most doubles the number of excited sites.
* `sameOff_of_coef_edgeT_ne_zero`: an averaged gate keeps the sites off its pair, and the copies in which the string is the
  identity on the pair.
* `coef_conjGate`: the conjugation by one gate in terms of the coefficients. `edgeT_diagOp`: an averaged gate commutes with
  multiplication of the coefficients by functions of the data that it keeps.
* **`trace_permOpι_mul_of_isTraceless`**: a traceless operator is orthogonal to `π · copyPauli s` if `s` is the identity
  in some copy.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (layT matchMean edgeT)
open Rqc (hsRe)
open Rqc.Weingarten (IsTraceless permOpι)

variable {n q j : ℕ}

/-- The tensor product of the Pauli strings `s c` over the copies `c`. -/
def copyPauli (s : Fin j → PString n q) : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  Matrix.of fun I J => ∏ c, pauli (s c) (I c) (J c)

theorem copyPauli_apply (s : Fin j → PString n q) (I J : Fin j → Reg n q) :
    copyPauli s I J = ∏ c, pauli (s c) (I c) (J c) := rfl

/-! ## Tensor products over the copies -/

/-- The tensor product of the matrices `A c` over the copies `c`. -/
def copyKron (A : Fin j → Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  Matrix.of fun I J => ∏ c, A c (I c) (J c)

theorem copyPauli_eq_copyKron (s : Fin j → PString n q) : copyPauli s = copyKron fun c => pauli (s c) := rfl

theorem rCopy_eq_copyKron (V : Matrix (Reg n q) (Reg n q) ℂ) : rCopy j V = copyKron fun _ => V := rfl

theorem copyKron_mul (A B : Fin j → Matrix (Reg n q) (Reg n q) ℂ) :
    copyKron A * copyKron B = copyKron fun c => A c * B c := by
  ext I J
  simp only [Matrix.mul_apply, copyKron, Matrix.of_apply]
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun c K => A c (I c) K * B c K (J c))).symm

theorem conjTranspose_copyKron (A : Fin j → Matrix (Reg n q) (Reg n q) ℂ) :
    (copyKron A)ᴴ = copyKron fun c => (A c)ᴴ := by
  ext I J
  simp [copyKron, Matrix.conjTranspose_apply, star_prod]

theorem trace_copyKron (A : Fin j → Matrix (Reg n q) (Reg n q) ℂ) : (copyKron A).trace = ∏ c, (A c).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, copyKron, Matrix.of_apply]
  exact (Fintype.prod_sum (fun c K => A c K K)).symm

/-! ## Orthogonality and completeness -/

theorem trace_pauli_mul [NeZero q] (s t : PString n q) :
    ((pauli s)ᴴ * pauli t).trace = if s = t then (q : ℂ) ^ n else 0 :=
  Rqc.trace_conjTranspose_pauliStr_mul s t

theorem trace_copyPauli_mul [NeZero q] (s t : Fin j → PString n q) :
    ((copyPauli s)ᴴ * copyPauli t).trace = if s = t then (q : ℂ) ^ (n * j) else 0 := by
  have h0 : ((copyPauli s)ᴴ * copyPauli t).trace = ∏ c, ((pauli (s c))ᴴ * pauli (t c)).trace := by
    rw [copyPauli_eq_copyKron, copyPauli_eq_copyKron, conjTranspose_copyKron, copyKron_mul, trace_copyKron]
  rw [h0, Finset.prod_congr rfl fun c _ => trace_pauli_mul (s c) (t c), Fintype.prod_ite_zero]
  by_cases h : s = t
  · have h' : ∀ c, s c = t c := fun c => congrFun h c
    rw [ite_eq_left h, ite_eq_left h', Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · have h' : ¬ ∀ c, s c = t c := fun h' => h (funext h')
    rw [ite_eq_right h, ite_eq_right h']

theorem sum_copyPauli_mul_star [NeZero q] (x y x' y' : Fin j → Reg n q) :
    ∑ s : Fin j → PString n q, copyPauli s x y * star (copyPauli s x' y') =
      if x = x' ∧ y = y' then (q : ℂ) ^ (n * j) else 0 := by
  have h1 : ∀ s : Fin j → PString n q, copyPauli s x y * star (copyPauli s x' y') =
      ∏ c, (pauli (s c) (x c) (y c) * star (pauli (s c) (x' c) (y' c))) := by
    intro s
    simp only [copyPauli, Matrix.of_apply]
    rw [star_prod, Finset.prod_mul_distrib]
  have h2 : ∀ c, ∑ l : PString n q, pauli l (x c) (y c) * star (pauli l (x' c) (y' c)) =
      if x c = x' c ∧ y c = y' c then (q : ℂ) ^ n else 0 := fun c => Rqc.sum_pauliStr_mul_star _ _ _ _
  rw [Finset.sum_congr rfl fun s _ => h1 s,
    ← Fintype.prod_sum (fun c (l : PString n q) => pauli l (x c) (y c) * star (pauli l (x' c) (y' c))),
    Finset.prod_congr rfl fun c _ => h2 c, Fintype.prod_ite_zero]
  by_cases h : x = x' ∧ y = y'
  · have h' : ∀ c, x c = x' c ∧ y c = y' c := fun c => ⟨congrFun h.1 c, congrFun h.2 c⟩
    rw [ite_eq_left h, ite_eq_left h', Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · have h' : ¬ ∀ c, x c = x' c ∧ y c = y' c := fun h' => h ⟨funext fun c => (h' c).1, funext fun c => (h' c).2⟩
    rw [ite_eq_right h, ite_eq_right h']

/-! ## The coefficients -/

/-- The coefficient of `X` at the string `s`. -/
def coef (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (s : Fin j → PString n q) : ℂ :=
  ((copyPauli s)ᴴ * X).trace / (q : ℂ) ^ (n * j)

theorem coef_add (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (s : Fin j → PString n q) :
    coef (X + Y) s = coef X s + coef Y s := by
  simp only [coef, Matrix.mul_add, Matrix.trace_add, add_div]

theorem coef_smul (a : ℂ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (s : Fin j → PString n q) :
    coef (a • X) s = a * coef X s := by
  simp only [coef, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem coef_sum {β : Type*} (S : Finset β) (F : β → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)
    (s : Fin j → PString n q) : coef (∑ b ∈ S, F b) s = ∑ b ∈ S, coef (F b) s := by
  simp only [coef, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div]

theorem cast_pow_ne_zero (hq : 1 ≤ q) (m : ℕ) : (q : ℂ) ^ m ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))

theorem coef_copyPauli (hq : 1 ≤ q) (s t : Fin j → PString n q) :
    coef (copyPauli s) t = if s = t then 1 else 0 := by
  have : NeZero q := ⟨by omega⟩
  have h0 : coef (copyPauli s) t = (if t = s then (q : ℂ) ^ (n * j) else 0) / (q : ℂ) ^ (n * j) := by
    rw [coef, trace_copyPauli_mul]
  rw [h0]
  by_cases h : s = t
  · have h' : t = s := h.symm
    rw [ite_eq_left h, ite_eq_left h', div_self (cast_pow_ne_zero hq _)]
  · have h' : ¬ t = s := fun h' => h h'.symm
    rw [ite_eq_right h, ite_eq_right h', zero_div]

theorem sum_coef_smul (hq : 1 ≤ q) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    ∑ s, coef X s • copyPauli s = X := by
  have : NeZero q := ⟨by omega⟩
  have h : ∑ s : Fin j → PString n q, ((copyPauli s)ᴴ * X).trace • copyPauli s = (q : ℂ) ^ (n * j) • X :=
    Rqc.sum_trace_smul (fun s : Fin j → PString n q => copyPauli s) ((q : ℂ) ^ (n * j)) sum_copyPauli_mul_star X
  have h1 : ∀ s : Fin j → PString n q, coef X s • copyPauli s =
      ((q : ℂ) ^ (n * j))⁻¹ • (((copyPauli s)ᴴ * X).trace • copyPauli s) := fun s => by
    rw [smul_smul, coef, div_eq_inv_mul]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.smul_sum, h, smul_smul,
    inv_mul_cancel₀ (cast_pow_ne_zero hq _), one_smul]

theorem ext_coef (hq : 1 ≤ q) {X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (h : ∀ s, coef X s = coef Y s) :
    X = Y := by
  rw [← sum_coef_smul hq X, ← sum_coef_smul hq Y]
  exact Finset.sum_congr rfl fun s _ => by rw [h s]

theorem coef_sum_smul (hq : 1 ≤ q) (a : (Fin j → PString n q) → ℂ) (t : Fin j → PString n q) :
    coef (∑ s, a s • copyPauli s) t = a t := by
  have h : ∀ s, coef (a s • copyPauli s) t = if s = t then a s else 0 := fun s => by
    rw [coef_smul, coef_copyPauli hq, mul_ite, mul_one, mul_zero]
  rw [coef_sum, Finset.sum_congr rfl fun s _ => h s, Finset.sum_ite_eq' Finset.univ t a, ite_eq_left (Finset.mem_univ t)]

/-- A linear map in terms of the coefficients. -/
theorem coef_map (hq : 1 ≤ q)
    (L : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (t : Fin j → PString n q) :
    coef (L X) t = ∑ s, coef X s * coef (L (copyPauli s)) t := by
  have h : L X = ∑ s, coef X s • L (copyPauli s) := by
    conv_lhs => rw [← sum_coef_smul hq X]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul L _ _
  rw [h, coef_sum]
  exact Finset.sum_congr rfl fun s _ => coef_smul _ _ _

theorem hsRe_eq_sum_coef (hq : 1 ≤ q) (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe X Y = (q : ℝ) ^ (n * j) * ∑ s, (star (coef X s) * coef Y s).re := by
  have hP : ∀ s, (Xᴴ * copyPauli s).trace = (q : ℂ) ^ (n * j) * star (coef X s) := fun s => by
    have h : ((copyPauli s)ᴴ * X).trace = coef X s * (q : ℂ) ^ (n * j) :=
      (div_mul_cancel₀ _ (cast_pow_ne_zero hq _)).symm
    have h' : (Xᴴ * copyPauli s).trace = star (((copyPauli s)ᴴ * X).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h', h, star_mul', star_pow, star_natCast, mul_comm]
  have h1 : (Xᴴ * Y).trace = ∑ s, (q : ℂ) ^ (n * j) * (star (coef X s) * coef Y s) := by
    conv_lhs => rw [← sum_coef_smul hq Y]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, hP s, smul_eq_mul]
    ring
  have h2 : (q : ℂ) ^ (n * j) = (((q : ℝ) ^ (n * j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hsRe, h1, ← Finset.mul_sum, h2, Complex.re_ofReal_mul, Complex.re_sum]

theorem hsN_eq_sum_coef (hq : 1 ≤ q) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN X = (q : ℝ) ^ (n * j) * ∑ s, ‖coef X s‖ ^ 2 := by
  have h : hsN X = (q : ℝ) ^ (n * j) * ∑ s, (star (coef X s) * coef X s).re := hsRe_eq_sum_coef hq X X
  rw [h]
  refine congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_)
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

section Supports

variable [NeZero q]

/-- The copies in which `s` is not the identity at the site `x`. -/
def copySupp (s : Fin j → PString n q) (x : Fin n) : Finset (Fin j) := Finset.univ.filter fun c => s c x ≠ 0

/-- The sites at which `s` is not the identity. -/
def excited (s : Fin j → PString n q) : Finset (Fin n) := Finset.univ.filter fun x => (copySupp s x).Nonempty

/-- In every copy `s` is not the identity at some site. -/
def Covers (s : Fin j → PString n q) : Prop := ∀ c, ∃ x, s c x ≠ 0

/-- The span of the strings with at most `J` excited sites. -/
def lowOps (n q j J : ℕ) [NeZero q] : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) where
  carrier := {X | ∀ s, J < (excited s).card → coef X s = 0}
  add_mem' := by
    intro X Y hX hY s hs
    rw [coef_add, hX s hs, hY s hs, add_zero]
  zero_mem' := by
    intro s _
    simp [coef]
  smul_mem' := by
    intro a X hX s hs
    rw [coef_smul, hX s hs, mul_zero]

theorem mem_lowOps {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} :
    X ∈ lowOps n q j J ↔ ∀ s, J < (excited s).card → coef X s = 0 := Iff.rfl

theorem lowOps_mono {J J' : ℕ} (h : J ≤ J') : lowOps n q j J ≤ lowOps n q j J' :=
  fun _ hX s hs => hX s (h.trans_lt hs)

theorem mem_copySupp {s : Fin j → PString n q} {x : Fin n} {c : Fin j} : c ∈ copySupp s x ↔ s c x ≠ 0 := by
  rw [copySupp, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

theorem mem_excited {s : Fin j → PString n q} {x : Fin n} : x ∈ excited s ↔ ∃ c, s c x ≠ 0 := by
  rw [excited, Finset.mem_filter]
  exact ⟨fun h => h.2.imp fun c hc => mem_copySupp.1 hc,
    fun h => ⟨Finset.mem_univ x, h.imp fun c hc => mem_copySupp.2 hc⟩⟩

/-- The operators near the permutations of the copies. -/
def nearPerm (n q j J : ℕ) [NeZero q] : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :=
  ⨆ π : Equiv.Perm (Fin j), (lowOps n q j J).map (LinearMap.mulLeft ℂ (permOpι (Reg n q) π))

/-- The sums of `π (w π)`, as a subspace. -/
def permSums (n q j J : ℕ) [NeZero q] : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) where
  carrier := {X | ∃ w : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
    (∀ π, w π ∈ lowOps n q j J) ∧ ∑ π, permOpι (Reg n q) π * w π = X}
  add_mem' := by
    rintro X Y ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    refine ⟨fun π => w π + w' π, fun π => Submodule.add_mem _ (hw π) (hw' π), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => Matrix.mul_add _ _ _
  zero_mem' :=
    ⟨fun _ => 0, fun _ => Submodule.zero_mem _, Finset.sum_eq_zero fun _ _ => Matrix.mul_zero _⟩
  smul_mem' := by
    rintro a X ⟨w, hw, rfl⟩
    refine ⟨fun π => a • w π, fun π => Submodule.smul_mem _ _ (hw π), ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun π _ => Matrix.mul_smul _ _ _

theorem mem_permSums {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} :
    X ∈ permSums n q j J ↔ ∃ w : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      (∀ π, w π ∈ lowOps n q j J) ∧ ∑ π, permOpι (Reg n q) π * w π = X := Iff.rfl

theorem mem_nearPerm {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} :
    X ∈ nearPerm n q j J ↔ ∃ w : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      (∀ π, w π ∈ lowOps n q j J) ∧ ∑ π, permOpι (Reg n q) π * w π = X := by
  constructor
  · intro hX
    have hle : nearPerm n q j J ≤ permSums n q j J := by
      refine iSup_le fun π => fun Z hZ => ?_
      obtain ⟨Y, hY, hYZ⟩ := Submodule.mem_map.1 hZ
      have hZ' : permOpι (Reg n q) π * Y = Z := hYZ
      refine mem_permSums.2 ⟨fun τ => if τ = π then Y else 0, fun τ => ?_, ?_⟩
      · show (if τ = π then Y else 0) ∈ lowOps n q j J
        by_cases h : τ = π
        · rw [ite_eq_left h]
          exact hY
        · rw [ite_eq_right h]
          exact Submodule.zero_mem _
      · show ∑ τ, permOpι (Reg n q) τ * (if τ = π then Y else 0) = Z
        rw [← hZ', Finset.sum_eq_single π (fun τ _ hτ => by rw [ite_eq_right hτ, Matrix.mul_zero])
          (fun h => absurd (Finset.mem_univ π) h), ite_eq_left rfl]
    exact mem_permSums.1 (hle hX)
  · rintro ⟨w, hw, rfl⟩
    refine Submodule.sum_mem _ fun π _ => ?_
    exact Submodule.mem_iSup_of_mem π (Submodule.mem_map.2 ⟨w π, hw π, rfl⟩)

/-! ## One gate on two-site Weyl operators -/

omit [NeZero q] in
/-- The matrix element of the conjugation by `V` between two-site Weyl operators. -/
def gateCoef (V : M2 q) (b a : (Fin q × Fin q) × (Fin q × Fin q)) : ℂ :=
  ((wpair q b)ᴴ * (V * wpair q a * Vᴴ)).trace / (q : ℂ) ^ 2

theorem gateCoef_zero_left {V : M2 q} (hV : V ∈ Matrix.unitaryGroup (Fin q × Fin q) ℂ)
    {a : (Fin q × Fin q) × (Fin q × Fin q)} (ha : a ≠ 0) : gateCoef V 0 a = 0 := by
  have h := trace_conjTranspose_wpair_mul (q := q) 0 a
  rw [wpair_zero, Matrix.conjTranspose_one, Matrix.one_mul, ite_eq_right (Ne.symm ha)] at h
  rw [gateCoef, wpair_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hV, Matrix.one_mul, h, zero_div]

theorem gateCoef_zero_right {V : M2 q} (hV : V ∈ Matrix.unitaryGroup (Fin q × Fin q) ℂ)
    {b : (Fin q × Fin q) × (Fin q × Fin q)} (hb : b ≠ 0) : gateCoef V b 0 = 0 := by
  have h := trace_conjTranspose_wpair_mul (q := q) b 0
  rw [wpair_zero, ite_eq_right hb] at h
  rw [gateCoef, wpair_zero, Matrix.mul_one, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hV, h, zero_div]

theorem gateCoef_zero_zero {V : M2 q} (hV : V ∈ Matrix.unitaryGroup (Fin q × Fin q) ℂ) : gateCoef V 0 0 = 1 := by
  rw [gateCoef, wpair_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hV, Matrix.trace_one, card_pair_cast,
    div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q)))]

omit [NeZero q] in
theorem embedGate_sum_smul {β : Type*} [Fintype β] (e : Edge n) (f : β → ℂ) (W : β → M2 q) :
    embedGate e (∑ r, f r • W r) = ∑ r, f r • embedGate e (W r) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, embedGate_apply]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-- The conjugation of a Pauli string by a gate changes only its two labels on the pair. -/
theorem conj_pauli_eq_sum (e : Edge n) (V : M2 q) (a : PString n q) :
    embedGate e V * pauli a * (embedGate e V)ᴴ =
      ∑ r, gateCoef V r (a e.1.1, a e.1.2) • pauli (upd e a r) := by
  have h1 : embedGate e V * pauli a * (embedGate e V)ᴴ =
      embedGate e (V * wpair q (a e.1.1, a e.1.2) * Vᴴ) * pauli (upd e a 0) := by
    calc embedGate e V * pauli a * (embedGate e V)ᴴ
        = embedGate e V * (embedGate e (wpair q (a e.1.1, a e.1.2)) * pauli (upd e a 0)) * embedGate e Vᴴ := by
          rw [← pauli_eq_embedGate_mul (e := e) a, conjTranspose_embedGate]
      _ = embedGate e V * embedGate e (wpair q (a e.1.1, a e.1.2)) * (pauli (upd e a 0) * embedGate e Vᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = embedGate e V * embedGate e (wpair q (a e.1.1, a e.1.2)) * (embedGate e Vᴴ * pauli (upd e a 0)) := by
          rw [pauli_comm_embedGate (upd_zero_spec a)]
      _ = embedGate e V * embedGate e (wpair q (a e.1.1, a e.1.2)) * embedGate e Vᴴ * pauli (upd e a 0) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [embedGate_mul, embedGate_mul]
  have h2 : V * wpair q (a e.1.1, a e.1.2) * Vᴴ = ∑ r, gateCoef V r (a e.1.1, a e.1.2) • wpair q r := by
    refine (Rqc.eq_inv_smul_sum_trace_smul (wpair q) ((q : ℂ) ^ 2)
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))) sum_wpair_mul_star
      (V * wpair q (a e.1.1, a e.1.2) * Vᴴ)).trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, gateCoef, div_eq_inv_mul]
  rw [h1, h2, embedGate_sum_smul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h3 := pauli_eq_embedGate_mul (e := e) (upd e a r)
  simp only [upd_fst, upd_snd, upd_upd] at h3
  rw [Matrix.smul_mul]
  exact congrArg (fun Z => gateCoef V r (a e.1.1, a e.1.2) • Z) h3.symm

omit [NeZero q] in
/-- The factor of one copy: the matrix element of the conjugation by a gate on `e` between Pauli strings. -/
def stepCoef (e : Edge n) (V : M2 q) (b a : PString n q) : ℂ :=
  if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = b k then gateCoef V (b e.1.1, b e.1.2) (a e.1.1, a e.1.2) else 0

theorem trace_pauli_conj (e : Edge n) (V : M2 q) (a b : PString n q) :
    ((pauli b)ᴴ * (embedGate e V * pauli a * (embedGate e V)ᴴ)).trace = (q : ℂ) ^ n * stepCoef e V b a := by
  have h1 : ∀ r, ((pauli b)ᴴ * (gateCoef V r (a e.1.1, a e.1.2) • pauli (upd e a r))).trace =
      if b = upd e a r then (q : ℂ) ^ n * gateCoef V r (a e.1.1, a e.1.2) else 0 := fun r => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauli_mul, mul_ite, mul_zero, mul_comm]
  rw [conj_pauli_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_congr rfl fun r _ => h1 r]
  by_cases hab : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = b k
  · have h2 : ∀ r, b = upd e a r ↔ r = (b e.1.1, b e.1.2) := fun r =>
      ⟨fun h => ((upd_eq_iff a b r).1 h.symm).2, fun h => ((upd_eq_iff a b r).2 ⟨hab, h⟩).symm⟩
    have h3 : stepCoef e V b a = gateCoef V (b e.1.1, b e.1.2) (a e.1.1, a e.1.2) := ite_eq_left hab
    rw [h3, Finset.sum_eq_single (b e.1.1, b e.1.2)]
    · exact ite_eq_left ((h2 _).2 rfl)
    · exact fun r _ hr => ite_eq_right fun h => hr ((h2 r).1 h)
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h3 : stepCoef e V b a = 0 := ite_eq_right hab
    rw [h3, mul_zero]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right fun h => hab ((upd_eq_iff a b r).1 h.symm).1

theorem pair_eq_zero_iff {x y : Fin q × Fin q} : (x, y) = 0 ↔ x = 0 ∧ y = 0 :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- A gate keeps the sites off its pair, and it keeps the identity on the pair. -/
theorem of_stepCoef_ne_zero {e : Edge n} {V : M2 q} (hV : V ∈ Matrix.unitaryGroup (Fin q × Fin q) ℂ)
    {a b : PString n q} (h : stepCoef e V b a ≠ 0) : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = b k) ∧
      ((a e.1.1 = 0 ∧ a e.1.2 = 0) ↔ (b e.1.1 = 0 ∧ b e.1.2 = 0)) := by
  by_cases hab : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = b k
  · have h3 : stepCoef e V b a = gateCoef V (b e.1.1, b e.1.2) (a e.1.1, a e.1.2) := ite_eq_left hab
    rw [h3] at h
    refine ⟨hab, fun ha => ?_, fun hb => ?_⟩
    · by_contra hb
      have ha' : (a e.1.1, a e.1.2) = 0 := pair_eq_zero_iff.2 ha
      have hb' : (b e.1.1, b e.1.2) ≠ 0 := fun hb' => hb (pair_eq_zero_iff.1 hb')
      rw [ha'] at h
      exact h (gateCoef_zero_right hV hb')
    · by_contra ha
      have hb' : (b e.1.1, b e.1.2) = 0 := pair_eq_zero_iff.2 hb
      have ha' : (a e.1.1, a e.1.2) ≠ 0 := fun ha' => ha (pair_eq_zero_iff.1 ha')
      rw [hb'] at h
      exact h (gateCoef_zero_left hV ha')
  · have h3 : stepCoef e V b a = 0 := ite_eq_right hab
    exact absurd h3 h

/-! ## One gate on strings on `j` copies -/

omit [NeZero q] in
/-- The conjugation of an operator on `j` copies by a gate on the pair `e`. -/
def conjGate (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (u : UG (Fin q × Fin q)) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * X *
    (rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ

omit [NeZero q] in
theorem continuous_conjGate (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Continuous (conjGate e X) :=
  Rqc.continuous_conj_rep ((rCopyRep j (Reg n q)).comp (gateRep e)) X

omit [NeZero q] in
theorem edgeT_eq_mint (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    edgeT q j e X = Rqc.mint (haar (Fin q × Fin q)) (conjGate e X) := rfl

omit [NeZero q] in
theorem isHSProjection_edgeT (e : Edge n) : Rqc.IsHSProjection (edgeT q j e) :=
  Rqc.isHSProjection_groupTwirl _ _

omit [NeZero q] in
theorem coef_edgeT (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (t : Fin j → PString n q) :
    coef (edgeT q j e X) t = ∫ u : UG (Fin q × Fin q), coef (conjGate e X u) t ∂haar (Fin q × Fin q) := by
  have h1 : ((copyPauli t)ᴴ * edgeT q j e X).trace =
      ∫ u : UG (Fin q × Fin q), ((copyPauli t)ᴴ * conjGate e X u).trace ∂haar (Fin q × Fin q) := by
    rw [edgeT_eq_mint, Rqc.mint_mul_left _ (continuous_conjGate e X),
      Rqc.trace_mint (continuous_const.matrix_mul (continuous_conjGate e X))]
  have h2 : coef (edgeT q j e X) t =
      (∫ u : UG (Fin q × Fin q), ((copyPauli t)ᴴ * conjGate e X u).trace ∂haar (Fin q × Fin q)) /
        (q : ℂ) ^ (n * j) := by
    rw [coef, h1]
  exact h2.trans (integral_div _ _).symm

theorem coef_conjGate_copyPauli (e : Edge n) (u : UG (Fin q × Fin q)) (s t : Fin j → PString n q) :
    coef (conjGate e (copyPauli s) u) t =
      ∏ c, stepCoef e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (t c) (s c) := by
  have h0 : ((copyPauli t)ᴴ * conjGate e (copyPauli s) u).trace =
      ∏ c, ((pauli (t c))ᴴ * (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * pauli (s c) *
        (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ)).trace := by
    unfold conjGate
    rw [copyPauli_eq_copyKron t, copyPauli_eq_copyKron s, rCopy_eq_copyKron, conjTranspose_copyKron,
      conjTranspose_copyKron, copyKron_mul, copyKron_mul, copyKron_mul, trace_copyKron]
  have h1 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin j)) = Finset.univ) fun c _ =>
    trace_pauli_conj e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (s c) (t c)
  rw [coef, h0, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_div_cancel_left₀ _ (cast_pow_ne_zero (Nat.pos_of_ne_zero (NeZero.ne q)) _)]

/-- The conjugation by one gate in terms of the coefficients. -/
theorem coef_conjGate (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (u : UG (Fin q × Fin q))
    (t : Fin j → PString n q) : coef (conjGate e X u) t =
      ∑ s, coef X s * ∏ c, stepCoef e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (t c) (s c) := by
  have h : conjGate e X u = ∑ s, coef X s • conjGate e (copyPauli s) u := by
    unfold conjGate
    conv_lhs => rw [← sum_coef_smul (Nat.pos_of_ne_zero (NeZero.ne q)) X]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h, coef_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [coef_smul, coef_conjGate_copyPauli]

/-- The strings `s` and `t` agree at the sites off `e`, and they are the identity on `e` in the same copies. -/
def SameOff (e : Edge n) (s t : Fin j → PString n q) : Prop :=
  ∀ c, (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → s c k = t c k) ∧
    ((s c e.1.1 = 0 ∧ s c e.1.2 = 0) ↔ (t c e.1.1 = 0 ∧ t c e.1.2 = 0))

/-- **What an averaged gate keeps**: the sites off its pair, and the copies in which the string is the identity on the
pair. -/
theorem sameOff_of_coef_edgeT_ne_zero {e : Edge n} {s t : Fin j → PString n q}
    (h : coef (edgeT q j e (copyPauli s)) t ≠ 0) : SameOff e s t := by
  by_contra hs
  have h0 : ∀ u : UG (Fin q × Fin q), coef (conjGate e (copyPauli s) u) t = 0 := fun u => by
    by_contra hu
    rw [coef_conjGate_copyPauli] at hu
    exact hs fun c => of_stepCoef_ne_zero u.2 (Finset.prod_ne_zero_iff.1 hu c (Finset.mem_univ c))
  refine h ?_
  rw [coef_edgeT]
  simp only [h0, MeasureTheory.integral_zero]

/-- A property of strings that a gate keeps passes from the strings of `X` to those of the average over the gate. -/
theorem of_coef_edgeT_ne_zero {e : Edge n} {P : (Fin j → PString n q) → Prop}
    (hP : ∀ s t, P s → SameOff e s t → P t) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → P s) {t : Fin j → PString n q} (ht : coef (edgeT q j e X) t ≠ 0) : P t := by
  rw [coef_map (Nat.pos_of_ne_zero (NeZero.ne q)) (edgeT q j e) X t] at ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact hP s t (hX s (left_ne_zero_of_mul hs)) (sameOff_of_coef_edgeT_ne_zero (right_ne_zero_of_mul hs))

omit [NeZero q] in
theorem listComp_symT_cons (e : Edge n) (l : List (Edge n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Rqc.listComp (PermSpaces.symT q j) ((e :: l).map edgeSym) X =
      edgeT q j e (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) := by
  rw [List.map_cons, Rqc.listComp_cons, PermSpaces.symT_edgeSym]

theorem of_coef_listComp_ne_zero {P : (Fin j → PString n q) → Prop}
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : ∀ s, coef X s ≠ 0 → P s) (l : List (Edge n))
    (hP : ∀ e ∈ l, ∀ s t, P s → SameOff e s t → P t) :
    ∀ t, coef (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) t ≠ 0 → P t := by
  induction l with
  | nil => exact fun t ht => hX t ht
  | cons e l ih =>
    intro t ht
    rw [listComp_symT_cons] at ht
    exact of_coef_edgeT_ne_zero (hP e List.mem_cons_self) (ih fun f hf => hP f (List.mem_cons_of_mem e hf)) ht

/-- The same for a layer. -/
theorem of_coef_layT_ne_zero (σ : Equiv.Perm (Fin n)) {P : (Fin j → PString n q) → Prop}
    (hP : ∀ e ∈ matchLayer σ, ∀ s t, P s → SameOff e s t → P t) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → P s) {t : Fin j → PString n q} (ht : coef (layT q j σ X) t ≠ 0) : P t :=
  of_coef_listComp_ne_zero hX (matchLayer σ) hP t ht

/-! ## Multiplication of the coefficients by a function -/

/-- The operator with the coefficients `f s · coef X s`. -/
def diagOp (f : (Fin j → PString n q) → ℝ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ := ∑ s, ((f s : ℂ) * coef X s) • copyPauli s

theorem coef_diagOp (f : (Fin j → PString n q) → ℝ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)
    (t : Fin j → PString n q) : coef (diagOp f X) t = (f t : ℂ) * coef X t :=
  coef_sum_smul (Nat.pos_of_ne_zero (NeZero.ne q)) (fun s => (f s : ℂ) * coef X s) t

theorem hsN_diagOp (f : (Fin j → PString n q) → ℝ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (diagOp f X) = (q : ℝ) ^ (n * j) * ∑ s, f s ^ 2 * ‖coef X s‖ ^ 2 := by
  rw [hsN_eq_sum_coef (Nat.pos_of_ne_zero (NeZero.ne q))]
  refine congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_)
  rw [coef_diagOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **An averaged gate commutes with functions of the data that it keeps.** -/
theorem edgeT_diagOp {e : Edge n} {f : (Fin j → PString n q) → ℝ} (hf : ∀ s t, SameOff e s t → f s = f t)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : edgeT q j e (diagOp f X) = diagOp f (edgeT q j e X) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine ext_coef hq fun t => ?_
  rw [coef_diagOp, coef_map hq (edgeT q j e) (diagOp f X) t, coef_map hq (edgeT q j e) X t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coef_diagOp]
  by_cases h : coef (edgeT q j e (copyPauli s)) t = 0
  · rw [h, mul_zero, mul_zero, mul_zero]
  · rw [hf s t (sameOff_of_coef_edgeT_ne_zero h)]
    ring

/-! ## Permutations of the copies -/

omit [NeZero q] in
theorem edgeT_permOpι_mul (e : Edge n) (π : Equiv.Perm (Fin j)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    edgeT q j e (permOpι (Reg n q) π * X) = permOpι (Reg n q) π * edgeT q j e X := by
  have h : Rqc.InRepCommutant ((rCopyRep j (Reg n q)).comp (gateRep e)) (permOpι (Reg n q) π) := fun u =>
    Rqc.Weingarten.tpowι_mul_permOpι π (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))
  exact Rqc.groupTwirl_mul_left (haar (Fin q × Fin q)) h X

omit [NeZero q] in
/-- **A layer commutes with the permutations of the copies.** -/
theorem layT_permOpι_mul (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin j))
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    layT q j σ (permOpι (Reg n q) π * X) = permOpι (Reg n q) π * layT q j σ X := by
  have h : ∀ l : List (Edge n), Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) (permOpι (Reg n q) π * X) =
      permOpι (Reg n q) π * Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => rw [listComp_symT_cons, listComp_symT_cons, ih, edgeT_permOpι_mul]
  exact h (matchLayer σ)

omit [NeZero q] in
theorem matchMean_permOpι_mul (π : Equiv.Perm (Fin j)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    matchMean q j n (permOpι (Reg n q) π * X) = permOpι (Reg n q) π * matchMean q j n X := by
  rw [matchMean, LinearMap.smul_apply, LinearMap.smul_apply, PermSpaces.matchSum_apply, PermSpaces.matchSum_apply,
    Matrix.mul_smul, Matrix.mul_sum, Finset.sum_congr rfl fun σ _ => layT_permOpι_mul σ π X]

/-! ## The excited sites of the output of a layer -/

/-- The partner of a site in the matching of `σ`. -/
def matePt (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n := σ (PermSpaces.posInv n (σ.symm x))

theorem matePt_matePt (σ : Equiv.Perm (Fin n)) (x : Fin n) : matePt σ (matePt σ x) = x := by
  unfold matePt
  rw [Equiv.symm_apply_apply, PermSpaces.posInv_posInv, Equiv.apply_symm_apply]

theorem matePt_fst {σ : Equiv.Perm (Fin n)} {e : Edge n} (he : e ∈ matchLayer σ) : matePt σ e.1.1 = e.1.2 := by
  have h0 : edgeSym e ∈ (matchLayer σ).map edgeSym := List.mem_map_of_mem he
  obtain ⟨x, _, hx⟩ := PermSpaces.mem_matchLayer_map'.1 h0
  unfold edgeSym at hx
  rcases Sym2.eq_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [matePt, h1, h2, Equiv.symm_apply_apply]
  · rw [matePt, h1, h2, Equiv.symm_apply_apply, PermSpaces.posInv_posInv]

theorem matePt_snd {σ : Equiv.Perm (Fin n)} {e : Edge n} (he : e ∈ matchLayer σ) : matePt σ e.1.2 = e.1.1 := by
  rw [← matePt_fst he, matePt_matePt]

/-- An excited site of the output of a gate is excited in the input, or some site of the pair is. -/
theorem SameOff.of_mem_excited {e : Edge n} {s t : Fin j → PString n q} (h : SameOff e s t) {x : Fin n}
    (hx : x ∈ excited t) :
    x ∈ excited s ∨ ((x = e.1.1 ∨ x = e.1.2) ∧ (e.1.1 ∈ excited s ∨ e.1.2 ∈ excited s)) := by
  obtain ⟨c, hc⟩ := mem_excited.1 hx
  by_cases h1 : x = e.1.1 ∨ x = e.1.2
  · refine Or.inr ⟨h1, ?_⟩
    have h2 : ¬ (t c e.1.1 = 0 ∧ t c e.1.2 = 0) := by
      rintro ⟨h3, h4⟩
      rcases h1 with rfl | rfl
      · exact hc h3
      · exact hc h4
    by_cases h5 : s c e.1.1 = 0
    · by_cases h6 : s c e.1.2 = 0
      · exact absurd ((h c).2.1 ⟨h5, h6⟩) h2
      · exact Or.inr (mem_excited.2 ⟨c, h6⟩)
    · exact Or.inl (mem_excited.2 ⟨c, h5⟩)
  · have h2 : x ≠ e.1.1 := fun h' => h1 (Or.inl h')
    have h3 : x ≠ e.1.2 := fun h' => h1 (Or.inr h')
    refine Or.inl (mem_excited.2 ⟨c, ?_⟩)
    rw [(h c).1 x h2 h3]
    exact hc

/-- **A layer at most doubles the number of excited sites**: the excited sites of the output lie in the pairs of the
matching that meet an excited site of the input. -/
theorem layT_mem_lowOps (σ : Equiv.Perm (Fin n)) {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : X ∈ lowOps n q j J) : layT q j σ X ∈ lowOps n q j (2 * J) := by
  refine mem_lowOps.2 fun t ht => ?_
  by_contra hne
  have h1 : ∃ r : Fin j → PString n q, (excited r).card ≤ J ∧
      ∀ x ∈ excited t, x ∈ excited r ∨ matePt σ x ∈ excited r := by
    refine of_coef_layT_ne_zero σ (P := fun t => ∃ r : Fin j → PString n q, (excited r).card ≤ J ∧
      ∀ x ∈ excited t, x ∈ excited r ∨ matePt σ x ∈ excited r) ?_ ?_ hne
    · rintro e he s t ⟨r, hr, hs⟩ hst
      refine ⟨r, hr, fun x hx => ?_⟩
      have hp1 := matePt_fst he
      have hp2 := matePt_snd he
      rcases hst.of_mem_excited hx with h | ⟨h, h'⟩
      · exact hs x h
      · have h2 : e.1.1 ∈ excited r ∨ e.1.2 ∈ excited r := by
          rcases h' with h' | h'
          · have h3 := hs _ h'
            rwa [hp1] at h3
          · have h3 := hs _ h'
            rw [hp2] at h3
            exact h3.symm
        rcases h with rfl | rfl
        · rw [hp1]
          exact h2
        · rw [hp2]
          exact h2.symm
    · intro s hs
      exact ⟨s, not_lt.1 fun hlt => hs (mem_lowOps.1 hX s hlt), fun x hx => Or.inl hx⟩
  obtain ⟨r, hr, h⟩ := h1
  have h2 : excited t ⊆ excited r ∪ (excited r).image (matePt σ) := fun x hx => by
    rcases h x hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨matePt σ x, h, matePt_matePt σ x⟩)
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (excited r) ((excited r).image (matePt σ))
  have h5 : ((excited r).image (matePt σ)).card ≤ (excited r).card := Finset.card_image_le
  omega

theorem matchMean_mem_lowOps {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : X ∈ lowOps n q j J) : matchMean q j n X ∈ lowOps n q j (2 * J) := by
  rw [matchMean, LinearMap.smul_apply, PermSpaces.matchSum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => layT_mem_lowOps σ hX)

/-- Replacing one coordinate by all values counts every point `|ι|` times. -/
theorem sum_sum_update {ι : Type*} [Fintype ι] (r : Fin j) (h : (Fin j → ι) → ℂ) :
    ∑ I, ∑ a, h (Function.update I r a) = (Fintype.card ι : ℂ) * ∑ I, h I := by
  have hf : Function.Involutive fun p : (Fin j → ι) × ι => (Function.update p.1 r p.2, p.1 r) := fun p => by
    refine Prod.ext ?_ ?_
    · show Function.update (Function.update p.1 r p.2) r (p.1 r) = p.1
      rw [Function.update_idem, Function.update_eq_self]
    · show Function.update p.1 r p.2 r = p.2
      rw [Function.update_self]
  calc ∑ I, ∑ a, h (Function.update I r a)
      = ∑ p : (Fin j → ι) × ι, h (Function.update p.1 r p.2) :=
        (Fintype.sum_prod_type' fun (I : Fin j → ι) (a : ι) => h (Function.update I r a)).symm
    _ = ∑ p : (Fin j → ι) × ι, h p.1 := Equiv.sum_comp hf.toPerm fun p : (Fin j → ι) × ι => h p.1
    _ = ∑ I : Fin j → ι, ∑ _a : ι, h I := Fintype.sum_prod_type' fun (I : Fin j → ι) (_ : ι) => h I
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- **A traceless operator is orthogonal to the strings that are the identity in some copy**, also after a permutation of
the copies. -/
theorem trace_permOpι_mul_of_isTraceless {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X)
    {s : Fin j → PString n q} (hs : ¬ Covers s) (π : Equiv.Perm (Fin j)) :
    ((permOpι (Reg n q) π * copyPauli s)ᴴ * X).trace = 0 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, ∀ x, s c x = 0 := by
    by_contra h
    exact hs fun c => Classical.byContradiction fun h' =>
      h ⟨c, fun x => Classical.byContradiction fun hx => h' ⟨x, hx⟩⟩
  have h1 : pauli (s c₀) = 1 := by
    have h0 : s c₀ = 0 := funext hc₀
    rw [h0]
    exact Rqc.pauliStr_zero
  -- the entries, if one index of the row and one of the column are replaced
  have hA : ∀ (I J : Fin j → Reg n q) (a b : Reg n q),
      copyPauli s (Function.update I (π c₀) a ∘ π) (Function.update J c₀ b) =
        (if a = b then 1 else 0) * ∏ c ∈ Finset.univ.erase c₀, pauli (s c) (I (π c)) (J c) := by
    intro I J a b
    rw [copyPauli_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀), h1, Function.comp_apply,
      Function.update_self, Function.update_self, Matrix.one_apply]
    refine congrArg (fun z : ℂ => (if a = b then 1 else 0) * z) (Finset.prod_congr rfl fun c hc => ?_)
    have hc' : c ≠ c₀ := Finset.ne_of_mem_erase hc
    rw [Function.comp_apply, Function.update_of_ne (fun h => hc' (π.injective h)), Function.update_of_ne hc']
  have key : ∀ I J : Fin j → Reg n q, ∑ a, ∑ b,
      star (copyPauli s (Function.update I (π c₀) a ∘ π) (Function.update J c₀ b)) *
        X (Function.update I (π c₀) a) (Function.update J c₀ b) = 0 := by
    intro I J
    have h2 : ∀ a, ∑ b, star (copyPauli s (Function.update I (π c₀) a ∘ π) (Function.update J c₀ b)) *
        X (Function.update I (π c₀) a) (Function.update J c₀ b) =
          star (∏ c ∈ Finset.univ.erase c₀, pauli (s c) (I (π c)) (J c)) *
            X (Function.update I (π c₀) a) (Function.update J c₀ a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [hA, ite_eq_left rfl, one_mul]
      · intro b _ hb
        have hb' : ¬ a = b := fun h => hb h.symm
        rw [hA, ite_eq_right hb', zero_mul, star_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ a) h
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.mul_sum, hX (π c₀) c₀ I J, mul_zero]
  have h3 : ((permOpι (Reg n q) π * copyPauli s)ᴴ * X).trace =
      ∑ I, ∑ J, star (copyPauli s (I ∘ π) J) * X I J := by
    rw [Rqc.trace_conjTranspose_mul_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    show star ((permOpι (Reg n q) π * copyPauli s) I J) * X I J = _
    rw [Rqc.Weingarten.permOpι_mul_apply]
  have hD : (Fintype.card (Reg n q) : ℂ) ≠ 0 := by
    rw [card_reg_cast]
    exact cast_pow_ne_zero (Nat.pos_of_ne_zero (NeZero.ne q)) n
  have h4 : (Fintype.card (Reg n q) : ℂ) * ((Fintype.card (Reg n q) : ℂ) *
      ∑ I, ∑ J, star (copyPauli s (I ∘ π) J) * X I J) = 0 := by
    rw [← sum_sum_update (π c₀) fun I : Fin j → Reg n q => ∑ J, star (copyPauli s (I ∘ π) J) * X I J, Finset.mul_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Finset.mul_sum]
    have h5 : ∀ a : Reg n q, (Fintype.card (Reg n q) : ℂ) *
        ∑ J, star (copyPauli s (Function.update I (π c₀) a ∘ π) J) * X (Function.update I (π c₀) a) J =
          ∑ J, ∑ b, star (copyPauli s (Function.update I (π c₀) a ∘ π) (Function.update J c₀ b)) *
            X (Function.update I (π c₀) a) (Function.update J c₀ b) := fun a =>
      (sum_sum_update c₀ fun J : Fin j → Reg n q =>
        star (copyPauli s (Function.update I (π c₀) a ∘ π) J) * X (Function.update I (π c₀) a) J).symm
    rw [Finset.sum_congr rfl fun a _ => h5 a, Finset.sum_comm]
    exact Finset.sum_eq_zero fun J _ => key I J
  rw [h3]
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hD)).resolve_left hD

end Supports

/-! ## The averaged layer as a nonnegative form -/

theorem hsRe_matchMean_right (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe X (matchMean q j n Y) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), hsRe X (layT q j σ Y) := by
  rw [matchMean, LinearMap.smul_apply, Rqc.hsRe_smul_right, PermSpaces.matchSum_apply, PermSpaces.hsRe_sum_right,
    Fintype.card_perm, Fintype.card_fin]

theorem hsRe_matchMean_symm (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe X (matchMean q j n Y) = hsRe (matchMean q j n X) Y := by
  rw [Rqc.hsRe_symm (matchMean q j n X) Y, hsRe_matchMean_right X Y, hsRe_matchMean_right Y X]
  refine congrArg (fun r : ℝ => (n.factorial : ℝ)⁻¹ * r) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← Rqc.hsRe_hsProjection_symm (PermSpaces.isHSProjection_layT σ) X Y]
  exact Rqc.hsRe_symm _ _

theorem hsRe_matchMean_self (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe X (matchMean q j n X) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), hsN (layT q j σ X) := by
  rw [hsRe_matchMean_right]
  exact congrArg (fun r : ℝ => (n.factorial : ℝ)⁻¹ * r)
    (Finset.sum_congr rfl fun σ _ => (Rqc.hsRe_proj_self (PermSpaces.isHSProjection_layT σ) X).symm)

theorem hsRe_matchMean_self_nonneg (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    0 ≤ hsRe X (matchMean q j n X) := by
  rw [hsRe_matchMean_self]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ => hsN_nonneg _)

/-- The Cauchy–Schwarz inequality for the form of the averaged layer. -/
theorem sq_hsRe_matchMean_le (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe X (matchMean q j n Y) ^ 2 ≤ hsRe X (matchMean q j n X) * hsRe Y (matchMean q j n Y) := by
  have h0 : ∀ σ : Equiv.Perm (Fin n), hsRe X (layT q j σ Y) = hsRe (layT q j σ X) (layT q j σ Y) := fun σ => by
    have hE := PermSpaces.isHSProjection_layT (q := q) (j := j) σ
    rw [Rqc.hsRe_hsProjection_symm hE, hE.idem]
  have h2 : |∑ σ : Equiv.Perm (Fin n), hsRe X (layT q j σ Y)| ≤
      ∑ σ : Equiv.Perm (Fin n), hsNorm (layT q j σ X) * hsNorm (layT q j σ Y) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [h0 σ]
    exact abs_re_trace_le _ _
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ : Equiv.Perm (Fin n) => hsNorm (layT q j σ X))
    (fun σ : Equiv.Perm (Fin n) => hsNorm (layT q j σ Y))
  simp only [hsNorm_sq] at h3
  have h4 : (∑ σ : Equiv.Perm (Fin n), hsRe X (layT q j σ Y)) ^ 2 ≤
      (∑ σ : Equiv.Perm (Fin n), hsN (layT q j σ X)) * ∑ σ : Equiv.Perm (Fin n), hsN (layT q j σ Y) := by
    refine le_trans ?_ h3
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [hsRe_matchMean_right, hsRe_matchMean_self, hsRe_matchMean_self, mul_pow]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
  ring

/-- From a bound on the form to a bound on the norm, on a subspace that the averaged layer preserves. -/
theorem hsN_matchMean_le_of_form {S : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)} {b : ℝ}
    (hS : ∀ X ∈ S, matchMean q j n X ∈ S) (h : ∀ X ∈ S, hsRe X (matchMean q j n X) ≤ b * hsN X)
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ S) : hsN (matchMean q j n X) ≤ b ^ 2 * hsN X := by
  have h1 := h X hX
  have h2 := h _ (hS X hX)
  have h3 : hsN (matchMean q j n X) = hsRe X (matchMean q j n (matchMean q j n X)) :=
    (hsRe_matchMean_symm X (matchMean q j n X)).symm
  have h4 := sq_hsRe_matchMean_le X (matchMean q j n X)
  rw [← h3] at h4
  have h5 := hsRe_matchMean_self_nonneg X
  have h6 := hsRe_matchMean_self_nonneg (matchMean q j n X)
  have h7 := h4.trans (mul_le_mul h1 h2 h6 (h5.trans h1))
  rcases (hsN_nonneg (matchMean q j n X)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (hsN_nonneg X)
  · refine le_of_mul_le_mul_right ?_ h0
    calc hsN (matchMean q j n X) * hsN (matchMean q j n X) = hsN (matchMean q j n X) ^ 2 := (sq _).symm
      _ ≤ b * hsN X * (b * hsN (matchMean q j n X)) := h7
      _ = b ^ 2 * hsN X * hsN (matchMean q j n X) := by ring

theorem matchMean_pow_apply (t : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    matchMean q j n ((matchMean q j n ^ t) X) = (matchMean q j n ^ (t + 1)) X :=
  (LinearMap.congr_fun (pow_succ' (matchMean q j n) t) X).symm

theorem hsRe_pow_pow (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (s : ℕ) : ∀ t : ℕ,
    hsRe ((matchMean q j n ^ s) X) ((matchMean q j n ^ t) X) = hsRe X ((matchMean q j n ^ (s + t)) X) := by
  induction s with
  | zero =>
    intro t
    have h0 : (matchMean q j n ^ 0) X = X := LinearMap.congr_fun (pow_zero (matchMean q j n)) X
    rw [h0, Nat.zero_add]
  | succ s ih =>
    intro t
    rw [← matchMean_pow_apply s X, ← hsRe_matchMean_symm, matchMean_pow_apply t X, ih (t + 1),
      show s + (t + 1) = s + 1 + t by omega]

/-- The moments `⟨X, M^t X⟩` are nonnegative and log-convex. -/
theorem hsRe_pow_nonneg_and_sq_le (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (t : ℕ) :
    0 ≤ hsRe X ((matchMean q j n ^ t) X) ∧ hsRe X ((matchMean q j n ^ (t + 1)) X) ^ 2 ≤
      hsRe X ((matchMean q j n ^ t) X) * hsRe X ((matchMean q j n ^ (t + 2)) X) := by
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · have h0 := hsRe_pow_pow X m m
    have h1 := hsRe_pow_pow X m (m + 1)
    have h2 := hsRe_pow_pow X (m + 1) (m + 1)
    rw [show m + m = 2 * m by omega] at h0
    rw [show m + (m + 1) = 2 * m + 1 by omega] at h1
    rw [show m + 1 + (m + 1) = 2 * m + 2 by omega] at h2
    rw [← h0, ← h1, ← h2]
    exact ⟨Rqc.hsRe_self_nonneg _, Rqc.sq_hsRe_le_mul _ _⟩
  · have h0 := hsRe_pow_pow X m (m + 1)
    have h1 := hsRe_pow_pow X m (m + 1 + 1)
    have h2 := hsRe_pow_pow X (m + 1) (m + 1 + 1)
    rw [show m + (m + 1) = 2 * m + 1 by omega, ← matchMean_pow_apply m X] at h0
    rw [show m + (m + 1 + 1) = 2 * m + 1 + 1 by omega, ← matchMean_pow_apply (m + 1) X] at h1
    rw [show m + 1 + (m + 1 + 1) = 2 * m + 1 + 2 by omega, ← matchMean_pow_apply (m + 1) X] at h2
    rw [← h0, ← h1, ← h2]
    exact ⟨hsRe_matchMean_self_nonneg _, sq_hsRe_matchMean_le _ _⟩

/-- **Powers of the averaged layer do not decay faster than one layer.** -/
theorem pow_mul_hsN_le_hsRe_pow {b : ℝ} (hb : 0 ≤ b) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (h : b * hsN X ≤ hsRe X (matchMean q j n X)) (T : ℕ) : b ^ T * hsN X ≤ hsRe X ((matchMean q j n ^ T) X) := by
  have h0 : (matchMean q j n ^ 0) X = X := LinearMap.congr_fun (pow_zero (matchMean q j n)) X
  have h1 : (matchMean q j n ^ 1) X = matchMean q j n X := LinearMap.congr_fun (pow_one (matchMean q j n)) X
  have hstep : ∀ t : ℕ, b * hsRe X ((matchMean q j n ^ t) X) ≤ hsRe X ((matchMean q j n ^ (t + 1)) X) := by
    intro t
    induction t with
    | zero =>
      rw [Nat.zero_add, h0, h1]
      exact h
    | succ t ih =>
      have h2 := (hsRe_pow_nonneg_and_sq_le X t).2
      have h3 := (hsRe_pow_nonneg_and_sq_le X (t + 1)).1
      have h4 := (hsRe_pow_nonneg_and_sq_le X (t + 2)).1
      rw [show t + 1 + 1 = t + 2 by omega]
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5, mul_zero]
        exact h4
      · refine le_of_mul_le_mul_right ?_ h5
        have h6 := mul_le_mul_of_nonneg_left h2 hb
        have h7 := mul_le_mul_of_nonneg_right ih h4
        calc b * hsRe X ((matchMean q j n ^ (t + 1)) X) * hsRe X ((matchMean q j n ^ (t + 1)) X)
            = b * hsRe X ((matchMean q j n ^ (t + 1)) X) ^ 2 := by ring
          _ ≤ b * (hsRe X ((matchMean q j n ^ t) X) * hsRe X ((matchMean q j n ^ (t + 2)) X)) := h6
          _ = b * hsRe X ((matchMean q j n ^ t) X) * hsRe X ((matchMean q j n ^ (t + 2)) X) := by ring
          _ ≤ hsRe X ((matchMean q j n ^ (t + 1)) X) * hsRe X ((matchMean q j n ^ (t + 2)) X) := h7
          _ = hsRe X ((matchMean q j n ^ (t + 2)) X) * hsRe X ((matchMean q j n ^ (t + 1)) X) := mul_comm _ _
  induction T with
  | zero =>
    have h2 : b ^ 0 * hsN X = hsN X := by rw [pow_zero, one_mul]
    have h3 : hsN X = hsRe X ((matchMean q j n ^ 0) X) := congrArg (hsRe X) h0.symm
    exact (h2.trans h3).le
  | succ T ih =>
    calc b ^ (T + 1) * hsN X = b * (b ^ T * hsN X) := by ring
      _ ≤ b * hsRe X ((matchMean q j n ^ T) X) := mul_le_mul_of_nonneg_left ih hb
      _ ≤ _ := hstep T

end StrongKDesign.MatchingStrongRelative

end
