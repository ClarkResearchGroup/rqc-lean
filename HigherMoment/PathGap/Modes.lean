import PathGap.Twirl
import RqcLean.Haar.Twirl2Operator

/-!
# The second-order modes of the path

For `k ≤ n` the operator `mode n q t k` on `t ≥ 2` copies of the register acts at every site `j < k` as the identity
and at every site `j ≥ k` as the swap of the copies `0` and `1`; on the copies `2, …, t − 1` it is the identity.
The span of these operators is invariant under all edge twirls, and the twirls act on it as a hopping problem on the
path `0 — 1 — ⋯ — n` with absorbing ends.

## Main results

For `q ≥ 2` and `t ≥ 2`:

* `edgeTwirl_mode_of_ne`: the twirl on the edge `(i, i + 1)` fixes `mode k` for `k ≠ i + 1`;
* `edgeTwirl_mode_succ`: it maps `mode (i + 1)` to `overlap q • (mode i + mode (i + 2))`;
* `globalTwirl_mode_zero`, `globalTwirl_mode_last`: the global twirl fixes `mode 0` and `mode n`;
* `mode_one_ne`: `mode 1 ≠ overlap q • (mode 0 + mode 2)`;
* `edgeTwirl_first_sum_mode_ne`: if `c 1 ≠ 0`, the first edge twirl does not fix `∑_{1 ≤ k < n} c k • mode k`.

The computation splits the index of `t` copies of the register into the edge pair on the copies `0, 1`, the edge pair
on the other copies, and the sites off the edge (`edgeSplit`). In this splitting a mode is a Kronecker product whose
first factor is a second-order operator, and the twirl acts on that factor alone, by `Rqc.twirl2_operatorι`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace PathGap

variable {n q t s : ℕ}

/-! ## The modes -/

/-- The transposition of the copies `0` and `1` (the identity if there are fewer than two copies). -/
def copySwap (t : ℕ) : Equiv.Perm (Fin t) :=
  if h : 2 ≤ t then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

/-- The operator that is the identity at the sites `j < k` and the swap of the copies `0, 1` at the sites `j ≥ k`. -/
def mode (n q t k : ℕ) : Op n q t :=
  Matrix.of fun x y => if ∀ c j, x c j = y (if j.1 < k then c else copySwap t c) j then 1 else 0

private theorem copySwap_zero : copySwap (s + 2) 0 = 1 := by
  have h : copySwap (s + 2) = Equiv.swap 0 1 := dite_eq_left (by omega)
  rw [h, Equiv.swap_apply_left]

private theorem copySwap_one : copySwap (s + 2) 1 = 0 := by
  have h : copySwap (s + 2) = Equiv.swap 0 1 := dite_eq_left (by omega)
  rw [h, Equiv.swap_apply_right]

private theorem copySwap_succ_succ (c : Fin s) : copySwap (s + 2) c.succ.succ = c.succ.succ := by
  have h : copySwap (s + 2) = Equiv.swap 0 1 := dite_eq_left (by omega)
  rw [h, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
  intro h
  exact Fin.succ_ne_zero c (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))

private theorem forall_copy {P : Fin (s + 2) → Prop} : (∀ c, P c) ↔ P 0 ∧ P 1 ∧ ∀ c : Fin s, P c.succ.succ := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.succ_zero_eq_one]

private theorem copies_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (U : UG ι) :
    copies t (U : Matrix ι ι ℂ) * (copies t (U : Matrix ι ι ℂ))ᴴ = 1 :=
  Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (Rqc.tpowι_mem_unitaryGroup t U)

/-! ## Splitting off an edge -/

/-- The sites off the edge `(i, i + 1)`. -/
private abbrev Off (i : Fin (n - 1)) := {k : Fin n // k ≠ siteL i ∧ k ≠ siteR i}

/-- The two components of a register index on the edge `(i, i + 1)`. -/
private def onEdge (i : Fin (n - 1)) (x : Reg n q) : Fin q × Fin q := (x (siteL i), x (siteR i))

/-- Split the index of `s + 2` copies of the register: the edge on the copies `0, 1`, the edge on the other copies,
and the sites off the edge. -/
private def edgeSplit (i : Fin (n - 1)) : (Fin (s + 2) → Reg n q) ≃
    ((Fin q × Fin q) × (Fin q × Fin q)) × ((Fin s → Fin q × Fin q) × (Fin (s + 2) → Off i → Fin q)) where
  toFun x := ((onEdge i (x 0), onEdge i (x 1)),
    (fun c : Fin s => onEdge i (x c.succ.succ), fun (c : Fin (s + 2)) (k : Off i) => x c k.1))
  invFun p c k :=
    if h1 : k = siteL i then (Fin.cons p.1.1 (Fin.cons p.1.2 p.2.1) : Fin (s + 2) → Fin q × Fin q) c |>.1
    else if h2 : k = siteR i then (Fin.cons p.1.1 (Fin.cons p.1.2 p.2.1) : Fin (s + 2) → Fin q × Fin q) c |>.2
    else p.2.2 c ⟨k, h1, h2⟩
  left_inv x := by
    have hc : ∀ c, (Fin.cons (onEdge i (x 0)) (Fin.cons (onEdge i (x 1)) fun c => onEdge i (x c.succ.succ)) :
        Fin (s + 2) → Fin q × Fin q) c = onEdge i (x c) := forall_copy.2 ⟨rfl, rfl, fun _ => rfl⟩
    funext c k
    simp only [hc]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  right_inv p := by
    obtain ⟨⟨a, b⟩, r, o⟩ := p
    have hne := (siteL_ne_siteR i).symm
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp only [onEdge, hne, dite_true, dite_false]; rfl
    · simp only [onEdge, hne, dite_true, dite_false]; rfl
    · funext c
      simp only [onEdge, hne, dite_true, dite_false]; rfl
    · funext c k
      simp only [k.2.1, k.2.2, dite_false]

/-- Second-order operators on an edge: matrices on two copies of the edge pair. -/
private abbrev PairOp (q : ℕ) :=
  Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ

/-- Operators on `s + 2` copies of the sites off the edge. -/
private abbrev OffOp (q s : ℕ) (i : Fin (n - 1)) :=
  Matrix (Fin (s + 2) → Off i → Fin q) (Fin (s + 2) → Off i → Fin q) ℂ

/-- `u ⊗ u` for a gate `u`. -/
private abbrev dbl (u : UG (Fin q × Fin q)) : PairOp q :=
  (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)

private theorem copies_gateAt (i : Fin (n - 1)) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    copies (s + 2) (gateAt i u) =
      ((u ⊗ₖ u) ⊗ₖ (copies s u ⊗ₖ (1 : OffOp q s i))).submatrix
        (edgeSplit i) (edgeSplit i) := by
  ext x y
  have hG : ∀ c, gateAt i u (x c) (y c) = u (onEdge i (x c)) (onEdge i (y c)) *
      if ∀ k : Off i, x c k.1 = y c k.1 then 1 else 0 := fun c => by
    simp only [gateAt, Matrix.of_apply, mul_ite, mul_one, mul_zero, Subtype.forall, and_imp]
    rfl
  have hO : (1 : OffOp q s i) (fun c k => x c k.1) (fun c k => y c k.1) =
      if ∀ c, ∀ k : Off i, x c k.1 = y c k.1 then 1 else 0 := by
    simp only [Matrix.one_apply, funext_iff]
  change ∏ c, gateAt i u (x c) (y c) = (u (onEdge i (x 0)) (onEdge i (y 0)) * u (onEdge i (x 1)) (onEdge i (y 1))) *
    ((∏ c : Fin s, u (onEdge i (x c.succ.succ)) (onEdge i (y c.succ.succ))) *
      (1 : OffOp q s i) (fun c k => x c k.1) (fun c k => y c k.1))
  rw [hO, Finset.prod_congr rfl fun c _ => hG c, Finset.prod_mul_distrib, Fintype.prod_boole, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.succ_zero_eq_one, mul_assoc, mul_assoc, mul_assoc]
  congr!

/-- A second-order operator `Z` on the edge pair of the copies `0, 1`, the identity on the edge pair of the other
copies, and an operator `Q` off the edge. -/
private def embed (i : Fin (n - 1)) (Z : PairOp q) (Q : OffOp q s i) : Op n q (s + 2) :=
  (Z ⊗ₖ ((1 : Matrix (Fin s → Fin q × Fin q) _ ℂ) ⊗ₖ Q)).submatrix (edgeSplit i) (edgeSplit i)

private theorem embed_apply (i : Fin (n - 1)) (Z : PairOp q) (Q : OffOp q s i) (x y : Fin (s + 2) → Reg n q) :
    embed i Z Q x y = Z (onEdge i (x 0), onEdge i (x 1)) (onEdge i (y 0), onEdge i (y 1)) *
      ((if ∀ c : Fin s, onEdge i (x c.succ.succ) = onEdge i (y c.succ.succ) then 1 else 0) *
        Q (fun c k => x c k.1) (fun c k => y c k.1)) := by
  have h : (1 : Matrix (Fin s → Fin q × Fin q) (Fin s → Fin q × Fin q) ℂ)
      (fun c : Fin s => onEdge i (x c.succ.succ)) (fun c : Fin s => onEdge i (y c.succ.succ)) =
      if ∀ c : Fin s, onEdge i (x c.succ.succ) = onEdge i (y c.succ.succ) then 1 else 0 := by
    rw [Matrix.one_apply]
    exact if_congr funext_iff rfl rfl
  rw [← h]
  rfl

private theorem embed_add_smul (i : Fin (n - 1)) (a b : ℂ)
    (Z W : PairOp q)
    (Q : OffOp q s i) :
    embed i (a • Z + b • W) Q = a • embed i Z Q + b • embed i W Q := by
  ext x y
  simp only [embed_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The edge twirl acts on `embed i Z Q` through the second-order twirl of `Z`. -/
private theorem edgeTwirl_embed (hq : 2 ≤ q) (i : Fin (n - 1))
    (Z : PairOp q) (Q : OffOp q s i) :
    edgeTwirl q (s + 2) i (embed i Z Q) =
      ((Z.trace - (Rqc.swapOp * Z).trace / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1)) • embed i 1 Q +
      (((Rqc.swapOp * Z).trace - Z.trace / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1)) • embed i Rqc.swapOp Q := by
  have hcard : ((Fintype.card (Fin q × Fin q) : ℕ) : ℂ) = (q : ℂ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hT := Rqc.twirl2_operatorι (ι := Fin q × Fin q)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith) Z
  rw [hcard, show ((q : ℂ) ^ 2) ^ 2 = (q : ℂ) ^ 4 by ring] at hT
  rw [← embed_add_smul, ← hT]
  have hconj : ∀ u : UG (Fin q × Fin q),
      copies (s + 2) (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * embed i Z Q *
        (copies (s + 2) (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ =
      embed i (dbl u * Z * (dbl u)ᴴ) Q := by
    intro u
    rw [copies_gateAt, embed, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker (copies s _), Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, copies_mul_conjTranspose, embed]
  ext x y
  simp only [edgeTwirl, Matrix.of_apply, hconj]
  simp only [embed_apply, Matrix.of_apply]
  exact integral_mul_const _ _

/-! ## The modes in the splitting -/

/-- The second-order operator on an edge that is the identity (`true`) or the swap (`false`) at each of the two
sites. -/
private def pairMode (q : ℕ) (a b : Bool) :
    PairOp q :=
  Matrix.of fun p r => if (p.1.1 = (if a then r.1.1 else r.2.1) ∧ p.2.1 = (if a then r.2.1 else r.1.1)) ∧
    (p.1.2 = (if b then r.1.2 else r.2.2) ∧ p.2.2 = (if b then r.2.2 else r.1.2)) then 1 else 0

private theorem pairMode_true_true : pairMode q true true = 1 := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩
  simp only [pairMode, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, ite_true]
  exact if_congr (by tauto) rfl rfl

private theorem pairMode_false_false : pairMode q false false = Rqc.swapOp := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩
  simp only [pairMode, Rqc.swapOp, Matrix.of_apply, Prod.mk.injEq, Bool.false_eq_true, ite_false]
  exact if_congr (by tauto) rfl rfl

private theorem trace_pairMode : (pairMode q true false).trace = (q : ℂ) ^ 3 := by
  have h : ∀ b d : Fin q, (b = d ∧ d = b) ↔ b = d := fun b d => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
  simp only [Matrix.trace, Matrix.diag, pairMode, Matrix.of_apply, Fintype.sum_prod_type, ite_true,
    Bool.false_eq_true, ite_false, true_and, h, and_self, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
  ring

private theorem trace_swapOp_mul_pairMode : (Rqc.swapOp * pairMode q true false).trace = (q : ℂ) ^ 3 := by
  have h : ∀ a c : Fin q, (c = a ∧ a = c) ↔ a = c := fun a c => ⟨And.right, fun h => ⟨h.symm, h⟩⟩
  have h' : ∀ a : Fin q, ∑ _b : Fin q, ∑ c : Fin q, ∑ _d : Fin q, (if a = c then (1 : ℂ) else 0) = (q : ℂ) ^ 2 := by
    intro a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    ring
  simp only [Matrix.trace, Matrix.diag, Rqc.twirl2op_swapOp_mul_apply, pairMode, Matrix.of_apply,
    Fintype.sum_prod_type, ite_true, Bool.false_eq_true, ite_false, and_true, h, and_self, h', Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The factor of `mode k` off the edge. -/
private def offMode (i : Fin (n - 1)) (k : ℕ) :
    OffOp q s i :=
  Matrix.of fun f g => if ∀ c, ∀ j : Off i, f c j = g (if j.1.1 < k then c else copySwap (s + 2) c) j then 1 else 0

private theorem offMode_congr (i : Fin (n - 1)) {k l : ℕ} (h : ∀ j : Off i, j.1.1 < k ↔ j.1.1 < l) :
    offMode (q := q) (s := s) i k = offMode i l := by
  simp only [offMode, h]

private theorem mode_eq_embed (i : Fin (n - 1)) (k : ℕ) :
    mode n q (s + 2) k = embed i (pairMode q (decide (i.1 < k)) (decide (i.1 + 1 < k))) (offMode i k) := by
  ext x y
  have hsite : ∀ j : Fin n, (∀ c, x c j = y (if j.1 < k then c else copySwap (s + 2) c) j) ↔
      (x 0 j = (if j.1 < k then y 0 j else y 1 j) ∧ x 1 j = (if j.1 < k then y 1 j else y 0 j)) ∧
        ∀ c : Fin s, x c.succ.succ j = y c.succ.succ j := fun j => by
    rw [forall_copy]
    split_ifs <;> simp only [copySwap_zero, copySwap_one, copySwap_succ_succ, and_assoc]
  have hall : (∀ c j, x c j = y (if j.1 < k then c else copySwap (s + 2) c) j) ↔
      (((x 0 (siteL i) = (if i.1 < k then y 0 (siteL i) else y 1 (siteL i)) ∧
          x 1 (siteL i) = (if i.1 < k then y 1 (siteL i) else y 0 (siteL i))) ∧
        (x 0 (siteR i) = (if i.1 + 1 < k then y 0 (siteR i) else y 1 (siteR i)) ∧
          x 1 (siteR i) = (if i.1 + 1 < k then y 1 (siteR i) else y 0 (siteR i)))) ∧
      ((∀ c : Fin s, onEdge i (x c.succ.succ) = onEdge i (y c.succ.succ)) ∧
        ∀ c, ∀ j : Off i, x c j.1 = y (if j.1.1 < k then c else copySwap (s + 2) c) j.1)) := by
    constructor
    · intro h
      have hL := (hsite (siteL i)).1 fun c => h c _
      have hR := (hsite (siteR i)).1 fun c => h c _
      exact ⟨⟨hL.1, hR.1⟩, fun c => Prod.ext (hL.2 c) (hR.2 c), fun c j => h c j.1⟩
    · rintro ⟨⟨hL, hR⟩, hE, hO⟩ c j
      by_cases h1 : j = siteL i
      · subst h1
        exact (hsite (siteL i)).2 ⟨hL, fun c => congrArg Prod.fst (hE c)⟩ c
      · by_cases h2 : j = siteR i
        · subst h2
          exact (hsite (siteR i)).2 ⟨hR, fun c => congrArg Prod.snd (hE c)⟩ c
        · exact hO c ⟨j, h1, h2⟩
  have hmul : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
      (if P ∧ Q ∧ R then (1 : ℂ) else 0) = (if P then 1 else 0) * ((if Q then 1 else 0) * if R then 1 else 0) := by
    intro P Q R _ _ _
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
  simp only [mode, Matrix.of_apply]
  rw [if_congr hall rfl rfl, hmul]
  simp only [embed_apply, pairMode, offMode, Matrix.of_apply, decide_eq_true_eq]
  rfl

/-! ## The edge twirls on the modes -/

private theorem q_ne_zero (hq : 2 ≤ q) : (q : ℂ) ≠ 0 := Rqc.natCast_ne_zero_of_two_le hq

private theorem q_pow_four_sub_one_ne_zero (hq : 2 ≤ q) : (q : ℂ) ^ 4 - 1 ≠ 0 := by
  have h := Rqc.natCast_sq_sub_one_ne_zero (d := q ^ 2) (by nlinarith)
  rwa [Nat.cast_pow, ← pow_mul] at h

private theorem q_sq_add_one_ne_zero (q : ℕ) : (q : ℂ) ^ 2 + 1 ≠ 0 := by
  exact_mod_cast (by positivity : (q ^ 2 + 1 : ℕ) ≠ 0)

private theorem trace_one_pair :
    (1 : PairOp q).trace = (q : ℂ) ^ 4 := by
  simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

private theorem trace_swapOp_pair : (Rqc.swapOp (ι := Fin q × Fin q)).trace = (q : ℂ) ^ 2 := by
  rw [Rqc.twirl2op_trace_swapOp, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The twirl on the edge `(i, i + 1)` fixes every mode whose domain wall is not on that edge. -/
theorem edgeTwirl_mode_of_ne (hq : 2 ≤ q) (ht : 2 ≤ t) (i : Fin (n - 1)) {k : ℕ} (hk : k ≠ i.1 + 1) :
    edgeTwirl q t i (mode n q t k) = mode n q t k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h0 := q_ne_zero hq
  have h4 := q_pow_four_sub_one_ne_zero hq
  rw [mode_eq_embed i k, edgeTwirl_embed hq]
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [decide_eq_false (by omega : ¬ i.1 < k), decide_eq_false (by omega : ¬ i.1 + 1 < k), pairMode_false_false,
      Rqc.twirl2op_swapOp_mul_self, trace_one_pair, trace_swapOp_pair]
    rw [show ((q : ℂ) ^ 2 - (q : ℂ) ^ 4 / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1) = 0 by field_simp; ring,
      show ((q : ℂ) ^ 4 - (q : ℂ) ^ 2 / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1) = 1 by
        rw [div_self (pow_ne_zero 2 h0), div_self h4], zero_smul, one_smul, zero_add]
  · rw [decide_eq_true (by omega : i.1 < k), decide_eq_true (by omega : i.1 + 1 < k), pairMode_true_true,
      Matrix.mul_one, trace_one_pair, trace_swapOp_pair]
    rw [show ((q : ℂ) ^ 2 - (q : ℂ) ^ 4 / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1) = 0 by field_simp; ring,
      show ((q : ℂ) ^ 4 - (q : ℂ) ^ 2 / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1) = 1 by
        rw [div_self (pow_ne_zero 2 h0), div_self h4], zero_smul, one_smul, add_zero]

/-- The twirl on the edge `(i, i + 1)` moves a domain wall on that edge to either side, with weight `overlap q`. -/
theorem edgeTwirl_mode_succ (hq : 2 ≤ q) (ht : 2 ≤ t) (i : Fin (n - 1)) :
    edgeTwirl q t i (mode n q t (i.1 + 1)) = (overlap q : ℂ) • (mode n q t i.1 + mode n q t (i.1 + 2)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h0 := q_ne_zero hq
  have h4 := q_pow_four_sub_one_ne_zero hq
  have h2 := q_sq_add_one_ne_zero q
  have hoff : ∀ j : Off i, j.1.1 ≠ i.1 ∧ j.1.1 ≠ i.1 + 1 := fun j =>
    ⟨fun h => j.2.1 (Fin.ext h), fun h => j.2.2 (Fin.ext h)⟩
  have hc : ((q : ℂ) ^ 3 - (q : ℂ) ^ 3 / (q : ℂ) ^ 2) / ((q : ℂ) ^ 4 - 1) = (overlap q : ℂ) := by
    rw [overlap]
    push_cast
    rw [div_eq_div_iff h4 h2]
    field_simp
    ring
  rw [mode_eq_embed i (i.1 + 1), mode_eq_embed i i.1, mode_eq_embed i (i.1 + 2), edgeTwirl_embed hq,
    decide_eq_true (by omega : i.1 < i.1 + 1), decide_eq_false (by omega : ¬ i.1 + 1 < i.1 + 1),
    decide_eq_false (by omega : ¬ i.1 < i.1), decide_eq_false (by omega : ¬ i.1 + 1 < i.1),
    decide_eq_true (by omega : i.1 < i.1 + 2), decide_eq_true (by omega : i.1 + 1 < i.1 + 2),
    pairMode_true_true, pairMode_false_false, trace_pairMode, trace_swapOp_mul_pairMode, hc,
    offMode_congr i (k := i.1) (l := i.1 + 1) fun j => by have := hoff j; omega,
    offMode_congr i (k := i.1 + 2) (l := i.1 + 1) fun j => by have := hoff j; omega, smul_add]
  exact add_comm _ _

/-! ## The global twirl on the extreme modes -/

private theorem mode_mul_copies (k : ℕ) (hk : k = 0 ∨ k = n) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    mode n q t k * copies t A = copies t A * mode n q t k := by
  have hsq : ∀ c, copySwap t (copySwap t c) = c := fun c => by
    unfold copySwap; split_ifs <;> simp
  -- `mode k` permutes the copies by an involution `σ`
  obtain ⟨σ, hσ, hm⟩ : ∃ σ : Equiv.Perm (Fin t), (∀ c, σ (σ c) = c) ∧
      ∀ x y, mode n q t k x y = if x = y ∘ σ then 1 else 0 := by
    rcases hk with rfl | rfl
    · refine ⟨copySwap t, hsq, fun x y => ?_⟩
      simp only [mode, Matrix.of_apply, Nat.not_lt_zero, ite_false, funext_iff, Function.comp_apply]
    · refine ⟨1, fun _ => rfl, fun x y => ?_⟩
      simp only [mode, Matrix.of_apply, Fin.is_lt, ite_true, funext_iff, Function.comp_apply, Equiv.Perm.one_apply]
  have hinv : ∀ x y : Fin t → Reg n q, x = y ∘ σ ↔ y = x ∘ σ := fun x y =>
    ⟨fun h => by rw [h]; funext c; simp [hσ], fun h => by rw [h]; funext c; simp [hσ]⟩
  ext x y
  have h1 : ∀ a, (x = a ∘ σ) = (a = x ∘ σ) := fun a => propext (hinv x a)
  simp only [Matrix.mul_apply, hm, h1, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, copies, Matrix.of_apply, Function.comp_apply]
  rw [← Equiv.prod_comp σ]
  simp only [hσ]

private theorem globalTwirl_mode (k : ℕ) (hk : k = 0 ∨ k = n) :
    globalTwirl q t n (mode n q t k) = mode n q t k := by
  ext x y
  have h : ∀ U : UG (Reg n q), copies t (U : Matrix (Reg n q) (Reg n q) ℂ) * mode n q t k *
      (copies t (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = mode n q t k := fun U => by
    rw [← mode_mul_copies k hk, Matrix.mul_assoc, copies_mul_conjTranspose, Matrix.mul_one]
  simp only [globalTwirl, Matrix.of_apply, h]
  change ∫ _ : UG (Reg n q), mode n q t k x y ∂(Rqc.haarι (Reg n q)) = _
  rw [integral_const, probReal_univ, one_smul]

/-- The global twirl fixes `mode 0`, the swap of the copies `0, 1` of the whole register. -/
theorem globalTwirl_mode_zero (n q t : ℕ) : globalTwirl q t n (mode n q t 0) = mode n q t 0 :=
  globalTwirl_mode 0 (Or.inl rfl)

/-- The global twirl fixes `mode n`, the identity. -/
theorem globalTwirl_mode_last (n q t : ℕ) : globalTwirl q t n (mode n q t n) = mode n q t n :=
  globalTwirl_mode n (Or.inr rfl)

/-! ## The modes in the bulk are not fixed -/

/-- `mode 1` is not `a • (mode 0 + mode 2)` for any `a`: it has an entry `1` where both other modes vanish. -/
theorem mode_one_ne_smul (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) (a : ℂ) :
    mode n q t 1 ≠ a • (mode n q t 0 + mode n q t 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  intro h
  let z : Fin q := ⟨0, by omega⟩
  let w : Fin q := ⟨1, by omega⟩
  have hzw : z ≠ w := by simp [z, w, Fin.ext_iff]
  let y : Fin (s + 2) → Reg n q := fun c j =>
    if (c = 0 ∧ j.1 = 1) ∨ (c = 1 ∧ j.1 = 0) then w else z
  let x : Fin (s + 2) → Reg n q := fun c j => y (if j.1 < 1 then c else copySwap (s + 2) c) j
  have h1 : mode n q (s + 2) 1 x y = 1 := ite_eq_left fun _ _ => rfl
  have h0 : mode n q (s + 2) 0 x y = 0 := by
    refine ite_eq_right fun hall => hzw ?_
    simpa [x, y, copySwap_zero] using hall 0 ⟨0, by omega⟩
  have h2 : mode n q (s + 2) 2 x y = 0 := by
    refine ite_eq_right fun hall => hzw ?_
    simpa [x, y, copySwap_zero] using hall 0 ⟨1, by omega⟩
  have hxy := congrFun (congrFun h x) y
  rw [Matrix.smul_apply, Matrix.add_apply, h1, h0, h2, add_zero, smul_zero] at hxy
  exact one_ne_zero hxy

/-- `mode 1` is not fixed by the first edge twirl: it differs from `overlap q • (mode 0 + mode 2)`. -/
theorem mode_one_ne (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) :
    mode n q t 1 ≠ (overlap q : ℂ) • (mode n q t 0 + mode n q t 2) :=
  mode_one_ne_smul hq ht hn _

/-- A combination of the modes `1, …, n − 1` in which `mode 1` occurs is not fixed by the twirl on the first edge. -/
theorem edgeTwirl_first_sum_mode_ne (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) (c : ℕ → ℂ) (hc : c 1 ≠ 0) :
    edgeTwirl q t (⟨0, by omega⟩ : Fin (n - 1)) (∑ k ∈ Finset.Ico 1 n, c k • mode n q t k) ≠
      ∑ k ∈ Finset.Ico 1 n, c k • mode n q t k := by
  intro h
  have hS : ∑ k ∈ Finset.Ico (1 + 1) n, c k • edgeTwirl q t (⟨0, by omega⟩ : Fin (n - 1)) (mode n q t k) =
      ∑ k ∈ Finset.Ico (1 + 1) n, c k • mode n q t k := Finset.sum_congr rfl fun k hk => by
    have hk1 := (Finset.mem_Ico.1 hk).1
    rw [edgeTwirl_mode_of_ne hq ht ⟨0, by omega⟩ (show k ≠ 0 + 1 by omega)]
  rw [← edgeTwirlL_apply, map_sum] at h
  simp only [map_smul, edgeTwirlL_apply] at h
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n), hS,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n)] at h
  have h1 := smul_right_injective _ hc (add_right_cancel h)
  exact mode_one_ne hq ht hn (h1.symm.trans (edgeTwirl_mode_succ hq ht ⟨0, by omega⟩))

end PathGap

end
