import RqcLean.Entropy.FamilyPinch
import StrongKDesign.Witness.K1
import StrongKDesign.RandomEdge.Annealed.Weight

/-!
# Lemma W: the bad witness patterns have small weight

For the single-log strong `k`-design theorem with random all-to-all gates (section 4 of the plan). Sector
`(r + 1, r' + 1)`, `P = (r + 1)(r' + 1)` pairs `x = (i, j)` of a forward and a conjugate copy. `J b`, `b < M`, are
pairwise disjoint blocks of `m1` sites, `Q_b = latQ (J b)` is the projector onto "no pair on the block `b`" and
`Ω^x_B = latPair B i j` the pair projector of the region `B`. A pattern is bad when fewer than half of the blocks
are pair-free; `badProj` is the sum of the projectors of the bad patterns. Lemma W bounds the weight of the bad
patterns in the state `σ = Φ^T ρ` after `T` i.i.d. uniformly random gates, for an input `ρ` supported on the global
`Q = 1 − pairProj`, by `2^{-M} + (4 P)^M η`, where `η` is the `(1,1)` error of the i.i.d. law.

Proof. (a) `1 − Q_b ≤ 2 Σ_x Ω^x_{J b}` (Lemma 5.1, `pairDominated_localPairProj`, for `2(p + p') ≤ q^{m1}`).
(b) `tr(σ Ω^x_B) ≤ q^{-2|B|} + η` for every region `B` (Lemma 5.2, `w_latPair_weight_le`).
(c) `Ω^x_{B₁} Ω^x_{B₂} = Ω^x_{B₁ ∪ B₂}` for disjoint regions (`latPair_mul_of_disjoint`).
(d) Blocks are assigned pairs one at a time. The product `A` of the pair projectors of the assigned blocks is
recorded by the certificate `PairAsg J m1 U R A`: `U` is the set of assigned blocks, `R x` the union of the blocks
that carry the pair `x`, and `A ≤ Ω^x_{R x}` for every `x`. By the pigeonhole principle some `x` has
`P |R x| ≥ m1 |U|`, so `tr(σ A) ≤ (32 P)^{-|U|} + η` (`PairAsg.re_trace_le`), using `(32 P)^P ≤ q^{2 m1}`.
For a set `S` of unassigned blocks, by induction on `S` with (a),
`tr(σ A Π_{b ∈ S} (1 − Q_b)) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)` (`PairAsg.re_trace_mul_cylProj_le`).
(e) A bad pattern has at least `t = ⌊M/2⌋ + 1` blocks with a pair, and there are at most `2^M` sets of `t` blocks
(`IsProjFamily.re_trace_badProj_mul_le`); `2^M (2 P)^t ((32 P)^{-t} + η) ≤ 2^{-M} + (4 P)^M η`.

## Main results

* `parErrLe_mono`: `ParErrLe` is monotone in the error.
* `latPair_empty`: the pair projector of the empty region is the identity.
* `PairAsg`, `PairAsg.init`, `PairAsg.assign`: the certificate of a partial assignment of pairs to blocks.
* `PairAsg.re_trace_le`, `re_trace_compl_latQ_le`, `PairAsg.re_trace_mul_cylProj_le`: step (d).
* `PairAsg.re_trace_le_of_caps`, `PairAsg.re_trace_mul_cylProj_le_of_caps`: step (d) for any state `σ ⪰ 0` whose
  pair weights are capped, `tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for all `B`, `x`; `latPair_annChan_cap`: `Φ^T ρ` has
  capped pair weights.
* `BadWeightLeI`: the conclusion of Lemma W as a proposition, in the style of `PairWeightLeI`.
* **`badWeightLeI_of_parErrLe`**: Lemma W.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-- `ParErrLe` is monotone in the error. -/
theorem parErrLe_mono {μ : Avg n q} {p p' : ℕ} {ε ε' : ℝ} (h : ParErrLe μ p p' ε) (hε : ε ≤ ε') :
    ParErrLe μ p p' ε' :=
  fun α Ω _ _ _ t => (h α Ω t).trans hε

/-! ## Arithmetic -/

section Arith

/-- `(32 P)^a ≤ (q^b)²` when `(32 P)^P ≤ q^{2 m1}` and `a m1 ≤ P b`. -/
private theorem w_pow_le_sq (hq : 1 ≤ q) {P m1 a b : ℕ} (hP : 0 < P) (hm1 : (32 * P) ^ P ≤ q ^ (2 * m1))
    (hab : a * m1 ≤ P * b) : (32 * P) ^ a ≤ (q ^ b) ^ 2 := by
  refine (Nat.pow_le_pow_iff_left hP.ne').1 ?_
  calc ((32 * P) ^ a) ^ P = ((32 * P) ^ P) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a P]
    _ ≤ (q ^ (2 * m1)) ^ a := Nat.pow_le_pow_left hm1 a
    _ = q ^ (2 * (a * m1)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ q ^ (2 * (P * b)) := Nat.pow_le_pow_right hq (Nat.mul_le_mul_left 2 hab)
    _ = ((q ^ b) ^ 2) ^ P := by rw [← pow_mul, ← pow_mul]; congr 1; ring

/-- The induction step of the union bound: `2 P` times the bound for one more assigned block. -/
private theorem w_step_arith {P a b η : ℝ} (hab : a * b = P) (u s : ℕ) :
    2 * (a * (b * ((2 * P) ^ s * ((1 / (32 * P)) ^ (u + 1 + s) + η)))) =
      (2 * P) ^ (s + 1) * ((1 / (32 * P)) ^ (u + (s + 1)) + η) := by
  have e : u + 1 + s = u + (s + 1) := by omega
  rw [e, ← hab]
  generalize (1 / (32 * (a * b))) ^ (u + (s + 1)) = Y
  ring

/-- One set of `t` blocks, `M < 2 t ≤ 2 M`. -/
private theorem w_final_arith {P η : ℝ} (hP : 1 ≤ P) (hη : 0 ≤ η) {t M : ℕ} (h1 : M < 2 * t) (h2 : t ≤ M) :
    (2 * P) ^ t * ((1 / (32 * P)) ^ t + η) ≤ (1 / 4 : ℝ) ^ M + (2 * P) ^ M * η := by
  have hP0 : P ≠ 0 := by linarith
  have e0 : 2 * P * (1 / (32 * P)) = 1 / 16 := by
    rw [mul_one_div, mul_div_mul_right _ _ hP0]
    norm_num
  have e : (2 * P) ^ t * (1 / (32 * P)) ^ t = (1 / 16 : ℝ) ^ t := by rw [← mul_pow, e0]
  have h16 : (1 / 16 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ M := by
    calc (1 / 16 : ℝ) ^ t = (1 / 4 : ℝ) ^ (2 * t) := by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, ← pow_mul]
      _ ≤ (1 / 4 : ℝ) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1.le
  have hpow : (2 * P) ^ t ≤ (2 * P) ^ M := pow_le_pow_right₀ (by linarith) h2
  calc (2 * P) ^ t * ((1 / (32 * P)) ^ t + η) = (1 / 16 : ℝ) ^ t + (2 * P) ^ t * η := by rw [mul_add, e]
    _ ≤ (1 / 4 : ℝ) ^ M + (2 * P) ^ M * η := add_le_add h16 (mul_le_mul_of_nonneg_right hpow hη)

/-- At most `2^M` sets of blocks. -/
private theorem w_count_arith (P η : ℝ) (M : ℕ) :
    (2 : ℝ) ^ M * ((1 / 4 : ℝ) ^ M + (2 * P) ^ M * η) = (1 / 2 : ℝ) ^ M + (4 * P) ^ M * η := by
  have e1 : (2 : ℝ) ^ M * (1 / 4 : ℝ) ^ M = (1 / 2 : ℝ) ^ M := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  have e2 : (2 : ℝ) ^ M * (2 * P) ^ M = (4 * P) ^ M := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, e1, e2]

end Arith

/-! ## Generic matrix lemmas -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix that commutes with every `Q b` commutes with every cylinder projector. -/
private theorem w_commute_cylProj {A : Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (hA : ∀ b, Commute A (Q b)) (T : Finset (Fin M)) : Commute A (cylProj Q T) := by
  rw [cylProj, commute_iff_eq, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ => (commute_patProj hA s).eq

/-- If `P ≤ c W`, the positive semidefinite `A`, `C` commute with each other and with `W`, `P`, and `σ ⪰ 0`,
then `tr(A P C σ) ≤ c tr(A W C σ)`. -/
private theorem w_re_trace_dom_le {A P W C σ : Matrix ι ι ℂ} {c : ℝ} (hA : A.PosSemidef)
    (hD : ((c : ℂ) • W - P).PosSemidef) (hAW : Commute A W) (hAP : Commute A P) (hC : C.PosSemidef)
    (hAC : Commute A C) (hWC : Commute W C) (hPC : Commute P C) (hσ : σ.PosSemidef) :
    (A * (P * C) * σ).trace.re ≤ c * (A * W * C * σ).trace.re := by
  have hAD : Commute A ((c : ℂ) • W - P) := by
    rw [commute_iff_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAW.eq, hAP.eq]
  have hDC : Commute ((c : ℂ) • W - P) C := by
    rw [commute_iff_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hWC.eq, hPC.eq]
  have h0 := Rqc.re_trace_mul_nonneg
    (Rqc.posSemidef_mul_of_commute (Rqc.posSemidef_mul_of_commute hA hD hAD) hC (hAC.mul_left hDC)) hσ
  have e : A * ((c : ℂ) • W - P) * C * σ = (c : ℂ) • (A * W * C * σ) - A * (P * C) * σ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc A P C]
  rw [e, Matrix.trace_sub, Complex.sub_re, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h0
  linarith

end Generic

/-! ## Pair projectors and pair-free projectors of blocks -/

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

omit [Fintype α] in
/-- The pair projector of the empty region is the identity. -/
theorem latPair_empty (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α (∅ : Finset (Fin n)) i j = 1 := by
  ext z z'
  have h : (PairOn (∅ : Finset (Fin n)) i j z z' ∧ AgreeOffP (r + 1) (r' + 1) α (∅ : Finset (Fin n)) z z') ↔
      z = z' := by
    constructor
    · intro h
      exact Prod.ext (Prod.ext (funext fun m => funext fun t => h.2.1 m t (Finset.notMem_empty t))
        (funext fun l => funext fun t => h.2.2.1 l t (Finset.notMem_empty t))) h.2.2.2
    · rintro rfl
      exact ⟨⟨fun t ht => absurd ht (Finset.notMem_empty t), fun t ht => absurd ht (Finset.notMem_empty t),
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, AgreeOffP.refl _ _⟩
  rw [latPair_apply_pairOn hq, Matrix.one_apply, Finset.card_empty, pow_zero, Nat.cast_one, _root_.inv_one]
  exact if_congr h rfl rfl

/-- `Ω^{ij}_J Q_J = 0`. -/
private theorem w_latPair_mul_latQ (hq : 1 ≤ q) (J : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α J i j * latQ (r + 1) (r' + 1) α J = 0 := by
  have h := congrArg Matrix.conjTranspose (latQ_mul_latPair (α := α) hq J i j)
  rwa [Matrix.conjTranspose_mul, conjTranspose_latPair, conjTranspose_latQ, Matrix.conjTranspose_zero] at h

/-- The pair projectors of a block commute with the pair-free projectors of all blocks. -/
private theorem w_commute_latPair_latQ (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (c b : Fin M) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Commute (latPair (q := q) α (J c) i j) (latQ (r + 1) (r' + 1) α (J b)) := by
  by_cases hb : b = c
  · rw [hb, commute_iff_eq, w_latPair_mul_latQ hq, latQ_mul_latPair hq]
  · exact (actsOn_latPair hq (J c) i j).commute_of_disjoint (hJd c b (Ne.symm hb))
      (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-- The pair-free projectors of pairwise disjoint blocks are a family of commuting projections. -/
private theorem w_isProjFamily_latQ {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) :
    IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) where
  herm b := conjTranspose_latQ (r + 1) (r' + 1) α (J b)
  idem b := latQ_mul_self (r + 1) (r' + 1) α (J b)
  comm b c := by
    by_cases h : b = c
    · subst h
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (hJd b c h) (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-! ## Partial assignments of pairs to blocks -/

/-- **Certificate of a partial assignment of pairs to blocks.** `A` stands for the product of the pair projectors
`Ω^x_{J b}` over the assigned blocks `b ∈ U` (`x` the pair assigned to `b`), and `R x` for the union of the blocks
that carry the pair `x`. Recorded are the properties of `A` that the union bound uses: `A ⪰ 0`; `A` commutes with
the operators on the unassigned blocks and with all pair-free projectors `Q_b`; `A ≤ Ω^x_{R x}` for every pair
`x`; the regions `R x` are disjoint from the unassigned blocks and have `m1 |U|` sites in total. -/
structure PairAsg {M : ℕ} (J : Fin M → Finset (Fin n)) (m1 : ℕ) (U : Finset (Fin M))
    (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW) : Prop where
  psd : A.PosSemidef
  comm : ∀ c, c ∉ U → ∀ X : LatW, ActsOn (r + 1) (r' + 1) α (J c) X → Commute A X
  commQ : ∀ b, Commute A (latQ (r + 1) (r' + 1) α (J b))
  disj : ∀ c, c ∉ U → ∀ x, Disjoint (R x) (J c)
  le : ∀ x, (latPair (q := q) α (R x) x.1 x.2 - A).PosSemidef
  card : U.card * m1 = ∑ x, (R x).card

/-- The empty assignment: `A = 1`. -/
theorem PairAsg.init (hq : 1 ≤ q) {M : ℕ} (J : Fin M → Finset (Fin n)) (m1 : ℕ) :
    PairAsg (r := r) (r' := r') J m1 ∅ (fun _ => ∅) (1 : LatW) where
  psd := PosSemidef.one
  comm _ _ X _ := Commute.one_left X
  commQ _ := Commute.one_left _
  disj _ _ _ := Finset.disjoint_empty_left _
  le x := by
    show (latPair (q := q) α (∅ : Finset (Fin n)) x.1 x.2 - (1 : LatW)).PosSemidef
    rw [latPair_empty hq, sub_self]
    exact PosSemidef.zero
  card := by simp

/-- Assigning the pair `x` to the unassigned block `c`: `A` becomes `A · Ω^x_{J c}`. -/
theorem PairAsg.assign (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m1 : ℕ} (hJc : ∀ b, (J b).card = m1) {U : Finset (Fin M)}
    {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW} (h : PairAsg J m1 U R A) {c : Fin M}
    (hc : c ∉ U) (x : Fin (r + 1) × Fin (r' + 1)) :
    PairAsg J m1 (insert c U) (Function.update R x (R x ∪ J c)) (A * latPair α (J c) x.1 x.2) where
  psd := Rqc.posSemidef_mul_of_commute h.psd (posSemidef_latPair α hq (J c) x.1 x.2)
    (h.comm c hc _ (actsOn_latPair hq (J c) x.1 x.2))
  comm c' hc' X hX := by
    have hne : c ≠ c' := fun e => hc' (Finset.mem_insert.2 (Or.inl e.symm))
    have hc'U : c' ∉ U := fun hm => hc' (Finset.mem_insert.2 (Or.inr hm))
    exact (h.comm c' hc'U X hX).mul_left
      ((actsOn_latPair hq (J c) x.1 x.2).commute_of_disjoint (hJd c c' hne) hX)
  commQ b := (h.commQ b).mul_left (w_commute_latPair_latQ hq hJd c b x.1 x.2)
  disj c' hc' y := by
    have hne : c ≠ c' := fun e => hc' (Finset.mem_insert.2 (Or.inl e.symm))
    have hc'U : c' ∉ U := fun hm => hc' (Finset.mem_insert.2 (Or.inr hm))
    by_cases hy : y = x
    · rw [hy, Function.update_self]
      exact Finset.disjoint_union_left.2 ⟨h.disj c' hc'U x, hJd c c' hne⟩
    · rw [Function.update_of_ne hy]
      exact h.disj c' hc'U y
  le y := by
    have hAΩ : Commute A (latPair α (J c) x.1 x.2) := h.comm c hc _ (actsOn_latPair hq (J c) x.1 x.2)
    by_cases hy : y = x
    · rw [hy, Function.update_self, ← latPair_mul_of_disjoint hq (h.disj c hc x) x.1 x.2, ← Matrix.sub_mul]
      exact Rqc.posSemidef_mul_of_commute (h.le x) (posSemidef_latPair α hq (J c) x.1 x.2)
        (((actsOn_latPair hq (R x) x.1 x.2).commute_of_disjoint (h.disj c hc x)
          (actsOn_latPair hq (J c) x.1 x.2)).sub_left hAΩ)
    · rw [Function.update_of_ne hy]
      have e : latPair α (R y) y.1 y.2 - A * latPair α (J c) x.1 x.2 =
          (latPair α (R y) y.1 y.2 - A) + A * (1 - latPair α (J c) x.1 x.2) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        abel
      rw [e]
      exact (h.le y).add (Rqc.posSemidef_mul_of_commute h.psd (posSemidef_one_sub_latPair α hq (J c) x.1 x.2)
        ((Commute.one_right A).sub_right hAΩ))
  card := by
    have hpt : ∀ y, (Function.update R x (R x ∪ J c) y).card = (R y).card + if y = x then m1 else 0 := by
      intro y
      by_cases hy : y = x
      · rw [hy, Function.update_self, ite_eq_left rfl, Finset.card_union_of_disjoint (h.disj c hc x), hJc]
      · rw [Function.update_of_ne hy, ite_eq_right hy, add_zero]
    rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_add_distrib, ← h.card,
      Finset.card_insert_of_notMem hc, Nat.add_mul, Nat.one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Base case of the union bound, for a state with capped pair weights.** For `σ ⪰ 0` with
`tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for every region `B` and pair `x`: with all blocks of the assignment assigned, some
pair `x` carries at least `|U|/P` blocks (pigeonhole), `A ≤ Ω^x_{R x}`, so `tr(A σ) ≤ (32 P)^{-|U|} + η`. -/
theorem PairAsg.re_trace_le_of_caps (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)} {m1 : ℕ}
    {U : Finset (Fin M)} {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW} (h : PairAsg J m1 U R A)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1)) {η : ℝ} {σ : LatW}
    (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) :
    (A * σ).trace.re ≤ (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card + η := by
  have hsum : ∑ _x : Fin (r + 1) × Fin (r' + 1), U.card * m1 ≤
      ∑ x : Fin (r + 1) × Fin (r' + 1), (r + 1) * (r' + 1) * (R x).card :=
    le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, h.card])
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_le_of_sum_le ⟨((0 : Fin (r + 1)), (0 : Fin (r' + 1))), Finset.mem_univ _⟩ hsum
  have h1 : 0 ≤ ((latPair α (R x) x.1 x.2 - A) * σ).trace.re :=
    Rqc.re_trace_mul_nonneg (h.le x) hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h1
  have h2 := hcap (R x) x.1 x.2
  have hP : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have h3 : (1 : ℝ) / ((q : ℝ) ^ (R x).card) ^ 2 ≤ (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card := by
    have hnat : (32 * ((r + 1) * (r' + 1))) ^ U.card ≤ (q ^ (R x).card) ^ 2 :=
      w_pow_le_sq hq (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r')) hm1 hx
    rw [_root_.one_div_pow]
    refine one_div_le_one_div_of_le (pow_pos (mul_pos (by norm_num) hP) _) ?_
    exact_mod_cast hnat
  linarith

/-- The pair weights of `Φ^T ρ`, for an input `ρ` supported on the global `Q = 1 − pairProj`, are capped:
`tr(Ω^x_B Φ^T ρ) ≤ q^{-2|B|} + η` (Lemma 5.2 with the global pair weight `0`). -/
theorem latPair_annChan_cap (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) :
    (latPair α B i j * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η := by
  have h2 := w_latPair_weight_le hq hn B i j hS hρ
  rwa [globalPair_weight_eq_zero hρ.1 hQ i j, add_zero] at h2

/-- **Base case of the union bound.** With all blocks of the assignment assigned, some pair `x` carries at least
`|U|/P` blocks (pigeonhole), `A ≤ Ω^x_{R x}`, and Lemma 5.2 bounds the weight of `Ω^x_{R x}` by
`q^{-2|R x|} + η ≤ (32 P)^{-|U|} + η`. -/
theorem PairAsg.re_trace_le (hq : 2 ≤ q) (hn : 2 ≤ n) {M : ℕ} {J : Fin M → Finset (Fin n)} {m1 : ℕ}
    {U : Finset (Fin M)} {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW} (h : PairAsg J m1 U R A)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1)) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (A * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
      (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card + η :=
  h.re_trace_le_of_caps (by omega) hm1 (posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1)
    (latPair_annChan_cap hq hn hS hρ hQ)

/-- **Lemma 5.1 under a trace.** For `A ⪰ 0` that commutes with the operators on `B`, and `C ⪰ 0` that commutes
with `A`, `Q_B` and the pair projectors of `B`:
`tr(A (1 − Q_B) C σ) ≤ 2 Σ_{ij} tr(A Ω^{ij}_B C σ)`, if `2(p + p') ≤ q^{|B|}`. -/
theorem re_trace_compl_latQ_le (hq : 1 ≤ q) {B : Finset (Fin n)} (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card)
    {A C σ : LatW} (hA : A.PosSemidef) (hAB : ∀ X, ActsOn (r + 1) (r' + 1) α B X → Commute A X)
    (hC : C.PosSemidef) (hAC : Commute A C) (hBC : Commute (latQ (r + 1) (r' + 1) α B) C)
    (hΩC : ∀ i j, Commute (latPair (q := q) α B i j) C) (hσ : σ.PosSemidef) :
    (A * ((1 - latQ (r + 1) (r' + 1) α B) * C) * σ).trace.re ≤
      2 * ∑ i, ∑ j, (A * latPair α B i j * C * σ).trace.re := by
  have hα' : (1 : ℝ) / 2 ≤ pairAlpha (q ^ B.card) (r + 1) (r' + 1) := pairAlpha_ge_half hα
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) hα').trans_eq (by norm_num)
  have hdom : (((2 : ℝ) : ℂ) • (∑ i, ∑ j, latPair (q := q) α B i j) -
      (1 - latQ (r + 1) (r' + 1) α B)).PosSemidef :=
    (pairDominated_localPairProj hq B (lt_of_lt_of_le (by norm_num) hα')).mono hq hinv
  have hW : ActsOn (r + 1) (r' + 1) α B (∑ i, ∑ j, latPair (q := q) α B i j) :=
    ActsOn.sum _ fun i _ => ActsOn.sum _ fun j _ => actsOn_latPair hq B i j
  have hWC : Commute (∑ i, ∑ j, latPair (q := q) α B i j) C := by
    rw [commute_iff_eq, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hΩC i j).eq
  have h := w_re_trace_dom_le hA hdom (hAB _ hW) (hAB _ (actsOn_latQ (r + 1) (r' + 1) α B).one_sub) hC hAC hWC
    ((Commute.one_left C).sub_left hBC) hσ
  refine h.trans_eq ?_
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- **The union bound over assignments, for a state with capped pair weights.** For `σ ⪰ 0` with
`tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for every region `B` and pair `x`, an assignment with certificate
`PairAsg J m1 U R A` and a set `S` of unassigned blocks,
`tr(A Π_{b ∈ S} (1 − Q_b) σ) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)`, `P = (r + 1)(r' + 1)`. -/
theorem PairAsg.re_trace_mul_cylProj_le_of_caps (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m1 : ℕ} (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {η : ℝ} {σ : LatW} (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) (S : Finset (Fin M)) :
    ∀ (U : Finset (Fin M)) (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW),
      PairAsg J m1 U R A → (∀ b ∈ S, b ∉ U) →
      (A * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * σ).trace.re ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S.card *
          ((1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + S.card) + η) := by
  have hfam : IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) := w_isProjFamily_latQ hJd
  induction S using Finset.induction_on with
  | empty =>
    intro U R A h _
    rw [cylProj_empty, Matrix.mul_one, Finset.card_empty, pow_zero, one_mul, add_zero]
    exact h.re_trace_le_of_caps hq hm1 hσ hcap
  | insert c S' hcS ih =>
    intro U R A h hSU
    have hcU : c ∉ U := hSU c (Finset.mem_insert_self c S')
    have hS'U : ∀ b ∈ S', b ∉ insert c U := fun b hb hm => by
      rcases Finset.mem_insert.1 hm with hbc | hbU
      · rw [hbc] at hb
        exact hcS hb
      · exact hSU b (Finset.mem_insert_of_mem hb) hbU
    have hterm : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (A * latPair α (J c) i j * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S' * σ).trace.re ≤
          (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S'.card *
            ((1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + 1 + S'.card) + η) := fun i j => by
      have h' := ih (insert c U) _ _ (h.assign hq hJd hJc hcU (i, j)) hS'U
      rw [Finset.card_insert_of_notMem hcU] at h'
      exact h'
    have hcomC : ∀ {X : LatW}, (∀ b, Commute X (latQ (r + 1) (r' + 1) α (J b))) →
        Commute X (cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S') := fun hX =>
      w_commute_cylProj hX S'
    have hαc : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (J c).card := by
      rw [hJc c]
      exact hα
    have hstep := re_trace_compl_latQ_le hq hαc h.psd (h.comm c hcU) (hfam.posSemidef_cylProj S')
      (hcomC h.commQ) (hcomC (hfam.comm c))
      (fun i j => hcomC fun b => w_commute_latPair_latQ hq hJd c b i j) hσ
    rw [hfam.cylProj_insert c S', Finset.card_insert_of_notMem hcS]
    refine hstep.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j) zero_le_two).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact w_step_arith (Nat.cast_mul (r + 1) (r' + 1) : (((r + 1) * (r' + 1) : ℕ) : ℝ) = _).symm U.card S'.card

/-- **The union bound over assignments.** For an assignment with certificate `PairAsg J m1 U R A` and a set `S` of
unassigned blocks,
`tr(A Π_{b ∈ S} (1 − Q_b) Φ^T ρ) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)`, `P = (r + 1)(r' + 1)`. -/
theorem PairAsg.re_trace_mul_cylProj_le (hq : 2 ≤ q) (hn : 2 ≤ n) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m1 : ℕ} (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLaw n q T) 1 1 η)
    {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (S : Finset (Fin M)) :
    ∀ (U : Finset (Fin M)) (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW),
      PairAsg J m1 U R A → (∀ b ∈ S, b ∉ U) →
      (A * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S.card *
          ((1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + S.card) + η) :=
  PairAsg.re_trace_mul_cylProj_le_of_caps (by omega) hJd hJc hm1 hα
    (posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1) (latPair_annChan_cap hq hn hS hρ hQ) S

end Lattice

/-! ## Lemma W -/

/-- **The conclusion of Lemma W**, in the style of `PairWeightLeI`: after `T` i.i.d. uniformly random gates, the
weight of the bad patterns of the blocks `J b` (fewer than half of the blocks pair-free) is at most `τ`, for every
input state supported on the global `Q = 1 − pairProj`. -/
def BadWeightLeI (n q r r' : ℕ) {M : ℕ} (J : Fin M → Finset (Fin n)) (T : ℕ) (τ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      (Rqc.badProj (fun b => latQ (r + 1) (r' + 1) α (J b)) * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤ τ

section LemmaW

variable {r r' : ℕ}

/-- **Lemma W.** Let `J b`, `b < M`, be pairwise disjoint blocks of `m1` sites with
`(32 P)^P ≤ q^{2 m1}`, `P = (r + 1)(r' + 1)`, and `2(p + p') ≤ q^{m1}`. If the law of `T` i.i.d. uniformly random
gates has `(1,1)` parallel error at most `η`, then for every input supported on the global `Q` the weight of the
patterns with fewer than half of the blocks pair-free is at most `2^{-M} + (4 P)^M η`. -/
theorem badWeightLeI_of_parErrLe (hq : 2 ≤ q) (hn : 2 ≤ n) {M m1 : ℕ} (J : Fin M → Finset (Fin n))
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hS : ParErrLe (iidLaw n q T) 1 1 η) :
    BadWeightLeI n q r r' J T ((1 / 2 : ℝ) ^ M + (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1))) ^ M * η) := by
  intro α _ _ ρ hρ hQ
  have hq1 : 1 ≤ q := by omega
  have hfam : IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) := w_isProjFamily_latQ hJd
  have hσ := posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1
  have hP1 : (1 : ℝ) ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have hPeq : (((r + 1) * (r' + 1) : ℕ) : ℝ) = ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add_one, Nat.cast_add_one]
  have hterm : ∀ S ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)),
      (cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
        (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η := by
    intro S hSmem
    have hcard : S.card = M / 2 + 1 := (Finset.mem_powersetCard.1 hSmem).2
    have hle : S.card ≤ M := (Finset.card_le_univ S).trans_eq (Fintype.card_fin M)
    have h := PairAsg.re_trace_mul_cylProj_le hq hn hJd hJc hm1 hα hS hρ hQ S ∅ (fun _ => ∅) 1
      (PairAsg.init hq1 J m1) (fun b _ => Finset.notMem_empty b)
    rw [Matrix.one_mul, Finset.card_empty, zero_add] at h
    exact h.trans (w_final_arith hP1 hη (by omega) hle)
  have hB : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η :=
    add_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) _) hη)
  have hch : ((M.choose (M / 2 + 1) : ℕ) : ℝ) ≤ 2 ^ M := by
    exact_mod_cast Nat.choose_le_two_pow M (M / 2 + 1)
  refine (hfam.re_trace_badProj_mul_le hσ).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hPeq,
    ← w_count_arith (((r + 1) * (r' + 1) : ℕ) : ℝ) η M]
  exact mul_le_mul_of_nonneg_right hch hB

end LemmaW

end StrongKDesign

end
