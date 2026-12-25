import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight

/-!
# The product weight lemma with a parameter `λ` and blocks of at least `m` sites

The generalisation of the union bound of `Designs/Strong/Additive/HigherMoments/Criteria/WitnessWeight.lean` (Lemma W,
step (d)) used by the cells of the expander single-log theorem. Sector `(r + 1, r' + 1)`, `P = (r + 1)(r' + 1)`. `J b`,
`b < M`, are pairwise disjoint blocks of at least `m` sites, `Q_b = latQ (J b)` the projector onto "no pair on the block
`b`", `Ω^x_B = latPair B i j` the pair projector of the region `B`. For a state `σ ⪰ 0` whose pair weights are capped,
`tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for every region `B` and pair `x`, and an integer parameter `λ ≥ 2` with
`(λ P)^P ≤ q^{2m}` and `2(p + p') ≤ q^m`,
`tr(Π_{b ∈ T}(1 − Q_b) σ) ≤ (2/λ)^{|T|} + (2P)^{|T|} η`.

The proof is that of `PairAsg.re_trace_mul_cylProj_le_of_caps` with `32` replaced by `λ` and the block sizes
`|J b| = m` replaced by `m ≤ |J b|`: the certificate `PairAsgGen` records `m |U| ≤ Σ_x |R x|`, which is all the
pigeonhole step uses. The final arithmetic is `(2P)^{|T|} (λ P)^{-|T|} = (2/λ)^{|T|}`. The private helpers `w_*` of
`Witness/PairWeight.lean` that the proof needs are copied here as `pw_*`.

## Main results

* `PairAsgGen`, `PairAsgGen.init`, `PairAsgGen.assign`: the certificate of a partial assignment of pairs to blocks
  of at least `m` sites.
* `PairAsgGen.re_trace_le_of_caps`: the base case, `tr(A σ) ≤ (λ P)^{-|U|} + η`.
* `PairAsgGen.re_trace_mul_cylProj_le_of_caps`: the union bound,
  `tr(A Π_{b ∈ S}(1 − Q_b) σ) ≤ (2P)^{|S|} ((λ P)^{-(|U| + |S|)} + η)`.
* **`re_trace_cylProj_le_of_caps_gen`**: the product weight lemma `tr(Π_{b ∈ T}(1 − Q_b) σ) ≤
  (2/λ)^{|T|} + (2P)^{|T|} η`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Arithmetic -/

section Arith

/-- `(λ P)^a ≤ (q^b)²` when `(λ P)^P ≤ q^{2 m}` and `a m ≤ P b`. -/
theorem pw_pow_le_sq (hq : 1 ≤ q) {lam P m a b : ℕ} (hP : 0 < P) (hm : (lam * P) ^ P ≤ q ^ (2 * m))
    (hab : a * m ≤ P * b) : (lam * P) ^ a ≤ (q ^ b) ^ 2 := by
  refine (Nat.pow_le_pow_iff_left hP.ne').1 ?_
  calc ((lam * P) ^ a) ^ P = ((lam * P) ^ P) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a P]
    _ ≤ (q ^ (2 * m)) ^ a := Nat.pow_le_pow_left hm a
    _ = q ^ (2 * (a * m)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ q ^ (2 * (P * b)) := Nat.pow_le_pow_right hq (Nat.mul_le_mul_left 2 hab)
    _ = ((q ^ b) ^ 2) ^ P := by rw [← pow_mul, ← pow_mul]; congr 1; ring

/-- The induction step of the union bound: `2 P` times the bound for one more assigned block. -/
theorem pw_step_arith {P a b L η : ℝ} (hab : a * b = P) (u s : ℕ) :
    2 * (a * (b * ((2 * P) ^ s * ((1 / (L * P)) ^ (u + 1 + s) + η)))) =
      (2 * P) ^ (s + 1) * ((1 / (L * P)) ^ (u + (s + 1)) + η) := by
  have e : u + 1 + s = u + (s + 1) := by omega
  rw [e, ← hab]
  generalize (1 / (L * (a * b))) ^ (u + (s + 1)) = Y
  ring

/-- `(2P)^t ((λ P)^{-t} + η) = (2/λ)^t + (2P)^t η`. -/
theorem pw_final_eq {P L η : ℝ} (hP : P ≠ 0) (t : ℕ) :
    (2 * P) ^ t * ((1 / (L * P)) ^ t + η) = (2 / L) ^ t + (2 * P) ^ t * η := by
  have e0 : 2 * P * (1 / (L * P)) = 2 / L := by
    rw [mul_one_div, show (2 : ℝ) * P = P * 2 from mul_comm _ _, show L * P = P * L from mul_comm _ _,
      mul_div_mul_left (2 : ℝ) L hP]
  rw [mul_add, ← mul_pow, e0]

end Arith

/-! ## Generic matrix lemmas -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix that commutes with every `Q b` commutes with every cylinder projector. -/
theorem pw_commute_cylProj {A : Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (hA : ∀ b, Commute A (Q b)) (T : Finset (Fin M)) : Commute A (cylProj Q T) := by
  rw [cylProj, commute_iff_eq, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ => (commute_patProj hA s).eq

end Generic

/-! ## Pair projectors and pair-free projectors of blocks -/

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- `Ω^{ij}_J Q_J = 0`. -/
theorem pw_latPair_mul_latQ (hq : 1 ≤ q) (J : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α J i j * latQ (r + 1) (r' + 1) α J = 0 := by
  have h := congrArg Matrix.conjTranspose (latQ_mul_latPair (α := α) hq J i j)
  rwa [Matrix.conjTranspose_mul, conjTranspose_latPair, conjTranspose_latQ, Matrix.conjTranspose_zero] at h

/-- The pair projectors of a block commute with the pair-free projectors of all blocks. -/
theorem pw_commute_latPair_latQ (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (c b : Fin M) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Commute (latPair (q := q) α (J c) i j) (latQ (r + 1) (r' + 1) α (J b)) := by
  by_cases hb : b = c
  · rw [hb, commute_iff_eq, pw_latPair_mul_latQ hq, latQ_mul_latPair hq]
  · exact (actsOn_latPair hq (J c) i j).commute_of_disjoint (hJd c b (Ne.symm hb))
      (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-- The pair-free projectors of pairwise disjoint blocks are a family of commuting projections. -/
theorem pw_isProjFamily_latQ {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) :
    IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) where
  herm b := conjTranspose_latQ (r + 1) (r' + 1) α (J b)
  idem b := latQ_mul_self (r + 1) (r' + 1) α (J b)
  comm b c := by
    by_cases h : b = c
    · subst h
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (hJd b c h) (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-! ## Partial assignments of pairs to blocks of at least `m` sites -/

/-- **Certificate of a partial assignment of pairs to blocks of at least `m` sites.** As `PairAsg`, with the
size condition `m |U| ≤ Σ_x |R x|` in place of the equality: `A` stands for the product of the pair projectors
`Ω^x_{J b}` over the assigned blocks `b ∈ U`, `R x` for the union of the blocks that carry the pair `x`. -/
structure PairAsgGen {M : ℕ} (J : Fin M → Finset (Fin n)) (m : ℕ) (U : Finset (Fin M))
    (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW) : Prop where
  psd : A.PosSemidef
  comm : ∀ c, c ∉ U → ∀ X : LatW, ActsOn (r + 1) (r' + 1) α (J c) X → Commute A X
  commQ : ∀ b, Commute A (latQ (r + 1) (r' + 1) α (J b))
  disj : ∀ c, c ∉ U → ∀ x, Disjoint (R x) (J c)
  le : ∀ x, (latPair (q := q) α (R x) x.1 x.2 - A).PosSemidef
  card : U.card * m ≤ ∑ x, (R x).card

/-- The empty assignment: `A = 1`. -/
theorem PairAsgGen.init (hq : 1 ≤ q) {M : ℕ} (J : Fin M → Finset (Fin n)) (m : ℕ) :
    PairAsgGen (r := r) (r' := r') J m ∅ (fun _ => ∅) (1 : LatW) where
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
theorem PairAsgGen.assign (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m : ℕ} (hJc : ∀ b, m ≤ (J b).card) {U : Finset (Fin M)}
    {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW} (h : PairAsgGen J m U R A) {c : Fin M}
    (hc : c ∉ U) (x : Fin (r + 1) × Fin (r' + 1)) :
    PairAsgGen J m (insert c U) (Function.update R x (R x ∪ J c)) (A * latPair α (J c) x.1 x.2) where
  psd := Rqc.posSemidef_mul_of_commute h.psd (posSemidef_latPair α hq (J c) x.1 x.2)
    (h.comm c hc _ (actsOn_latPair hq (J c) x.1 x.2))
  comm c' hc' X hX := by
    have hne : c ≠ c' := fun e => hc' (Finset.mem_insert.2 (Or.inl e.symm))
    have hc'U : c' ∉ U := fun hm => hc' (Finset.mem_insert.2 (Or.inr hm))
    exact (h.comm c' hc'U X hX).mul_left
      ((actsOn_latPair hq (J c) x.1 x.2).commute_of_disjoint (hJd c c' hne) hX)
  commQ b := (h.commQ b).mul_left (pw_commute_latPair_latQ hq hJd c b x.1 x.2)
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
    have hpt : ∀ y, (Function.update R x (R x ∪ J c) y).card =
        (R y).card + if y = x then (J c).card else 0 := by
      intro y
      by_cases hy : y = x
      · rw [hy, Function.update_self, ite_eq_left rfl, Finset.card_union_of_disjoint (h.disj c hc x)]
      · rw [Function.update_of_ne hy, ite_eq_right hy, add_zero]
    rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_add_distrib, Finset.card_insert_of_notMem hc,
      Nat.add_mul, Nat.one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Nat.add_le_add h.card (hJc c)

/-- **Base case of the union bound.** For `σ ⪰ 0` with `tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for every region `B` and
pair `x`: some pair `x` has `P |R x| ≥ m |U|` (pigeonhole), `A ≤ Ω^x_{R x}`, so `tr(A σ) ≤ (λ P)^{-|U|} + η`
when `(λ P)^P ≤ q^{2m}`. -/
theorem PairAsgGen.re_trace_le_of_caps (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)} {m : ℕ}
    {U : Finset (Fin M)} {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW}
    (h : PairAsgGen J m U R A) {lam : ℕ} (hlam : 1 ≤ lam)
    (hm : (lam * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m)) {η : ℝ} {σ : LatW}
    (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) :
    (A * σ).trace.re ≤ (1 / ((lam : ℝ) * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card + η := by
  have hsum : ∑ _x : Fin (r + 1) × Fin (r' + 1), U.card * m ≤
      ∑ x : Fin (r + 1) × Fin (r' + 1), (r + 1) * (r' + 1) * (R x).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ h.card
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_le_of_sum_le ⟨((0 : Fin (r + 1)), (0 : Fin (r' + 1))), Finset.mem_univ _⟩ hsum
  have h1 : 0 ≤ ((latPair α (R x) x.1 x.2 - A) * σ).trace.re :=
    Rqc.re_trace_mul_nonneg (h.le x) hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h1
  have h2 := hcap (R x) x.1 x.2
  have hP : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have hL : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.2 (by omega)
  have h3 : (1 : ℝ) / ((q : ℝ) ^ (R x).card) ^ 2 ≤
      (1 / ((lam : ℝ) * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card := by
    have hnat : (lam * ((r + 1) * (r' + 1))) ^ U.card ≤ (q ^ (R x).card) ^ 2 :=
      pw_pow_le_sq hq (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r')) hm hx
    rw [_root_.one_div_pow]
    refine one_div_le_one_div_of_le (pow_pos (mul_pos hL hP) _) ?_
    exact_mod_cast hnat
  linarith

/-- **The union bound over assignments.** For `σ ⪰ 0` with capped pair weights, an assignment with certificate
`PairAsgGen J m U R A` and a set `S` of unassigned blocks,
`tr(A Π_{b ∈ S} (1 − Q_b) σ) ≤ (2 P)^{|S|} ((λ P)^{-(|U| + |S|)} + η)`, `P = (r + 1)(r' + 1)`. -/
theorem PairAsgGen.re_trace_mul_cylProj_le_of_caps (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m : ℕ} (hJc : ∀ b, m ≤ (J b).card) {lam : ℕ}
    (hlam : 1 ≤ lam) (hm : (lam * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {η : ℝ} {σ : LatW} (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) (S : Finset (Fin M)) :
    ∀ (U : Finset (Fin M)) (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW),
      PairAsgGen J m U R A → (∀ b ∈ S, b ∉ U) →
      (A * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * σ).trace.re ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S.card *
          ((1 / ((lam : ℝ) * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + S.card) + η) := by
  have hfam : IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) := pw_isProjFamily_latQ hJd
  induction S using Finset.induction_on with
  | empty =>
    intro U R A h _
    rw [cylProj_empty, Matrix.mul_one, Finset.card_empty, pow_zero, one_mul, add_zero]
    exact h.re_trace_le_of_caps hq hlam hm hσ hcap
  | insert c S' hcS ih =>
    intro U R A h hSU
    have hcU : c ∉ U := hSU c (Finset.mem_insert_self c S')
    have hS'U : ∀ b ∈ S', b ∉ insert c U := fun b hb hmem => by
      rcases Finset.mem_insert.1 hmem with hbc | hbU
      · rw [hbc] at hb
        exact hcS hb
      · exact hSU b (Finset.mem_insert_of_mem hb) hbU
    have hterm : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (A * latPair α (J c) i j * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S' * σ).trace.re ≤
          (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S'.card *
            ((1 / ((lam : ℝ) * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + 1 + S'.card) + η) := fun i j => by
      have h' := ih (insert c U) _ _ (h.assign hq hJd hJc hcU (i, j)) hS'U
      rw [Finset.card_insert_of_notMem hcU] at h'
      exact h'
    have hcomC : ∀ {X : LatW}, (∀ b, Commute X (latQ (r + 1) (r' + 1) α (J b))) →
        Commute X (cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S') := fun hX =>
      pw_commute_cylProj hX S'
    have hαc : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (J c).card := hα.trans (Nat.pow_le_pow_right hq (hJc c))
    have hstep := re_trace_compl_latQ_le hq hαc h.psd (h.comm c hcU) (hfam.posSemidef_cylProj S')
      (hcomC h.commQ) (hcomC (hfam.comm c))
      (fun i j => hcomC fun b => pw_commute_latPair_latQ hq hJd c b i j) hσ
    rw [hfam.cylProj_insert c S', Finset.card_insert_of_notMem hcS]
    refine hstep.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j) zero_le_two).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact pw_step_arith (Nat.cast_mul (r + 1) (r' + 1) : (((r + 1) * (r' + 1) : ℕ) : ℝ) = _).symm U.card S'.card

/-- **The product weight lemma with parameter `λ`.** For pairwise disjoint blocks `J b` of at least `m` sites and
a state `σ ⪰ 0` with capped pair weights `tr(Ω^{ij}_B σ) ≤ q^{-2|B|} + η`, if `(λ P)^P ≤ q^{2m}` and
`2(p + p') ≤ q^m`, `P = (r + 1)(r' + 1)`, then `tr(σ Π_{b ∈ T}(1 − Q_{J b})) ≤ (2/λ)^{|T|} + (2P)^{|T|} η`. -/
theorem re_trace_cylProj_le_of_caps_gen (hq : 1 ≤ q) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m : ℕ} (hJc : ∀ b, m ≤ (J b).card) {lam : ℕ}
    (hlam : 2 ≤ lam) (hm : (lam * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {η : ℝ} (hη : 0 ≤ η) {σ : LatW} (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) (T : Finset (Fin M)) :
    (Rqc.cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) T * σ).trace.re ≤
      (2 / (lam : ℝ)) ^ T.card + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ T.card * η := by
  have _hη := hη
  have hP : (((r + 1) * (r' + 1) : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))).ne'
  have h := PairAsgGen.re_trace_mul_cylProj_le_of_caps hq hJd hJc (by omega) hm hα hσ hcap T ∅
    (fun _ => ∅) 1 (PairAsgGen.init hq J m) (fun b _ => Finset.notMem_empty b)
  rw [Matrix.one_mul, Finset.card_empty, zero_add, pw_final_eq hP] at h
  exact h

end Lattice

end StrongKDesign

end
