import RqcLean.Channel.EffectFactor
import RqcLean.Channel.Link

/-!
# Every tester is the acceptance operator of an adaptive experiment

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.1 after (3.4): "every positive effect with these
normalization constraints is a physical test" (Chiribella–D'Ariano–Perinotti; Gutoski–Watrous). Here the converse
direction of the tester representation is proved for testers on `Wires ι ι r` (the same space `ι` for the input and
the output of each round): for every tester `0 ⪯ T ⪯ N` (`IsTester r T`) there is a sequential experiment on `ι` with
a finite memory, namely an input state `ρ`, trace-preserving Kraus channels `K j` (two Kraus operators each) before
query `j`, and an effect `0 ⪯ F ⪯ 1` after the last query, such that for every family of matrices `V j` applied to
the system in the queries

  `Tr(F · Φ_V(ρ)) = Tr(T · J(V))`,   `J(V) = linkOp V = ⊗ⱼ |Vⱼ⟩⟩⟨⟨Vⱼ|` (`RqcLean/Channel/Link.lean`).

The identity holds for all matrices `V j`, not only unitaries. The memory is `RealMem ι (r + 1)`
`= Σ k : Fin (r + 1), Wires ι ι k × ι`, a type in the universe of `ι`.

## Construction (square-root / factorization construction)

Write the co-strategy as `N_{k+1} = 1_{O} ⊗ Ξ_{k+1}`, `Tr_{I} Ξ_{k+1} = N_k`, and factor `Ξ_{k+1} = Rᴴ R`. By induction
on `k` there are `B_k` with `B_kᴴ B_k = N_k` and channels such that after `k` queries the state is the pure state
`E_k B_k |t_k⟩⟩`, `t_k = tvec V` (`E_k` the embedding of `Wires ι ι k` into `ι × RealMem`). The reshaped matrix
`A = R` (`reshapeRight`) satisfies `Aᴴ A = Tr_I(Rᴴ R) = N_k = B_kᴴ B_k`, so `A = W B_k` with a contraction `W`
(`exists_contraction_mul_eq`, a Moore–Penrose construction). The next channel has the Kraus operators
`C = E_in W E_kᴴ` and `D` with `Dᴴ D = 1 − Cᴴ C`; `D` annihilates the reachable states (`D E_k B_k = 0`), and the
query maps `E_in A |t_k⟩⟩` to `E_{k+1} B_{k+1} |t_{k+1}⟩⟩` with `B_{k+1} = 1_O ⊗ R` (`idLastOut R`). Finally
`T ⪯ N_r = B_rᴴ B_r` gives `T = B_rᴴ F₀ B_r` with an effect `F₀` (`exists_effect_factor`), and `F = E_r F₀ E_rᴴ`.

## Main results

* `exists_contraction_mul_eq`: `Aᴴ A = Bᴴ B → A = W B` with `Wᴴ W ⪯ 1`;
* `exists_effect_factor`: `0 ⪯ T ⪯ Bᴴ B → T = Bᴴ F B` with `0 ⪯ F ⪯ 1`;
* `seqStep`, `seqOutput`: the output state of a sequential experiment;
* `exists_seqOutput_eq_of_isCoStrategy`: the induction (pure states along a co-strategy);
* `IsTester.exists_seqRealization`: every tester is realized by a sequential experiment.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Factorizations through contractions -/

section Factor

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [DecidableEq q]

/-- **Factorization through a contraction.** If `Aᴴ A = Bᴴ B`, then `A = W B` for a contraction `W`
(`Wᴴ W ⪯ 1`). With `X` the Hermitian pseudo-inverse of `H = Bᴴ B`, `W = A X Bᴴ`. -/
theorem exists_contraction_mul_eq {A : Matrix p n ℂ} {B : Matrix q n ℂ} (h : Aᴴ * A = Bᴴ * B) :
    ∃ W : Matrix p q ℂ, A = W * B ∧ (1 - Wᴴ * W).PosSemidef := by
  have hHh : (Bᴴ * B).IsHermitian := (posSemidef_conjTranspose_mul_self B).isHermitian
  have hH' : (Bᴴ * B)ᴴ = Bᴴ * B := hHh
  obtain ⟨X, hX, h1, h2, -⟩ := exists_hermitian_penrose_of_isHermitian hHh
  -- `(1 - H X) H = 0`
  have hz0 : (1 - Bᴴ * B * X) * (Bᴴ * B) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  have hz : A * (1 - X * (Bᴴ * B)) = 0 := by
    rw [← conjTranspose_mul_self_eq_zero]
    have e : (A * (1 - X * (Bᴴ * B)))ᴴ * (A * (1 - X * (Bᴴ * B))) =
        (1 - Bᴴ * B * X) * (Aᴴ * A) * (1 - X * (Bᴴ * B)) := by
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hX, hH']
      simp only [Matrix.mul_assoc]
    rw [e, h, hz0, Matrix.zero_mul]
  refine ⟨A * X * Bᴴ, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
    rw [Matrix.mul_assoc (A * X), Matrix.mul_assoc A X, ← hz]
  · have hWW : (A * X * Bᴴ)ᴴ * (A * X * Bᴴ) = B * X * Bᴴ := by
      have e : (A * X * Bᴴ)ᴴ * (A * X * Bᴴ) = B * (X * (Aᴴ * A) * X) * Bᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX]
        simp only [Matrix.mul_assoc]
      rw [e, h, h2]
    have hP : (B * X * Bᴴ) * (B * X * Bᴴ) = B * X * Bᴴ := by
      calc (B * X * Bᴴ) * (B * X * Bᴴ) = B * (X * (Bᴴ * B) * X) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * X * Bᴴ := by rw [h2]
    have hPh : (B * X * Bᴴ)ᴴ = B * X * Bᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
    have e : (1 - B * X * Bᴴ)ᴴ * (1 - B * X * Bᴴ) = 1 - B * X * Bᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP, sub_self, sub_zero]
    rw [hWW, ← e]
    exact posSemidef_conjTranspose_mul_self _

/-- For an isometry `E` (`Eᴴ E = 1`), `E Eᴴ ⪯ 1`. -/
theorem posSemidef_one_sub_mul_conjTranspose {E : Matrix q n ℂ} (hE : Eᴴ * E = 1) :
    (1 - E * Eᴴ).PosSemidef := by
  have hP : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
  have e : (1 - E * Eᴴ)ᴴ * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP, sub_self, sub_zero]
  rw [← e]
  exact posSemidef_conjTranspose_mul_self _

/-- For an isometry `E` and `0 ⪯ F ⪯ 1`, `0 ⪯ E F Eᴴ ⪯ 1`. -/
theorem posSemidef_one_sub_conj_isometry {E : Matrix q n ℂ} (hE : Eᴴ * E = 1) {F : Matrix n n ℂ}
    (hF : (1 - F).PosSemidef) : (1 - E * F * Eᴴ).PosSemidef := by
  have e : 1 - E * F * Eᴴ = (1 - E * Eᴴ) + E * (1 - F) * Eᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [e]
  exact (posSemidef_one_sub_mul_conjTranspose hE).add (hF.mul_mul_conjTranspose_same E)

/-- **An effect dominated by `Bᴴ B`.** If `0 ⪯ T ⪯ Bᴴ B`, then `T = Bᴴ F B` with `0 ⪯ F ⪯ 1`. -/
theorem exists_effect_factor {T : Matrix n n ℂ} {B : Matrix q n ℂ} (hT : T.PosSemidef)
    (hBT : (Bᴴ * B - T).PosSemidef) :
    ∃ F : Matrix q q ℂ, F.PosSemidef ∧ (1 - F).PosSemidef ∧ Bᴴ * F * B = T := by
  obtain ⟨G, F₀, hG, hGG, hF₀, hF₀1, hGFG, -⟩ :=
    exists_sqrt_factor_effect (posSemidef_conjTranspose_mul_self B) hT hBT
  obtain ⟨W, hGW, hW⟩ := exists_contraction_mul_eq (A := G) (B := B) (by rw [hG, hGG])
  refine ⟨Wᴴ * F₀ * W, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_conjTranspose] using hF₀.conjTranspose_mul_mul_same W
  · have e : 1 - Wᴴ * F₀ * W = (1 - Wᴴ * W) + Wᴴ * (1 - F₀) * W := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    rw [e]
    exact hW.add (hF₀1.conjTranspose_mul_mul_same W)
  · calc Bᴴ * (Wᴴ * F₀ * W) * B = (W * B)ᴴ * F₀ * (W * B) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = T := by rw [← hGW, hG, hGFG]

end Factor

/-! ## Embedding matrices and the reshaped factor -/

section Embed

variable {X Y Z : Type*}

/-- The matrix `∑ₓ |f x⟩⟨x|` of a map `f : X → Y`. -/
def embMat [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ := Matrix.of fun y x => if y = f x then 1 else 0

theorem embMat_apply [DecidableEq Y] (f : X → Y) (y : Y) (x : X) :
    embMat f y x = if y = f x then 1 else 0 := rfl

/-- The embedding matrix of an injection is an isometry. -/
theorem conjTranspose_embMat_mul_self [Fintype Y] [DecidableEq Y] [DecidableEq X] {f : X → Y}
    (hf : Function.Injective f) : (embMat f)ᴴ * embMat f = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, embMat_apply, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply, hf.eq_iff]

theorem embMat_comp [Fintype Y] [DecidableEq Y] [DecidableEq Z] (f : Y → Z) (g : X → Y) :
    embMat (f ∘ g) = embMat f * embMat g := by
  ext z x
  simp only [Matrix.mul_apply, embMat_apply, Function.comp_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The embedding matrix of an equivalence permutes the entries of a vector. -/
theorem embMat_equiv_mulVec [Fintype X] [DecidableEq Y] (e : X ≃ Y) (u : X → ℂ) :
    embMat e *ᵥ u = u ∘ e.symm := by
  funext y
  simp only [mulVec, dotProduct, embMat_apply, ite_mul, one_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    simp only [ite_eq_right_iff]
    intro h
    exact (hx (by rw [h, e.symm_apply_apply])).elim
  · simp

/-- Queries commute with an embedding that puts the last factor in the system register: for
`f (z, a) = (a, g z)`, `(V ⊗ 1) E_f = E_f (1 ⊗ V)`. -/
theorem kron_one_mul_embMat [Fintype X] [DecidableEq X] {M ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    [DecidableEq M] (g : X → M) (V : Matrix ι ι ℂ) :
    (V ⊗ₖ (1 : Matrix M M ℂ)) * embMat (fun p : X × ι => (p.2, g p.1)) =
      embMat (fun p : X × ι => (p.2, g p.1)) * ((1 : Matrix X X ℂ) ⊗ₖ V) := by
  ext ⟨x, m⟩ ⟨z, a⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, embMat_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    Matrix.one_apply]
  -- left: `∑ y m', V x y [m = m'] [y = a ∧ m' = g z]`; right: `∑ z' a', [x = a' ∧ m = g z'] [z' = z] V a' a`
  rw [Finset.sum_eq_single a, Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single (g z), Finset.sum_eq_single x]
    · by_cases hm : m = g z <;> simp [hm]
    · intro a' _ ha'; simp [Ne.symm ha']
    · simp
    · intro m' _ hm'; simp [hm']
    · simp
  · intro z' _ hz'; simp [hz']
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun m' _ => ?_
    simp [hy]
  · simp

variable [Fintype X] {a : Type*} [Fintype a]

/-- `R : (Y) × (X × a)` reshaped to `(Y × a) × X`: the last input index moves to the row side. -/
def reshapeRight (R : Matrix Y (X × a) ℂ) : Matrix (Y × a) X ℂ := Matrix.of fun p x => R p.1 (x, p.2)

omit [Fintype X] in
/-- `Aᴴ A = Tr_a(Rᴴ R)` for the reshaped matrix `A` of `R`. -/
theorem conjTranspose_reshapeRight_mul_self [Fintype Y] (R : Matrix Y (X × a) ℂ) :
    (reshapeRight R)ᴴ * reshapeRight R = ptraceRight (Rᴴ * R) := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, reshapeRight, Matrix.of_apply, ptraceRight_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

end Embed

/-! ## Sequential experiments -/

section Seq

variable {ι M κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype κ]

/-- One round of a sequential experiment: the channel with Kraus operators `K i` on system and memory, then the
query `V` on the system: `X ↦ (V ⊗ 1) (∑ᵢ Kᵢ X Kᵢᴴ) (V ⊗ 1)ᴴ`. -/
def seqStep (V : Matrix ι ι ℂ) (K : κ → Matrix (ι × M) (ι × M) ℂ) (X : Matrix (ι × M) (ι × M) ℂ) :
    Matrix (ι × M) (ι × M) ℂ :=
  (V ⊗ₖ (1 : Matrix M M ℂ)) * (∑ i, K i * X * (K i)ᴴ) * (V ⊗ₖ (1 : Matrix M M ℂ))ᴴ

/-- The output state of the sequential experiment with input `ρ`, channels `K j` and queries `V j`, rounds
`0, …, r − 1` in this order. -/
def seqOutput {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ)
    (V : Fin r → Matrix ι ι ℂ) : Matrix (ι × M) (ι × M) ℂ :=
  Fin.foldl r (fun X j => seqStep (V j) (K j) X) ρ

omit [DecidableEq ι] in
theorem seqOutput_zero (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin 0 → κ → Matrix (ι × M) (ι × M) ℂ)
    (V : Fin 0 → Matrix ι ι ℂ) : seqOutput ρ K V = ρ := by
  simp [seqOutput]

omit [DecidableEq ι] in
theorem seqOutput_succ {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ)
    (K : Fin (r + 1) → κ → Matrix (ι × M) (ι × M) ℂ)
    (V : Fin (r + 1) → Matrix ι ι ℂ) :
    seqOutput ρ K V = seqStep (V (Fin.last r)) (K (Fin.last r))
      (seqOutput ρ (fun j => K j.castSucc) (fun j => V j.castSucc)) := by
  rw [seqOutput, Fin.foldl_succ_last]
  rfl

end Seq

/-! ## The memory and the stage embeddings -/

section Stage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The memory of the realization of a tester with at most `R` rounds: before query `k`, the wires of the earlier
rounds and the input of round `k`. -/
abbrev RealMem (ι : Type*) (R : ℕ) := Σ k : Fin R, Wires ι ι k × ι

/-- The state before query `s`: memory `(earlier wires, input of round s)` at level `s`, the query input in the
system register. -/
def stageIn {R s : ℕ} (hs : s < R) : (Wires ι ι s × ι) × ι → ι × RealMem ι R :=
  fun p => (p.2, ⟨⟨s, hs⟩, p.1⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem stageIn_injective {R s : ℕ} (hs : s < R) : Function.Injective (stageIn (ι := ι) hs) := by
  intro p p' h
  have h1 : p.2 = p'.2 := congrArg Prod.fst h
  have h2' : (⟨⟨s, hs⟩, p.1⟩ : RealMem ι R) = ⟨⟨s, hs⟩, p'.1⟩ := congrArg Prod.snd h
  have h2 : p.1 = p'.1 := eq_of_heq (Sigma.mk.inj h2').2
  exact Prod.ext h2 h1

/-- The state after `r` queries: the wires of the first `r` rounds, the output of the last round in the system
register (for `r = 0`, a fixed point). -/
def stageMap {R : ℕ} (hR : 0 < R) (i₀ : ι) : (r : ℕ) → r ≤ R → Wires ι ι r → ι × RealMem ι R
  | 0, _ => fun _ => stageIn hR ((fun j => j.elim0, i₀), i₀)
  | s + 1, h => stageIn (Nat.lt_of_succ_le h) ∘ lastSplit ι ι s

omit [Fintype ι] [DecidableEq ι] in
theorem stageMap_injective {R : ℕ} (hR : 0 < R) (i₀ : ι) :
    ∀ (r : ℕ) (hr : r ≤ R), Function.Injective (stageMap hR i₀ r hr)
  | 0, _ => fun x y _ => Subsingleton.elim x y
  | s + 1, h => (stageIn_injective (Nat.lt_of_succ_le h)).comp (lastSplit ι ι s).injective

/-- `(1_O ⊗ R)ᴴ (1_O ⊗ R) = 1_O ⊗ Rᴴ R`. -/
theorem conjTranspose_idLastOut_mul_self {s : ℕ} (Rt : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) :
    (idLastOut Rt)ᴴ * idLastOut Rt = idLastOut (Rtᴴ * Rt) := by
  simp only [idLastOut, reindex_apply, conjTranspose_submatrix]
  rw [submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- The input state: the pure state at the point `stageMap 0`. -/
def initState {R : ℕ} (hR : 0 < R) (i₀ : ι) : Matrix (ι × RealMem ι R) (ι × RealMem ι R) ℂ :=
  embMat (stageMap hR i₀ 0 (Nat.zero_le R)) * (embMat (stageMap hR i₀ 0 (Nat.zero_le R)))ᴴ

theorem posSemidef_initState {R : ℕ} (hR : 0 < R) (i₀ : ι) : (initState hR i₀).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem trace_initState {R : ℕ} (hR : 0 < R) (i₀ : ι) : (initState hR i₀).trace = 1 := by
  rw [initState, trace_mul_comm, conjTranspose_embMat_mul_self (stageMap_injective hR i₀ 0 _), trace_one]
  simp

omit [DecidableEq ι] in
/-- `((1 ⊗ V) ψ)(z, b) = ∑_{a'} V b a' ψ(z, a')`. -/
theorem one_kronecker_mulVec {Z : Type*} [Fintype Z] [DecidableEq Z] (V : Matrix ι ι ℂ) (ψ : Z × ι → ℂ)
    (z : Z) (b : ι) : (((1 : Matrix Z Z ℂ) ⊗ₖ V) *ᵥ ψ) (z, b) = ∑ a', V b a' * ψ (z, a') := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp [kroneckerMap_apply]
  · intro z' _ hz'
    simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hz')]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem reshapeRight_mulVec {Y X : Type*} [Fintype X] (R : Matrix Y (X × ι) ℂ) (u : X → ℂ) (y : Y) (a' : ι) :
    (reshapeRight R *ᵥ u) (y, a') = ∑ x, R y (x, a') * u x := rfl

/-- `((1_O ⊗ R) u)(h, b, a) = ∑_{h', a'} R (h, a) (h', a') u(h', b, a')`. -/
theorem idLastOut_mulVec_snoc {s : ℕ} (Rt : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ)
    (u : Wires ι ι (s + 1) → ℂ) (h : Wires ι ι s) (b a : ι) :
    (idLastOut Rt *ᵥ u) (Fin.snoc (α := fun _ => ι × ι) h (b, a)) =
      ∑ h' : Wires ι ι s, ∑ a' : ι, Rt (h, a) (h', a') * u (Fin.snoc (α := fun _ => ι × ι) h' (b, a')) := by
  rw [mulVec, dotProduct, ← (lastSplit ι ι s).symm.sum_comp]
  simp only [Fintype.sum_prod_type, lastSplit_symm_apply, idLastOut_apply]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [Matrix.one_apply_ne (Ne.symm hb')]
  · simp

/-- The step of the induction: the query of round `s` takes `E_in (1 ⊗ V) A |t⟩⟩` to the state after the round,
with `B' = 1_O ⊗ R`. In vector form: `((1 ⊗ V) A) |t_s⟩⟩ = P (1_O ⊗ R) |t_{s+1}⟩⟩` with `P` the permutation of
`lastSplit`. -/
theorem kron_mul_reshapeRight_mulVec {s : ℕ} (Rt : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ)
    (V : Fin (s + 1) → Matrix ι ι ℂ) :
    (((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) * reshapeRight Rt) *ᵥ
        tvec (fun j => V j.castSucc) =
      (embMat (lastSplit ι ι s) * idLastOut Rt) *ᵥ tvec V := by
  rw [show (embMat (lastSplit ι ι s) * idLastOut Rt) *ᵥ tvec V =
      embMat (lastSplit ι ι s) *ᵥ (idLastOut Rt *ᵥ tvec V) from (Matrix.mulVec_mulVec _ _ _).symm,
    embMat_equiv_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨⟨h, a⟩, b⟩
  simp only [Function.comp_apply, lastSplit_symm_apply]
  rw [idLastOut_mulVec_snoc, one_kronecker_mulVec]
  simp only [reshapeRight_mulVec, tvec_snoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-! ## The induction along a co-strategy -/

/-- **Pure states along a co-strategy.** For a co-strategy `N` of `r ≤ R` rounds there are `B` with `Bᴴ B = N`
and trace-preserving channels (two Kraus operators each) such that, for all query matrices `V j`, the output of the
sequential experiment started in `initState` is `(E B) J(V) (E B)ᴴ`, `E` the embedding of the wires of `r` rounds
(`stageMap`) and `J(V) = linkOp V`. -/
theorem exists_seqOutput_eq_of_isCoStrategy {R : ℕ} (hR : 0 < R) (i₀ : ι) :
    ∀ (r : ℕ) (hr : r ≤ R) (N : Matrix (Wires ι ι r) (Wires ι ι r) ℂ), IsCoStrategy r N →
      ∃ B : Matrix (Wires ι ι r) (Wires ι ι r) ℂ, Bᴴ * B = N ∧
        ∃ K : Fin r → Bool → Matrix (ι × RealMem ι R) (ι × RealMem ι R) ℂ,
          (∀ j, ∑ b, (K j b)ᴴ * K j b = 1) ∧
          ∀ V : Fin r → Matrix ι ι ℂ, seqOutput (initState hR i₀) K V =
            embMat (stageMap hR i₀ r hr) * B * linkOp V * (embMat (stageMap hR i₀ r hr) * B)ᴴ
  | 0, hr, N, hN => by
    refine ⟨1, ?_, fun j => j.elim0, fun j => j.elim0, fun V => ?_⟩
    · rw [isCoStrategy_zero.1 hN, conjTranspose_one, Matrix.mul_one]
    · have hL : linkOp V = 1 := by
        ext x y
        rw [Subsingleton.elim x y, Matrix.one_apply_eq, linkOp_apply]
        simp
      rw [seqOutput_zero, hL, Matrix.mul_one, Matrix.mul_one, initState]
  | s + 1, hr, N, hN => by
    obtain ⟨Ξ, hΞ, rfl, N', hN', hpt⟩ := isCoStrategy_succ.1 hN
    obtain ⟨B, hB, K, hK, hout⟩ := exists_seqOutput_eq_of_isCoStrategy hR i₀ s (by omega) N' hN'
    obtain ⟨Rt, hRt⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hΞ
    have hs : s < R := Nat.lt_of_succ_le hr
    have hA : (reshapeRight Rt)ᴴ * reshapeRight Rt = Bᴴ * B := by
      rw [conjTranspose_reshapeRight_mul_self, ← hRt, hpt, hB]
    obtain ⟨W, hAW, hW⟩ := exists_contraction_mul_eq hA
    -- the embeddings before (`E`) and after (`Ein`) the new channel
    have hE : (embMat (stageMap hR i₀ s (by omega)))ᴴ * embMat (stageMap hR i₀ s (by omega)) = 1 :=
      conjTranspose_embMat_mul_self (stageMap_injective hR i₀ s _)
    have hEin : (embMat (stageIn (ι := ι) hs))ᴴ * embMat (stageIn (ι := ι) hs) = 1 :=
      conjTranspose_embMat_mul_self (stageIn_injective hs)
    set E := embMat (stageMap hR i₀ s (by omega)) with hEdef
    set Ein := embMat (stageIn (ι := ι) hs) with hEindef
    set C := Ein * W * Eᴴ with hCdef
    have hCC : Cᴴ * C = E * (Wᴴ * W) * Eᴴ := by
      rw [hCdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Einᴴ Ein, hEin, Matrix.one_mul]
    have hC : (1 - Cᴴ * C).PosSemidef := by
      rw [hCC]
      exact posSemidef_one_sub_conj_isometry (n := Wires ι ι s) hE hW
    obtain ⟨D, hD⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hC
    -- `D` annihilates the reachable states
    have hDEB : D * (E * B) = 0 := by
      rw [← conjTranspose_mul_self_eq_zero]
      have e1 : (D * (E * B))ᴴ * (D * (E * B)) = (E * B)ᴴ * (Dᴴ * D) * (E * B) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      have e2 : (E * B)ᴴ * (E * B) = Bᴴ * B := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
      have e3 : (E * B)ᴴ * (E * (Wᴴ * W) * Eᴴ) * (E * B) = (W * B)ᴴ * (W * B) := by
        rw [conjTranspose_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul, ← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
      rw [e1, ← hD, hCC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e2, e3, ← hAW, hA, sub_self]
    have hCEB : C * (E * B) = Ein * reshapeRight Rt := by
      rw [hCdef, hAW]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
    let Knew : Bool → Matrix (ι × RealMem ι R) (ι × RealMem ι R) ℂ := fun b => cond b C D
    refine ⟨idLastOut Rt, ?_,
      Fin.snoc (α := fun _ => Bool → Matrix (ι × RealMem ι R) (ι × RealMem ι R) ℂ) K Knew,
      fun j => ?_, fun V => ?_⟩
    · -- `B'ᴴ B' = 1 ⊗ Rᴴ R`
      rw [hRt, conjTranspose_idLastOut_mul_self]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Fintype.sum_bool, Knew, Bool.cond_true, Bool.cond_false]
        rw [← hD, add_sub_cancel]
      · simp only [Fin.snoc_castSucc]
        exact hK j
    · rw [seqOutput_succ]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hout, seqStep, Fintype.sum_bool]
      simp only [Knew, Bool.cond_true, Bool.cond_false]
      -- the `D` branch vanishes
      have hDz : D * (E * B * linkOp (fun j => V j.castSucc) * (E * B)ᴴ) * Dᴴ = 0 := by
        have : D * (E * B * linkOp (fun j => V j.castSucc) * (E * B)ᴴ) * Dᴴ =
            D * (E * B) * linkOp (fun j => V j.castSucc) * (D * (E * B))ᴴ := by
          rw [conjTranspose_mul D]
          simp only [Matrix.mul_assoc]
        rw [this, hDEB, Matrix.zero_mul, Matrix.zero_mul]
      have hCb : C * (E * B * linkOp (fun j => V j.castSucc) * (E * B)ᴴ) * Cᴴ =
          Ein * reshapeRight Rt * linkOp (fun j => V j.castSucc) * (Ein * reshapeRight Rt)ᴴ := by
        rw [← hCEB, conjTranspose_mul C]
        simp only [Matrix.mul_assoc]
      rw [hDz, add_zero, hCb]
      -- the query
      have hq : (V (Fin.last s) ⊗ₖ (1 : Matrix (RealMem ι R) (RealMem ι R) ℂ)) * Ein =
          Ein * ((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) :=
        kron_one_mul_embMat (fun z : Wires ι ι s × ι => (⟨⟨s, hs⟩, z⟩ : RealMem ι R)) (V (Fin.last s))
      have hE' : embMat (stageMap hR i₀ (s + 1) hr) = Ein * embMat (lastSplit ι ι s) := by
        rw [hEindef, ← embMat_comp]
        rfl
      have hvec := kron_mul_reshapeRight_mulVec Rt V
      have key : ((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) * reshapeRight Rt *
            linkOp (fun j => V j.castSucc) *
            (((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) * reshapeRight Rt)ᴴ =
          embMat (lastSplit ι ι s) * idLastOut Rt * linkOp V * (embMat (lastSplit ι ι s) * idLastOut Rt)ᴴ := by
        rw [linkOp, linkOp, ← vecMulVec_mulVec_star, ← vecMulVec_mulVec_star, hvec]
      rw [hE']
      calc (V (Fin.last s) ⊗ₖ (1 : Matrix (RealMem ι R) (RealMem ι R) ℂ)) *
            (Ein * reshapeRight Rt * linkOp (fun j => V j.castSucc) * (Ein * reshapeRight Rt)ᴴ) *
            (V (Fin.last s) ⊗ₖ (1 : Matrix (RealMem ι R) (RealMem ι R) ℂ))ᴴ
          = ((V (Fin.last s) ⊗ₖ (1 : Matrix (RealMem ι R) (RealMem ι R) ℂ)) * Ein) * reshapeRight Rt *
              linkOp (fun j => V j.castSucc) *
              (((V (Fin.last s) ⊗ₖ (1 : Matrix (RealMem ι R) (RealMem ι R) ℂ)) * Ein) * reshapeRight Rt)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Ein * (((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) * reshapeRight Rt *
              linkOp (fun j => V j.castSucc) *
              (((1 : Matrix (Wires ι ι s × ι) (Wires ι ι s × ι) ℂ) ⊗ₖ V (Fin.last s)) * reshapeRight Rt)ᴴ) *
              Einᴴ := by
            rw [hq]
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Ein * embMat (lastSplit ι ι s) * idLastOut Rt * linkOp V *
              (Ein * embMat (lastSplit ι ι s) * idLastOut Rt)ᴴ := by
            rw [key]
            simp only [conjTranspose_mul, Matrix.mul_assoc]

end Stage

/-! ## Realization of a tester -/

section Realize

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Every tester is realized by a sequential experiment** (Chiribella–D'Ariano–Perinotti; Eisert notes §3.1,
after (3.4)). For a tester `0 ⪯ T ⪯ N` on `r` rounds with input and output space `ι` there are an input state `ρ`
on system and memory `RealMem ι (r + 1)`, trace-preserving channels `K j` with two Kraus operators before query `j`,
and an effect `0 ⪯ F ⪯ 1` such that for all query matrices `V j`:
`Tr(F · seqOutput ρ K V) = Tr(T · J(V))`, `J(V) = linkOp V`. -/
theorem IsTester.exists_seqRealization {r : ℕ} {T : Matrix (Wires ι ι r) (Wires ι ι r) ℂ} (hT : IsTester r T) :
    ∃ (ρ : Matrix (ι × RealMem ι (r + 1)) (ι × RealMem ι (r + 1)) ℂ)
      (K : Fin r → Bool → Matrix (ι × RealMem ι (r + 1)) (ι × RealMem ι (r + 1)) ℂ)
      (F : Matrix (ι × RealMem ι (r + 1)) (ι × RealMem ι (r + 1)) ℂ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ (∀ j, ∑ b, (K j b)ᴴ * K j b = 1) ∧ F.PosSemidef ∧
        (1 - F).PosSemidef ∧
        ∀ V : Fin r → Matrix ι ι ℂ, (F * seqOutput ρ K V).trace = (T * linkOp V).trace := by
  obtain ⟨N, hN, hT0, hNT⟩ := hT
  have hR : 0 < r + 1 := Nat.succ_pos r
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨B, hB, K, hK, hout⟩ := exists_seqOutput_eq_of_isCoStrategy hR i₀ r (Nat.le_succ r) N hN
  obtain ⟨F₀, hF₀, hF₀1, hBFB⟩ := exists_effect_factor hT0 (hB ▸ hNT)
  have hE : (embMat (stageMap hR i₀ r (Nat.le_succ r)))ᴴ * embMat (stageMap hR i₀ r (Nat.le_succ r)) = 1 :=
    conjTranspose_embMat_mul_self (stageMap_injective hR i₀ r _)
  set E := embMat (stageMap hR i₀ r (Nat.le_succ r)) with hEdef
  refine ⟨initState hR i₀, K, E * F₀ * Eᴴ, posSemidef_initState hR i₀, trace_initState hR i₀, hK,
    hF₀.mul_mul_conjTranspose_same E, posSemidef_one_sub_conj_isometry hE hF₀1, fun V => ?_⟩
  rw [hout]
  calc (E * F₀ * Eᴴ * (E * B * linkOp V * (E * B)ᴴ)).trace
      = (E * (F₀ * B * linkOp V * Bᴴ) * Eᴴ).trace := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
    _ = (F₀ * B * linkOp V * Bᴴ).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul]
    _ = (Bᴴ * F₀ * B * linkOp V).trace := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (T * linkOp V).trace := by rw [hBFB]

end Realize

end Rqc
