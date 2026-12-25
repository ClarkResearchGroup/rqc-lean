import Misc.AdaptiveTests.Link
import Misc.AdaptiveTests.TesterPerturb

/-!
# The positive link map

Core of Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.2 and Lemma 3.4, in canonical wire ordering.

For `X` on `ι × ι` (output first, input second), `Γ_X` is the map with Choi matrix `X`:
`Γ_X(Y)_{b b'} = ∑_{a a'} X_{(b,a),(b',a')} Y_{a a'}`; its trace adjoint `Γ_X†` maps output operators to input
operators. The link `(Γ_X† ⊗ id)(N)` acts on the first factor of `N`:

* `linkMap0 X N` for `N` on `ι × κ`;
* `linkMapL X Ξ` for `Ξ` on `(ι × ι) × σ` (earlier outputs, earlier inputs, last input), the ordering of
  `lastSplit` (`Misc/AdaptiveTests/Strategy.lean`); `Γ_X†` acts on the earlier outputs.

The map is positive, not just Hermiticity preserving: for `X = Mᴴ M` it is the Kraus map with operators
`Kₘ = (a, b) ↦ M_{m,(b,a)}` (`linkMap0_conjTranspose_mul_self`).

## Main results

* `posSemidef_linkMap0`, `posSemidef_linkMapL`: `X, N ⪰ 0 ⟹ (Γ_X† ⊗ id)(N) ⪰ 0`;
* `linkMap0_add`, `linkMap0_sub`, `linkMapL_add`, `linkMapL_sub`: linearity in `X`;
* `trace_linkMap0_mul_vecProj`: `Tr((Γ_X† ⊗ id)(N) |V⟩⟩⟨⟨V|) = Tr(X (1 ⊗ Vᵀ)ᴴ N (1 ⊗ Vᵀ))` (Eisert (3.19));
* `ptraceRight_linkMapL`: the partial trace over the last input commutes with the link;
* `trace_linkMapL_kronecker_mul_lastJoin`: Eisert (3.19) for `(r + 1)` rounds with an isometry `W` in the last
  round: `Tr((L(X) ⊗ 1) (|V⟩⟩⟨⟨V| ⊗ |W⟩⟩⟨⟨W|)) = Tr(X (1 ⊗ Vᵀ)ᴴ (Tr_{a_last} Ξ) (1 ⊗ Vᵀ))`;
* sum-reordering helpers `sum_comm_pairs`, `sum_comm_out`, `sum_comm_perm4`.

The physical form, with the word's wire permutation and the co-strategy property of the normalizer, is
`Misc/Designs/StrongKDesign/Sandwich/PositiveLink.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

theorem sum_comm_pairs {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_comm_out {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem sum_comm_perm4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ b, ∑ d, ∑ a, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ d, ∑ a, f a b c d := Finset.sum_comm

theorem star_ite_one_zero (P : Prop) [Decidable P] : star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

/-! ## The link map `(Γ_X† ⊗ id)` -/

/-- `linkMap0 X N = (Γ_X† ⊗ id_κ)(N)`, where `Γ_X` is the map on `ι`-operators with Choi matrix `X` (output first,
input second: `Γ_X(Y)_{b b'} = ∑_{a a'} X_{(b,a),(b',a')} Y_{a a'}`) and `Γ_X†` its trace adjoint, acting on the
first factor of `N`. Entry: `∑_{b b'} N_{(b',c),(b,c')} X_{(b,a),(b',a')}` at `((a',c),(a,c'))`. -/
def linkMap0 (X : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p p' => ∑ b, ∑ b', N (b', p.2) (b, p'.2) * X (b, p'.1) (b', p.1)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem linkMap0_apply (X : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ) (a' a : ι) (c c' : κ) :
    linkMap0 X N (a', c) (a, c') = ∑ b, ∑ b', N (b', c) (b, c') * X (b, a) (b', a') := rfl

/-- The Kraus operator of `Γ_X†` attached to the row `m` of a factor `X = Mᴴ M`. -/
def krausOf (M : Matrix (ι × ι) (ι × ι) ℂ) (m : ι × ι) : Matrix ι ι ℂ := Matrix.of fun a b => M m (b, a)

omit [DecidableEq ι] in
/-- Kraus form: `(Γ_{Mᴴ M}† ⊗ id)(N) = ∑ₘ (Kₘ ⊗ 1) N (Kₘ ⊗ 1)ᴴ`. -/
theorem linkMap0_conjTranspose_mul_self (M : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ) :
    linkMap0 (Mᴴ * M) N =
      ∑ m, (krausOf M m ⊗ₖ (1 : Matrix κ κ ℂ)) * N * (krausOf M m ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
  ext ⟨a', c⟩ ⟨a, c'⟩
  simp only [Matrix.sum_apply, conjTranspose_kronecker, conjTranspose_one, kronecker_one_mul_mul_apply]
  simp only [linkMap0, of_apply, mul_apply, conjTranspose_apply, krausOf, Finset.mul_sum, Finset.sum_mul]
  refine (sum_comm_out _).trans (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun b' _ => ?_)
  ring

/-- **Positivity of the link.** `X ⪰ 0` and `N ⪰ 0` give `(Γ_X† ⊗ id)(N) ⪰ 0`. -/
theorem posSemidef_linkMap0 {X : Matrix (ι × ι) (ι × ι) ℂ} {N : Matrix (ι × κ) (ι × κ) ℂ} (hX : X.PosSemidef)
    (hN : N.PosSemidef) : (linkMap0 X N).PosSemidef := by
  obtain ⟨M, rfl⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hX
  rw [linkMap0_conjTranspose_mul_self]
  exact posSemidef_sum _ fun m _ => hN.mul_mul_conjTranspose_same _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem linkMap0_add (X X' : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ) :
    linkMap0 (X + X') N = linkMap0 X N + linkMap0 X' N := by
  ext p p'
  simp [linkMap0, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem linkMap0_sub (X X' : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ) :
    linkMap0 (X - X') N = linkMap0 X N - linkMap0 X' N := by
  ext p p'
  simp [linkMap0, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Operators on the reference factor pass through: `(1 ⊗ A) (Γ† ⊗ id)(N) (1 ⊗ B) = (Γ† ⊗ id)((1 ⊗ A) N (1 ⊗ B))`. -/
theorem one_kronecker_mul_linkMap0_mul (X : Matrix (ι × ι) (ι × ι) ℂ) (N : Matrix (ι × κ) (ι × κ) ℂ)
    (A B : Matrix κ κ ℂ) [DecidableEq ι] :
    ((1 : Matrix ι ι ℂ) ⊗ₖ A) * linkMap0 X N * ((1 : Matrix ι ι ℂ) ⊗ₖ B) =
      linkMap0 X (((1 : Matrix ι ι ℂ) ⊗ₖ A) * N * ((1 : Matrix ι ι ℂ) ⊗ₖ B)) := by
  ext ⟨a', c⟩ ⟨a, c'⟩
  simp only [linkMap0, of_apply, mul_one_kronecker_apply, one_kronecker_mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine (sum_comm_pairs _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-- `Tr((Γ_X† ⊗ id)(N) |I⟩⟩⟨⟨I|) = Tr(X N)`. -/
theorem trace_linkMap0_mul_vecProj_one (X N : Matrix (ι × ι) (ι × ι) ℂ) :
    (linkMap0 X N * vecProj (1 : Matrix ι ι ℂ)).trace = (X * N).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, Fintype.sum_prod_type, linkMap0, of_apply, vecProj_apply]
  simp only [one_apply, star_ite_one_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  refine (sum_comm_perm4 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  exact mul_comm _ _


/-- `Tr((Γ_X† ⊗ id)(N) |V⟩⟩⟨⟨V|) = Tr(X (1 ⊗ Vᵀ)ᴴ N (1 ⊗ Vᵀ))`: Eisert (3.19), using `|V⟩⟩ = (1 ⊗ Vᵀ)|I⟩⟩`. -/
theorem trace_linkMap0_mul_vecProj (X N : Matrix (ι × ι) (ι × ι) ℂ) (V : Matrix ι ι ℂ) :
    (linkMap0 X N * vecProj V).trace =
      (X * (((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ * N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ))).trace := by
  have hV : vecProj V = ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ) * vecProj (1 : Matrix ι ι ℂ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ := by
    have := vecProj_mul_mul (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) V
    rwa [Matrix.one_mul, Matrix.one_mul] at this
  have hK : ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ (Vᵀ)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  calc (linkMap0 X N * vecProj V).trace
      = (linkMap0 X N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ) * vecProj (1 : Matrix ι ι ℂ) *
          ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ).trace := by rw [hV]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ *
          (linkMap0 X N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ) * vecProj (1 : Matrix ι ι ℂ))).trace := trace_mul_comm _ _
    _ = (((1 : Matrix ι ι ℂ) ⊗ₖ (Vᵀ)ᴴ) * linkMap0 X N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ) *
          vecProj (1 : Matrix ι ι ℂ)).trace := by rw [hK]; simp only [Matrix.mul_assoc]
    _ = (linkMap0 X (((1 : Matrix ι ι ℂ) ⊗ₖ (Vᵀ)ᴴ) * N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)) *
          vecProj (1 : Matrix ι ι ℂ)).trace := by rw [one_kronecker_mul_linkMap0_mul]
    _ = (X * (((1 : Matrix ι ι ℂ) ⊗ₖ (Vᵀ)ᴴ) * N * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ))).trace :=
        trace_linkMap0_mul_vecProj_one _ _
    _ = _ := by rw [hK]

/-! ## The link map of an `(r + 1)`-round co-strategy, last round forward -/

/-- `L(X) = (Γ_X† ⊗ id)(Ξ)` for `Ξ` on `(b, a) × a_last` (the ordering of `lastSplit`, `Strategy.lean`):
`Γ_X†` acts on the output wires `b`. Entry: `∑_{b b'} Ξ_{((b',c),s),((b,c'),s')} X_{(b,a),(b',a')}`. -/
def linkMapL (X : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ :=
  reindex (Equiv.prodAssoc ι ι σ).symm (Equiv.prodAssoc ι ι σ).symm
    (linkMap0 X (reindex (Equiv.prodAssoc ι ι σ) (Equiv.prodAssoc ι ι σ) Ξ))

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem linkMapL_apply (X : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ)
    (a' a c c' : ι) (s s' : σ) :
    linkMapL X Ξ ((a', c), s) ((a, c'), s') = ∑ b, ∑ b', Ξ ((b', c), s) ((b, c'), s') * X (b, a) (b', a') := rfl

/-- **Positivity of the link** (Eisert §3.2): `X ⪰ 0` and `Ξ ⪰ 0` give `L(X) ⪰ 0`. -/
theorem posSemidef_linkMapL {X : Matrix (ι × ι) (ι × ι) ℂ} {Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ}
    (hX : X.PosSemidef) (hΞ : Ξ.PosSemidef) : (linkMapL X Ξ).PosSemidef := by
  rw [linkMapL, reindex_apply]
  refine (posSemidef_linkMap0 hX ?_).submatrix _
  rw [reindex_apply]
  exact hΞ.submatrix _

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem linkMapL_add (X X' : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    linkMapL (X + X') Ξ = linkMapL X Ξ + linkMapL X' Ξ := by
  ext ⟨⟨a', c⟩, s⟩ ⟨⟨a, c'⟩, s'⟩
  simp only [Matrix.add_apply, linkMapL_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem linkMapL_sub (X X' : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    linkMapL (X - X') Ξ = linkMapL X Ξ - linkMapL X' Ξ := by
  ext ⟨⟨a', c⟩, s⟩ ⟨⟨a, c'⟩, s'⟩
  simp only [Matrix.sub_apply, linkMapL_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq σ] in
/-- Tracing out the last input commutes with the link: `Tr_{a_last} L(X) = (Γ_X† ⊗ id)(Tr_{a_last} Ξ)`. -/
theorem ptraceRight_linkMapL (X : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    ptraceRight (linkMapL X Ξ) = linkMap0 X (ptraceRight Ξ) := by
  ext ⟨a', c⟩ ⟨a, c'⟩
  simp only [ptraceRight_apply, linkMapL_apply, linkMap0_apply, Finset.sum_mul]
  exact (sum_comm_out _).symm

/-- The Choi operator of a query sequence whose last round is the unitary `W`, in the ordering
`((earlier wires, a_last), b_last)` of `lastSplit`: `J ⊗ |W⟩⟩⟨⟨W|`. -/
def lastJoin {ρ : Type*} (J : Matrix ρ ρ ℂ) (W : Matrix σ σ ℂ) : Matrix ((ρ × σ) × σ) ((ρ × σ) × σ) ℂ :=
  Matrix.of fun p p' => J p.1.1 p'.1.1 * (W p.2 p.1.2 * star (W p'.2 p'.1.2))

omit [Fintype σ] [DecidableEq σ] in
theorem lastJoin_apply {ρ : Type*} (J : Matrix ρ ρ ℂ) (W : Matrix σ σ ℂ) (y y' : ρ) (s s' t t' : σ) :
    lastJoin J W ((y, s), t) ((y', s'), t') = J y y' * (W t s * star (W t' s')) := rfl

/-- `Tr_{b_last}(J ⊗ |W⟩⟩⟨⟨W|) = J ⊗ 1` for an isometry `W`. -/
theorem ptraceRight_lastJoin {ρ : Type*} (J : Matrix ρ ρ ℂ) {W : Matrix σ σ ℂ} (hW : Wᴴ * W = 1) :
    ptraceRight (lastJoin J W) = J ⊗ₖ (1 : Matrix σ σ ℂ) := by
  ext ⟨y, s⟩ ⟨y', s'⟩
  simp only [ptraceRight_apply, lastJoin_apply, kroneckerMap_apply]
  rw [← Finset.mul_sum]
  congr 1
  have h := congrFun (congrFun hW s') s
  simp only [mul_apply, conjTranspose_apply] at h
  rw [show (1 : Matrix σ σ ℂ) s s' = (1 : Matrix σ σ ℂ) s' s by
    rw [one_apply, one_apply]; exact if_congr eq_comm rfl rfl, ← h]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `Tr((L ⊗ 1_{b_last}) (J ⊗ |W⟩⟩⟨⟨W|)) = Tr(Tr_{a_last}(L) J)` for an isometry `W`. -/
theorem trace_kronecker_one_mul_lastJoin {ρ : Type*} [Fintype ρ] (L : Matrix (ρ × σ) (ρ × σ) ℂ)
    (J : Matrix ρ ρ ℂ) {W : Matrix σ σ ℂ} (hW : Wᴴ * W = 1) :
    ((L ⊗ₖ (1 : Matrix σ σ ℂ)) * lastJoin J W).trace = (ptraceRight L * J).trace := by
  rw [trace_kronecker_one_mul, ptraceRight_lastJoin J hW, trace_mul_comm, trace_kronecker_one_mul, trace_mul_comm]

/-- **Eisert notes, Lemma 3.4, eq. (3.19)** (canonical ordering). For an isometry `W` on the last round and any `V`
on the earlier rounds, `Tr((L(X) ⊗ 1_{b_last}) (|V⟩⟩⟨⟨V| ⊗ |W⟩⟩⟨⟨W|)) = Tr(X N'_V)` with
`N'_V = (1 ⊗ Vᵀ)ᴴ (Tr_{a_last} Ξ) (1 ⊗ Vᵀ)`, for every `X`. -/
theorem trace_linkMapL_kronecker_mul_lastJoin (X : Matrix (ι × ι) (ι × ι) ℂ)
    (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) (V : Matrix ι ι ℂ) {W : Matrix σ σ ℂ} (hW : Wᴴ * W = 1) :
    ((linkMapL X Ξ ⊗ₖ (1 : Matrix σ σ ℂ)) * lastJoin (vecProj V) W).trace =
      (X * (((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ)ᴴ * ptraceRight Ξ * ((1 : Matrix ι ι ℂ) ⊗ₖ Vᵀ))).trace := by
  rw [trace_kronecker_one_mul_lastJoin _ _ hW, ptraceRight_linkMapL, trace_linkMap0_mul_vecProj]

end Rqc
