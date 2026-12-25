import PathGap.Qubit.PairCounts
import PathGap.Qubit.FourSite.Cut

/-!
# Comparison of Haar and Clifford twirls for two cuts of the chain

Let `S` be a Pauli system on `n` sites, and consider the vectors fixed by the rotations about the labels on the blocks of
a cut at `c₀`, and those for a cut at `c₁`. This file proves a bound on the inner product of two such vectors from the same
bound for the quarter rotations and from the finite data of a `CutData`. It is the argument of
`PathGap/Qubit/PairCompare.lean` (Section 6.5 of Z. Dong and X. Fan, arXiv:2609.40164) with two cuts in place of the two
layers of the brickwork circuit.

## Main results

* `CutCliffordBound S c₀ c₁ c`: the bound `c` for the quarter rotations;
* `CutData`: the functions `z₀`, `z₁` on pairs, their images `x₀`, `x₁` under the quadratic form, and the coefficients of
  a positive form in the 17 relations;
* `form_nonneg`: positivity on the algebra of the relations;
* **`cut_comparison`**: the bound `c` for the rotations, on a subspace on which the pair defect is at least `r`;
* `gramIneq_four`: the three inequalities for the Gram matrix used in the certificate, for four sites.

The table of the 17 relations is taken from a `PairCertificate`, of which only the fields `base`, `rep`, `s` and `p` are
used. Used from `PairCompare.lean`: `PairKernel`, `PairCertificate.sum_sum_kernel`, and the lemmas on `pairT`, `pairGram`
and `pairDefect`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

variable {n : ℕ}

/-! ## Positivity on the algebra of the relations -/

/-- The matrix with the coefficients `b` is nonnegative against every invariant positive semidefinite matrix. -/
theorem form_nonneg (hn : 2 ≤ n) {α β r κ₇ : ℝ} (rt : PairCertificate n α β r κ₇) {b : Fin 17 → ℝ}
    (hb : ∀ ν : Fin 17 → ℝ, 0 ≤ ∑ i, ∑ k, ν i * ν k * (rt.s k * ∑ l, b l * rt.p i k l))
    {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M)
    (hpos : ∀ f : LabelPair n → ℝ, 0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * f η * M ω η) :
    0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, b (rel ω η) * M ω η := by
  obtain ⟨N, hN, hMN⟩ := h.exists_sqrt hn hpos
  set ν : Fin 17 → ℝ := fun i => N rt.base (rt.rep i) with hν
  have hNν : ∀ ω η, IsPair ω → IsPair η → N ω η = ν (rel ω η) := fun ω η hω hη =>
    hN.eq_of_rel hn hω hη rt.base_isPair (rt.rep_isPair _) (rt.rel_rep _).symm
  set k : LabelPair n → LabelPair n → ℝ := fun ζ η => ∑ ω ∈ pairs n, ν (rel ζ ω) * b (rel ω η) with hk
  have e1 : ∑ ω ∈ pairs n, ∑ η ∈ pairs n, b (rel ω η) * M ω η
      = ∑ ζ ∈ pairs n, ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η := by
    have : ∀ ω ∈ pairs n, ∀ η ∈ pairs n, b (rel ω η) * M ω η
        = ∑ ζ ∈ pairs n, ν (rel ζ η) * (ν (rel ζ ω) * b (rel ω η)) := by
      intro ω hω η hη
      rw [hMN ω η (mem_pairs.1 hω) (mem_pairs.1 hη), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ hζ => ?_
      rw [hNν ζ ω (mem_pairs.1 hζ) (mem_pairs.1 hω), hNν ζ η (mem_pairs.1 hζ) (mem_pairs.1 hη)]
      ring
    rw [Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl (this ω hω)]
    simp only [hk, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ζ _ => Finset.sum_comm
  have hkt : ∀ r, ∀ ζ η, k (transPair r ζ) (transPair r η) = k ζ η := by
    intro r ζ η
    simp only [hk]
    rw [← sum_pairs_transPair hn r]
    exact Finset.sum_congr rfl fun ω _ => by rw [rel_transPair, rel_transPair]
  have hkr : ∀ η ∈ pairs n, k rt.base η = k rt.base (rt.rep (rel rt.base η)) := by
    intro η hη
    refine eq_of_rel_eq hn (fun ω η _ _ => ?_) (fun ω η _ _ => ?_) (fun r _ ω η _ _ => hkt r ω η)
      rt.base_isPair (mem_pairs.1 hη) rt.base_isPair (rt.rep_isPair _) (rt.rel_rep _).symm
    · simp only [hk, rel_swap_left]
    · simp only [hk, rel_swap_right]
  have e2 : ∀ ζ ∈ pairs n, ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η
      = ∑ i, ∑ j, ν i * ν j * (rt.s j * ∑ l, b l * rt.p i j l) := by
    intro ζ hζ
    refine (eq_of_invariant hn (f := fun ζ => ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η) (fun r _ ζ _ => ?_)
      (mem_pairs.1 hζ) rt.base_isPair).trans ?_
    · rw [← sum_pairs_transPair hn r]
      exact Finset.sum_congr rfl fun η _ => by rw [rel_transPair, hkt]
    · rw [Finset.sum_congr rfl fun η hη => by rw [hkr η hη],
        rt.sum_rel_base fun j => ν j * k rt.base (rt.rep j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e3 : k rt.base (rt.rep j) = ∑ i, ∑ l, (rt.p i j l : ℝ) * (ν i * b l) := by
        simp only [hk]
        rw [sum_comp_card (pairs n) (fun ω => (rel rt.base ω, rel ω (rt.rep j))) fun x => ν x.1 * b x.2,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Prod.mk.injEq, rt.p_spec]
      rw [e3]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e1, Finset.sum_congr rfl e2]
  exact Finset.sum_nonneg fun _ _ => hb ν

/-! ## The data and the hypotheses -/

/-- The finite data for the comparison for the cuts at `c₀` and `c₁` with the constant `√(α β)`, for a pair defect that is
at least `r`. The functions `z₀`, `x₀` and `z₁`, `x₁` on pairs depend only on the digits of the pair for the two cuts. The
certificate `rt` provides the table of the 17 relations. -/
structure CutData (n c₀ c₁ : ℕ) (α β r : ℝ) {α' β' r' κ' : ℝ} (rt : PairCertificate n α' β' r' κ') where
  z₀ : ℕ → ℝ
  x₀ : ℕ → ℝ
  z₁ : ℕ → ℝ
  x₁ : ℕ → ℝ
  /-- `x₀` lives on the pairs in which one label is supported on one block. -/
  forb₀ : ∀ ω : LabelPair n, IsPair ω → x₀ (word c₀ ω) ≠ 0 → dig c₀ true ω ≤ 2 ∨ dig c₀ false ω ≤ 2
  forb₁ : ∀ ω : LabelPair n, IsPair ω → x₁ (word c₁ ω) ≠ 0 → dig c₁ true ω ≤ 2 ∨ dig c₁ false ω ≤ 2
  /-- `α z₀ - x₀` is the average of `z₁` over the transvections of the cut at `c₀`. -/
  avg₀ : ∀ ψ : LabelPair n → ℝ, CutInvariant c₀ ψ →
    ∑ ω ∈ pairs n, z₁ (word c₁ ω) * ψ ω = ∑ ω ∈ pairs n, (α * z₀ (word c₀ ω) - x₀ (word c₀ ω)) * ψ ω
  avg₁ : ∀ ψ : LabelPair n → ℝ, CutInvariant c₁ ψ →
    ∑ ω ∈ pairs n, z₀ (word c₀ ω) * ψ ω = ∑ ω ∈ pairs n, (β * z₁ (word c₁ ω) - x₁ (word c₁ ω)) * ψ ω
  sum_z : ∑ ω ∈ pairs n, z₀ (word c₀ ω) + ∑ ω ∈ pairs n, z₁ (word c₁ ω) ≠ 0
  /-- the coefficients of the quadratic form in the relations -/
  y : Fin 17 → ℝ
  value : ∀ μ : Fin 17 → ℝ,
    ∑ ω ∈ pairs n, ∑ η ∈ pairs n, x₀ (word c₀ ω) * z₀ (word c₀ η) * μ (rel ω η)
      + ∑ ω ∈ pairs n, ∑ η ∈ pairs n, x₁ (word c₁ ω) * z₁ (word c₁ η) * μ (rel ω η) = ∑ i, y i * μ i
  /-- the weights of the bound on the pair defect and of the inequalities for the relations 8, 9, 11 -/
  κ : ℝ
  c₈ : ℝ
  c₉ : ℝ
  c₁₁ : ℝ
  κ_nonneg : 0 ≤ κ
  c₈_nonneg : 0 ≤ c₈
  c₉_nonneg : 0 ≤ c₉
  c₁₁_nonneg : 0 ≤ c₁₁
  r_pos : 0 < r
  /-- the coefficients of the matrix whose positivity is needed, up to a positive factor `τ` -/
  b : Fin 17 → ℝ
  τ : ℝ
  τ_pos : 0 < τ
  b_eq : ∀ i, rt.s i * b i = τ * ((if i = 16 then κ * (pairs n).card + c₈ / 8 else 0)
    - κ * (pairs n).card / r * rt.s i - y i - (if i = 8 then c₈ else 0) - (if i = 9 then c₉ else 0)
    - (if i = 11 then c₁₁ else 0))
  pos : ∀ ν : Fin 17 → ℝ, 0 ≤ ∑ i, ∑ k, ν i * ν k * (rt.s k * ∑ l, b l * rt.p i k l)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : PauliSystem n V)

/-- The three inequalities for the Gram matrix of the vectors `F P (F Q u)`, in the relations 8, 9 and 11. -/
def GramIneq {α β r κ₇ : ℝ} (rt : PairCertificate n α β r κ₇) (u : V) : Prop :=
  S.pairGram u rt.base (rt.rep 16) / 8 ≤ S.pairGram u rt.base (rt.rep 8) ∧
    0 ≤ S.pairGram u rt.base (rt.rep 9) ∧ 0 ≤ S.pairGram u rt.base (rt.rep 11)

variable [FiniteDimensional ℂ V]

/-- The bound `c` on the inner product of vectors fixed by the quarter rotations about the labels on the blocks of the two
cuts, if the first one is orthogonal to `cliffAll`. -/
def CutCliffordBound (c₀ c₁ : ℕ) (c : ℝ) : Prop :=
  ∀ w₀ ∈ S.cliffFixOn (onCut n c₀), ∀ w₁ ∈ S.cliffFixOn (onCut n c₁), fixProj S.cliffAll w₀ = 0 →
    ‖inner ℂ w₀ w₁‖ ≤ c * ‖w₀‖ * ‖w₁‖

variable {S}

/-- A form of the Clifford bound for two vectors whose sum is orthogonal to `cliffAll`. -/
lemma CutCliffordBound.form_le {c₀ c₁ : ℕ} {c α β : ℝ} (hC : CutCliffordBound S c₀ c₁ c)
    (hall : ∀ x ∈ S.cliffAll, ∀ r, S.C r x = x) (hc : 0 ≤ c) (hα : 0 < α) (hαβ : α * β = c ^ 2) {w₀ w₁ : V}
    (h0 : w₀ ∈ S.cliffFixOn (onCut n c₀)) (h1 : w₁ ∈ S.cliffFixOn (onCut n c₁))
    (h : fixProj S.cliffAll (w₀ + w₁) = 0) : 2 * (inner ℂ w₀ w₁).re ≤ α * ‖w₀‖ ^ 2 + β * ‖w₁‖ ^ 2 := by
  set p := fixProj S.cliffAll w₀ with hp
  have hpm : p ∈ S.cliffAll := fixProj_mem _ _
  have hp1 : fixProj S.cliffAll w₁ = -p := by
    rw [map_add] at h; exact (neg_eq_of_add_eq_zero_right h).symm
  have e1 : (inner ℂ p w₁).re = -‖p‖ ^ 2 := by
    rw [← inner_fixProj_right hpm, hp1, inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) p)
  have e2 := hC (w₀ - p) (Submodule.sub_mem _ h0 fun r _ => hall p hpm r) w₁ h1
    (by rw [map_sub, ← hp, fixProj_eq_self_iff.2 hpm, sub_self])
  have e3 : ‖w₀ - p‖ ≤ ‖w₀‖ := symProj_norm_sub_le (fixProj_isSymmetricProjection _) w₀
  have e4 : (inner ℂ w₀ w₁).re ≤ c * ‖w₀‖ * ‖w₁‖ := by
    have : inner ℂ w₀ w₁ = inner ℂ (w₀ - p) w₁ + inner ℂ p w₁ := by rw [← inner_add_left, sub_add_cancel]
    rw [this, Complex.add_re, e1]
    have h5 := (Complex.re_le_norm _).trans e2
    have h6 : c * ‖w₀ - p‖ * ‖w₁‖ ≤ c * ‖w₀‖ * ‖w₁‖ := by gcongr
    nlinarith only [h5, h6, sq_nonneg ‖p‖]
  refine (mul_le_mul_of_nonneg_left e4 (by norm_num)).trans ?_
  refine le_of_mul_le_mul_left ?_ hα
  have : α * (α * ‖w₀‖ ^ 2 + β * ‖w₁‖ ^ 2) - α * (2 * (c * ‖w₀‖ * ‖w₁‖)) = (α * ‖w₀‖ - c * ‖w₁‖) ^ 2 := by
    linear_combination ‖w₁‖ ^ 2 * hαβ
  nlinarith only [this, sq_nonneg (α * ‖w₀‖ - c * ‖w₁‖)]

variable (S)

/-! ## The comparison -/

variable {c₀ c₁ : ℕ} {α β r c α' β' r' κ' : ℝ} {rt : PairCertificate n α' β' r' κ'}

omit [FiniteDimensional ℂ V] in
/-- The sign condition: the form is at most `0` at `(T z₀, T z₁)`, where `R u` is a unit vector. -/
lemma cut_value_nonpos (hn : 2 ≤ n) (D : CutData n c₀ c₁ α β r rt) {u : V} (hu : u ∈ S.cliffAll)
    (hv : ‖S.pairDefect u‖ = 1) (hR : r * ‖u‖ ^ 2 ≤ (inner ℂ u (S.pairDefect u)).re) (hG : GramIneq S rt u) :
    (inner ℂ (S.pairT u fun ω => D.x₀ (word c₀ ω)) (S.pairT u fun ω => D.z₀ (word c₀ ω))).re
      + (inner ℂ (S.pairT u fun ω => D.x₁ (word c₁ ω)) (S.pairT u fun ω => D.z₁ (word c₁ ω))).re ≤ 0 := by
  have hK := S.pairGram_kernel hn hu
  have hrel : ∀ f g : LabelPair n → ℝ, (inner ℂ (S.pairT u f) (S.pairT u g)).re
      = ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * g η * S.pairGram u rt.base (rt.rep (rel ω η)) := by
    intro f g
    rw [S.re_inner_pairT]
    refine Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl fun η hη => ?_
    rw [hK.eq_of_rel hn (mem_pairs.1 hω) (mem_pairs.1 hη) rt.base_isPair (rt.rep_isPair _) (rt.rel_rep _).symm]
  obtain ⟨g8, g9, g11⟩ := hG
  rw [hrel, hrel, D.value fun i => S.pairGram u rt.base (rt.rep i)]
  set G : Fin 17 → ℝ := fun i => S.pairGram u rt.base (rt.rep i) with hGdef
  change G 16 / 8 ≤ G 8 at g8
  change 0 ≤ G 9 at g9
  change 0 ≤ G 11 at g11
  change ∑ i, D.y i * G i ≤ 0
  have hsq : ∀ x : V, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hm : (0 : ℝ) < (pairs n).card := by
    exact_mod_cast Finset.card_pos.2 ⟨rt.base, mem_pairs.2 rt.base_isPair⟩
  -- the positive form
  have h0 := form_nonneg hn rt D.pos hK fun f => by
    have h := S.re_inner_pairT u f f
    rw [← h, hsq]
    exact sq_nonneg _
  rw [rt.sum_sum_kernel hn hK, rt.sum_s] at h0
  have h1 := nonneg_of_mul_nonneg_right h0 hm
  change 0 ≤ ∑ i, (rt.s i : ℝ) * (D.b i * G i) at h1
  -- the sum of all entries
  have h2 : (pairs n).card * ∑ i, (rt.s i : ℝ) * G i = 1 := by
    have e := rt.sum_sum_kernel hn hK fun _ => 1
    have e' := S.re_inner_pairT u (fun _ => 1) (fun _ => 1)
    simp only [one_mul] at e e'
    rw [S.pairT_one, hsq, hv, e, rt.sum_s] at e'
    rw [← e']
    norm_num
  -- the trace
  have h3 : (pairs n).card * G 16 ≤ r⁻¹ := by
    have e1 : (pairs n).card * G 16 = (inner ℂ u (S.pairDefect u)).re := by
      rw [S.re_inner_pairDefect, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have h := mem_pairs.1 hω
      change S.pairGram u rt.base (rt.rep 16) = _
      rw [← hK.eq_of_rel hn h h rt.base_isPair (rt.rep_isPair 16) (by rw [rel_self h, rt.rel_rep]),
        PauliSystem.pairGram]
      exact hsq _
    rw [e1]
    have e2 : (inner ℂ u (S.pairDefect u)).re ≤ ‖u‖ := by
      have := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (S.pairDefect u))
      rwa [hv, mul_one] at this
    have e3 := D.r_pos
    have e4 : r * ‖u‖ * ‖u‖ ≤ 1 * ‖u‖ := by nlinarith only [hR, e2]
    refine e2.trans ?_
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [← one_div, le_div_iff₀ e3, mul_comm]
      exact le_of_mul_le_mul_right e4 h
  -- the coefficients
  set m : ℝ := ((pairs n).card : ℝ) with hmdef
  have e : ∑ i, (rt.s i : ℝ) * (D.b i * G i) = D.τ * ((D.κ * m + D.c₈ / 8) * G 16
      - D.κ * m / r * ∑ i, (rt.s i : ℝ) * G i - ∑ i, D.y i * G i - D.c₈ * G 8 - D.c₉ * G 9 - D.c₁₁ * G 11) := by
    have e1 : ∀ i, (rt.s i : ℝ) * (D.b i * G i) = D.τ * ((if i = 16 then (D.κ * m + D.c₈ / 8) * G i else 0)
        - D.κ * m / r * ((rt.s i : ℝ) * G i) - D.y i * G i - (if i = 8 then D.c₈ * G i else 0)
        - (if i = 9 then D.c₉ * G i else 0) - (if i = 11 then D.c₁₁ * G i else 0)) := fun i => by
      rw [← mul_assoc, D.b_eq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e] at h1
  have h4 := (mul_nonneg_iff_of_pos_left D.τ_pos).1 h1
  have h5 : D.κ * m / r * ∑ i, (rt.s i : ℝ) * G i = D.κ * r⁻¹ := by
    rw [← mul_one (D.κ * r⁻¹), ← h2]
    ring
  have h6 := mul_le_mul_of_nonneg_left h3 D.κ_nonneg
  have h7 := mul_le_mul_of_nonneg_left g8 D.c₈_nonneg
  have h8 := mul_nonneg D.c₉_nonneg g9
  have h9 := mul_nonneg D.c₁₁_nonneg g11
  rw [h5] at h4
  linarith only [h4, h6, h7, h8, h9]

/-- **The comparison in the form without square roots**: `2 Re ⟨y₀, y₁⟩ ≤ α ‖y₀‖² + β ‖y₁‖²` for vectors fixed by all
rotations about the labels on the blocks of the two cuts. -/
theorem cut_form (hn : 2 ≤ n) (D : CutData n c₀ c₁ α β r rt) (hα : 0 < α) (hc : 0 ≤ c) (hαβ : α * β = c ^ 2)
    {W : Submodule ℂ V} (hWC : ∀ r, ∀ x ∈ W, S.C r x ∈ W) (hWF : ∀ p, ∀ x ∈ W, S.F p x ∈ W)
    (hall : ∀ x ∈ S.cliffAll, ∀ r, S.C r x = x) (hC : CutCliffordBound S c₀ c₁ c)
    (hR : ∀ v ∈ W ⊓ S.cliffAll, r * ‖v‖ ^ 2 ≤ (inner ℂ v (S.pairDefect v)).re)
    (hG : ∀ v ∈ S.cliffAll, GramIneq S rt v) {y₀ y₁ : V} (h0 : y₀ ∈ W) (h1 : y₁ ∈ W)
    (hy0 : y₀ ∈ S.haarFixOn (onCut n c₀)) (hy1 : y₁ ∈ S.haarFixOn (onCut n c₁)) :
    2 * (inner ℂ y₀ y₁).re ≤ α * ‖y₀‖ ^ 2 + β * ‖y₁‖ ^ 2 := by
  have k0 := S.haarFixOn_le_cliffFixOn _ hy0
  have k1 := S.haarFixOn_le_cliffFixOn _ hy1
  rcases eq_or_ne (fixProj S.cliffAll (y₀ + y₁)) 0 with hs | hs
  · exact hC.form_le hall hc hα hαβ k0 k1 hs
  set s := fixProj S.cliffAll (y₀ + y₁) with hs'
  have hsW : s ∈ W ⊓ S.cliffAll := ⟨S.fixProj_cliffAll_mem hWC (W.add_mem h0 h1), fixProj_mem _ _⟩
  have hns : 0 < ‖s‖ := norm_pos_iff.2 hs
  obtain ⟨u, huW, huv⟩ := exists_mem_map_eq S.pairDefect_symm (K := W ⊓ S.cliffAll)
    (fun x hx => ⟨S.pairDefect_mem hWF hx.1, S.pairDefect_mem_cliffAll hn hx.2⟩)
    ((W ⊓ S.cliffAll).smul_mem ((‖s‖⁻¹ : ℝ) : ℂ) hsW) fun w hw hRw => by
      have h := hR w hw
      rw [hRw, inner_zero_right, Complex.zero_re] at h
      have h2 : ‖w‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h D.r_pos) (sq_nonneg _)
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), inner_zero_left]
  have hv1 : ‖S.pairDefect u‖ = 1 := by
    rw [huv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hns).le, inv_mul_cancel₀ hns.ne']
  have hform := cut_value_nonpos S hn D huW.2 hv1 (hR u huW) (hG u huW.2)
  have hu : ∀ c, u ∈ S.cliffFixOn (onCut n c) := fun c r _ => hall u huW.2 r
  set t₀ := S.pairT u fun ω => D.z₀ (word c₀ ω) with ht₀
  set t₁ := S.pairT u fun ω => D.z₁ (word c₁ ω) with ht₁
  set x₀ := S.pairT u fun ω => D.x₀ (word c₀ ω) with hx₀
  set x₁ := S.pairT u fun ω => D.x₁ (word c₁ ω) with hx₁
  have hP0 : fixProj (S.cliffFixOn (onCut n c₀)) t₁ = (α : ℂ) • t₀ - x₀ :=
    (S.fixProj_pairT hn _ (hu c₀) (g := fun ω => α * D.z₀ (word c₀ ω) - D.x₀ (word c₀ ω))
      (fun r hr ω _ => by simp only [word_transPair hr]) fun ψ hψ => D.avg₀ ψ hψ).trans
      (S.pairT_smul_sub u α (fun ω => D.z₀ (word c₀ ω)) fun ω => D.x₀ (word c₀ ω))
  have hP1 : fixProj (S.cliffFixOn (onCut n c₁)) t₀ = (β : ℂ) • t₁ - x₁ :=
    (S.fixProj_pairT hn _ (hu c₁) (g := fun ω => β * D.z₁ (word c₁ ω) - D.x₁ (word c₁ ω))
      (fun r hr ω _ => by simp only [word_transPair hr]) fun ψ hψ => D.avg₁ ψ hψ).trans
      (S.pairT_smul_sub u β (fun ω => D.z₁ (word c₁ ω)) fun ω => D.x₁ (word c₁ ω))
  have hPt : ∀ (c : ℕ) (z : ℕ → ℝ), S.pairT u (fun ω => z (word c ω)) ∈ S.cliffFixOn (onCut n c) := by
    intro c z
    rw [← fixProj_eq_self_iff]
    exact S.fixProj_pairT hn _ (hu c) (fun r hr ω _ => by simp only [word_transPair hr]) fun _ _ => rfl
  have ht0 : t₀ ∈ S.cliffFixOn (onCut n c₀) := hPt c₀ D.z₀
  have ht1 : t₁ ∈ S.cliffFixOn (onCut n c₁) := hPt c₁ D.z₁
  have hyx0 : inner ℂ y₀ x₀ = 0 := S.inner_pairT_eq_zero hy0 u fun ω h h' => onCut_of_dig (D.forb₀ ω h h')
  have hyx1 : inner ℂ y₁ x₁ = 0 := S.inner_pairT_eq_zero hy1 u fun ω h h' => onCut_of_dig (D.forb₁ ω h h')
  have hsq : ∀ x : V, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  -- the products of the vectors
  have a1 : (inner ℂ y₀ t₁).re = α * (inner ℂ y₀ t₀).re := by
    rw [← inner_fixProj_right k0, hP0, inner_sub_right, hyx0, sub_zero, inner_smul_right, Complex.re_ofReal_mul]
  have a2 : (inner ℂ t₀ y₁).re = β * (inner ℂ y₁ t₁).re := by
    rw [re_inner_comm, ← inner_fixProj_right k1, hP1, inner_sub_right, hyx1, sub_zero, inner_smul_right,
      Complex.re_ofReal_mul]
  have a3 : (inner ℂ t₀ t₁).re = α * ‖t₀‖ ^ 2 - (inner ℂ x₀ t₀).re := by
    rw [← inner_fixProj_right ht0, hP0, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hsq,
      re_inner_comm t₀ x₀]
  have a4 : (inner ℂ t₀ t₁).re = β * ‖t₁‖ ^ 2 - (inner ℂ x₁ t₁).re := by
    rw [re_inner_comm, ← inner_fixProj_right ht1, hP1, inner_sub_right, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul, hsq, re_inner_comm t₁ x₁]
  -- the multiple of `(t₀, t₁)` that cancels the projection
  have hm : (0 : ℝ) < (pairs n).card := by
    exact_mod_cast Finset.card_pos.2 ⟨rt.base, mem_pairs.2 rt.base_isPair⟩
  set σ : ℝ := ∑ ω ∈ pairs n, D.z₀ (word c₀ ω) + ∑ ω ∈ pairs n, D.z₁ (word c₁ ω) with hσ
  have hσ0 : σ ≠ 0 := D.sum_z
  set k : ℝ := ‖s‖ * (pairs n).card / σ with hk
  have hz : fixProj S.cliffAll ((y₀ - (k : ℂ) • t₀) + (y₁ - (k : ℂ) • t₁)) = 0 := by
    have e1 : (y₀ - (k : ℂ) • t₀) + (y₁ - (k : ℂ) • t₁) = (y₀ + y₁) - (k : ℂ) • (t₀ + t₁) := by
      rw [smul_add]; abel
    rw [e1, map_sub, map_smul, ← hs', map_add, ht₀, ht₁, S.fixProj_cliffAll_pairT hn huW.2,
      S.fixProj_cliffAll_pairT hn huW.2, ← add_smul, ← Complex.ofReal_add, ← add_div, ← hσ, huv, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e2 : k * (σ / (pairs n).card) * ‖s‖⁻¹ = 1 := by
      rw [hk]; field_simp
    rw [e2, Complex.ofReal_one, one_smul, sub_self]
  have hw := hC.form_le hall hc hα hαβ (Submodule.sub_mem _ k0 (Submodule.smul_mem _ (k : ℂ) ht0))
    (Submodule.sub_mem _ k1 (Submodule.smul_mem _ (k : ℂ) ht1)) hz
  rw [norm_sub_real_smul_sq, norm_sub_real_smul_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, a1, a2,
    re_inner_comm t₀ y₀, re_inner_comm t₁ y₁] at hw
  have hq : α * ‖t₀‖ ^ 2 + β * ‖t₁‖ ^ 2 - 2 * (inner ℂ t₀ t₁).re ≤ 0 := by linarith only [a3, a4, hform]
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hq
  linarith only [hw, this]

/-- **Comparison of Haar and Clifford twirls for two cuts.** Let `W` be a subspace that is invariant under the operators
`C r` and `F p`, and suppose that the pair defect is at least `r` on `W ⊓ cliffAll`. Then the bound `c = √(α β)` for the
quarter rotations holds for the vectors of `W` that are fixed by all rotations about the labels on the blocks. -/
theorem cut_comparison (hn : 2 ≤ n) (D : CutData n c₀ c₁ α β r rt) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hαβ : α * β = c ^ 2) {W : Submodule ℂ V} (hWC : ∀ r, ∀ x ∈ W, S.C r x ∈ W) (hWF : ∀ p, ∀ x ∈ W, S.F p x ∈ W)
    (hall : ∀ x ∈ S.cliffAll, ∀ r, S.C r x = x) (hC : CutCliffordBound S c₀ c₁ c)
    (hR : ∀ v ∈ W ⊓ S.cliffAll, r * ‖v‖ ^ 2 ≤ (inner ℂ v (S.pairDefect v)).re)
    (hG : ∀ v ∈ S.cliffAll, GramIneq S rt v) {y₀ y₁ : V} (h0 : y₀ ∈ W) (h1 : y₁ ∈ W)
    (hy0 : y₀ ∈ S.haarFixOn (onCut n c₀)) (hy1 : y₁ ∈ S.haarFixOn (onCut n c₁)) :
    ‖inner ℂ y₀ y₁‖ ≤ c * ‖y₀‖ * ‖y₁‖ :=
  norm_inner_le_of_form hc hβ hαβ fun a =>
    cut_form S hn D hα hc hαβ hWC hWF hall hC hR hG h0 (W.smul_mem a h1) hy0 (Submodule.smul_mem _ a hy1)

/-! ## The inequalities for the Gram matrix on four sites -/

omit [FiniteDimensional ℂ V]

open PairCount (lab) in
/-- The three inequalities for the Gram matrix hold on `cliffAll`. The entries for the relations 9 and 11 are expectation
values of products of commuting projections, and the entry for the relation 8 is bounded by the triangle inequality. -/
theorem gramIneq_four (S : PauliSystem 4 V) (rt : PairCertificate 4 α' β' r' κ') {u : V} (hu : u ∈ S.cliffAll) :
    GramIneq S rt u := by
  have hn : 2 ≤ 4 := by norm_num
  have hK := S.pairGram_kernel hn hu
  have hcomm : ∀ (i : Fin 17) (ω η : LabelPair 4), IsPair ω ∧ IsPair η ∧ rel ω η = i ∧ (sympl ω.1 η.1 = 0 ∧
      sympl ω.1 η.2 = 0 ∧ sympl ω.2 η.1 = 0 ∧ sympl ω.2 η.2 = 0) → 0 ≤ S.pairGram u rt.base (rt.rep i) := by
    rintro i ω η ⟨h1, h2, h3, h4⟩
    rw [← hK.eq_of_rel hn h1 h2 rt.base_isPair (rt.rep_isPair i) (h3.trans (rt.rel_rep i).symm)]
    exact S.pairGram_nonneg_of_comm u h1 h2 h4
  refine ⟨?_, hcomm 9 (lab (1, 4)) (lab (16, 17)) (by decide +kernel),
    hcomm 11 (lab (1, 4)) (lab (5, 16)) (by decide +kernel)⟩
  obtain ⟨P, Q, T, h1, h2, h7, h6, r12, r17, r27⟩ : ∃ P Q T : PauliLabel 4, IsPair (P, Q) ∧ IsPair (P, T) ∧
      IsPair (P, Q + T) ∧ sympl Q T = 1 ∧ rel (P, Q) (P, T) = 8 ∧ rel (P, Q) (P, Q + T) = 8 ∧
        rel (P, T) (P, Q + T) = 8 :=
    ⟨(lab (1, 4)).1, (lab (1, 4)).2, (lab (1, 8)).2, by decide +kernel⟩
  have hself : ∀ {Q'}, IsPair (P, Q') → ‖S.F Q' (S.F P u)‖ ^ 2 = S.pairGram u rt.base (rt.rep 16) := by
    intro Q' g1
    rw [← hK.eq_of_rel hn g1 g1 rt.base_isPair (rt.rep_isPair 16) (by rw [rel_self g1, rt.rel_rep]),
      PauliSystem.pairGram, S.pairVec_of_isPair u g1, S.comm _ _ g1.2.2.2]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hcross : ∀ {Q' T'}, IsPair (P, Q') → IsPair (P, T') → rel (P, Q') (P, T') = 8 →
      (inner ℂ (S.F Q' (S.F P u)) (S.F T' (S.F P u))).re = S.pairGram u rt.base (rt.rep 8) := by
    intro Q' T' g1 g2 g3
    rw [← hK.eq_of_rel hn g1 g2 rt.base_isPair (rt.rep_isPair 8) (by rw [g3, rt.rel_rep]), PauliSystem.pairGram,
      S.pairVec_of_isPair u g1, S.pairVec_of_isPair u g2, S.comm _ _ g1.2.2.2, S.comm _ _ g2.2.2.2]
  have hcross' : ∀ {Q' T'}, IsPair (P, Q') → IsPair (P, T') → rel (P, Q') (P, T') = 8 →
      (inner ℂ (S.F T' (S.F P u)) (S.F Q' (S.F P u))).re = S.pairGram u rt.base (rt.rep 8) := fun g1 g2 g3 => by
    rw [re_inner_comm, hcross g1 g2 g3]
  have h10 := S.triangle Q T h6 (S.F P u)
  have h11 : ∀ x : V, ‖x‖ ^ 2 = (inner ℂ x x).re := fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  rw [h11] at h10
  simp only [inner_add_left, inner_add_right, Complex.add_re, symProj_re_inner (S.F_proj _), ← h11, hself h1,
    hself h2, hself h7, hcross h1 h2 r12, hcross h1 h7 r17, hcross h2 h7 r27, hcross' h1 h2 r12, hcross' h1 h7 r17,
    hcross' h2 h7 r27] at h10
  linarith only [h10]

end PathGap.Qubit.FourSite

end
