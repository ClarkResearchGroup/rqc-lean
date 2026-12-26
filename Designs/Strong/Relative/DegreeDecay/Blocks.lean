import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Relative.DegreeDecay.Statement
import RqcLean.Entropy.Factorization.GapFactor
import RqcLean.Haar.DegreeFiltration
import RqcLean.Haar.Weingarten.TracelessTwirl
import RqcLean.Matrix.Projections.DeleteGates

/-!
# From blocks of sites to two brickwork layers on the whole chain

Operators on `t` copies of an open chain of `n` sites of dimension `q`. Let `L₀` and `L₁` be the averages over the two
brickwork layers, the edges `(i, i + 1)` with even and with odd `i`. For an interval `[a, b)` of sites let `L₀'` and
`L₁'` be the averages over those gates of the two layers that lie inside the interval, and `T = L₀' L₁' L₀'`
(`intervalSandwich`). This file has two results.

**Transfer to an interval.** Let `a` be even. The slices of an operator along the interval, for fixed values of all
copies on the other sites, turn `L₀'` and `L₁'` into the two layers of a chain of `b - a` sites. So a bound on the
quadratic form of the two layers of the short chain also holds for `T`, with the other sites as spectators.

**Blocks.** Let the chain be cut into `m` consecutive blocks that start at even sites. Let `I_i` be the union of the
blocks `i` and `i + 1`, `T_i` the operator `T` of `I_i`, and `F_i` the Haar average over the unitary group of `I_i`.
Let `D_i` be symmetric nonnegative maps, commuting with the average over every edge that lies inside `I_i` or is
disjoint from it, such that `⟨X, D_i T_i X⟩ ≤ a ⟨X, X - F_i X⟩` for all `X` and `(j / 2) ⟨X, X⟩ ≤ ∑_i ⟨X, D_i X⟩` for
traceless `X` on `j` copies. Then two brickwork layers multiply the squared norm of a traceless operator by at most
`4 a / (j (1 - g))`, with `g = (2 q / (q² + 1))²`.

## Proof of the second result

`L₀ L₁ L₀` is symmetric and preserves traceless operators, so it is enough to bound the eigenvalues `λ` of its
traceless eigenvectors `X`. The intervals `I_i` with even `i` are disjoint, and so are those with odd `i`. For each of
the two families `hs_eigenvector_sum_blocks_le` gives `λ ∑_i ⟨X, D_i X⟩ ≤ a / (1 - g) ⟨X, X⟩`. It uses
`⟨X, T_i X⟩ ≤ g ⟨X, X⟩ + (1 - g) ⟨X, F_i X⟩`, which is the spectral gap of brickwork on a chain, transferred to `I_i`.
The sum of the two bounds is `λ j / 2 ≤ 2 a / (1 - g)`.

## Main definitions

* `chainInterval n a b`: the set of sites `k` with `a ≤ k < b`; `intervalEmb a m h`: the sites `a, …, a + m - 1`;
* `intervalGates n a b r`, `intervalLayer q t n a b r`: the edges `(i, i + 1)` with `i % 2 = r` inside `[a, b)`, and the
  composition of their averages; `intervalSandwich q t n a b`: the operator `T`.

## Main results

* `slice_intervalLayer`, `slice_intervalSandwich`: the slices turn the layers of the interval into those of the short
  chain;
* **`hsRe_intervalSandwich_le_of_slices`**: transfer of a bound on a quadratic form;
  **`hsRe_intervalSandwich_le_of_eigenvector`**: the case of eigenvectors of an operator of the interval;
  **`hsRe_intervalSandwich_le_uniform`**: the bound with `g` and the Haar average over the interval;
* `edgeTwirlL_regionTwirl_comm`: the average over an interval commutes with the averages over the edges inside it and
  over the edges disjoint from it;
* `hsRe_le_of_eigenvalue_le_on`: a symmetric map on an invariant subspace is bounded by its eigenvalues there;
* **`hsRe_two_layers_le_of_blocks`**: the result on blocks for any subspace that is invariant under the edge averages;
* **`hsRe_chainLayerTwirl_le_of_blocks`**: the result for traceless operators, in the notation of
  `BrickworkDegreeDecay`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc
open PathGap (Op siteL siteR edgeTwirlL globalTwirlL layerTwirlL)

/-! ## Quadratic forms of two projections -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- A Hilbert–Schmidt projection is symmetric for the real pairing. -/
theorem hsRe_hsProjection_symm {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X Y : Matrix ι ι ℂ) :
    hsRe (E X) Y = hsRe X (E Y) := congrArg Complex.re (hE.trace_symm X Y)

/-- `⟨X, A B A X⟩ = ‖B A X‖²` for projections `A` and `B`. -/
theorem hsRe_sandwich_eq {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A) (hB : IsHSProjection B)
    (X : Matrix ι ι ℂ) : hsRe X (A (B (A X))) = hsRe (B (A X)) (B (A X)) := by
  rw [hsRe_hsProjection_symm hB (A X), hB.idem, hsRe_hsProjection_symm hA X]

/-- The Cauchy–Schwarz inequality for the real pairing. -/
theorem sq_hsRe_le_mul (X Y : Matrix ι ι ℂ) : hsRe X Y ^ 2 ≤ hsRe X X * hsRe Y Y :=
  sq_hsRe_le (A := LinearMap.id) (fun _ _ => rfl) hsRe_self_nonneg X Y

/-- **Exchange of two projections.** Let the projections `A` and `B` preserve the subspace `S`. If
`‖A B Y‖² ≤ C ‖Y‖²` for all `Y ∈ S`, then `‖B A Y‖² ≤ C ‖Y‖²` for all `Y ∈ S`. -/
theorem hsRe_comp_swap_le {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A) (hB : IsHSProjection B)
    {S : Submodule ℂ (Matrix ι ι ℂ)} (hSA : ∀ Y ∈ S, A Y ∈ S) (hSB : ∀ Y ∈ S, B Y ∈ S) {C : ℝ}
    (h : ∀ Y ∈ S, hsRe (A (B Y)) (A (B Y)) ≤ C * hsRe Y Y) {Y : Matrix ι ι ℂ} (hY : Y ∈ S) :
    hsRe (B (A Y)) (B (A Y)) ≤ C * hsRe Y Y := by
  have hW := h _ (hSB _ (hSA _ hY))
  rw [hB.idem] at hW
  have h2 := sq_hsRe_le_mul Y (A (B (A Y)))
  rw [hsRe_sandwich_eq hA hB] at h2
  have h0 : 0 ≤ C * hsRe Y Y := (hsRe_self_nonneg _).trans (h Y hY)
  have h4 := hsRe_self_nonneg Y
  rcases (hsRe_self_nonneg (B (A Y))).eq_or_lt with h3 | h3
  · rwa [← h3]
  · refine le_of_mul_le_mul_right ?_ h3
    have h5 := mul_le_mul_of_nonneg_left hW h4
    linarith only [h2, h5]

/-- Let `A`, `B`, `G` be projections such that `A` and `B` fix the range of `G`. If `‖(A B - G) X‖² ≤ C ‖X‖²` for all
`X`, then `⟨X, A B A X⟩ ≤ C ⟨X, X⟩ + (1 - C) ⟨X, G X⟩` for all `X`. -/
theorem hsRe_sandwich_le_of_two_layers {A B G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A)
    (hB : IsHSProjection B) (hG : IsHSProjection G) (hAG : ∀ X, A (G X) = G X) (hBG : ∀ X, B (G X) = G X) {C : ℝ}
    (h : ∀ X, hsRe (A (B X) - G X) (A (B X) - G X) ≤ C * hsRe X X) (X : Matrix ι ι ℂ) :
    hsRe X (A (B (A X))) ≤ C * hsRe X X + (1 - C) * hsRe X (G X) := by
  have hGA : ∀ Y, G (A Y) = G Y := hA.comp_eq_of_comp_eq hG hAG
  have hGB : ∀ Y, G (B Y) = G Y := hB.comp_eq_of_comp_eq hG hBG
  -- the bound on the kernel of `G`, for the other order of `A` and `B`
  have hY : X - G X ∈ LinearMap.ker G := by rw [LinearMap.mem_ker, map_sub, hG.idem, sub_self]
  have h1 := hsRe_comp_swap_le hA hB (S := LinearMap.ker G) (C := C)
    (fun Y hY => by rw [LinearMap.mem_ker, hGA]; exact hY) (fun Y hY => by rw [LinearMap.mem_ker, hGB]; exact hY)
    (fun Y hY => by
      have h' := h Y
      rwa [LinearMap.mem_ker.1 hY, sub_zero] at h') hY
  rw [map_sub, map_sub, hAG, hBG, ← hsRe_sub_proj hG X, hsRe_sub_right X, hsRe_sub_left, hsRe_sub_right, hsRe_sub_right]
    at h1
  have e1 : hsRe (B (A X)) (G X) = hsRe X (G X) := by
    rw [hsRe_hsProjection_symm hB, hBG, hsRe_hsProjection_symm hA, hAG]
  have e2 : hsRe (G X) (G X) = hsRe X (G X) := by rw [hsRe_hsProjection_symm hG, hG.idem]
  rw [hsRe_symm (G X) (B (A X)), e1, e2] at h1
  rw [hsRe_sandwich_eq hA hB]
  linarith only [h1]

/-- **A symmetric map on an invariant subspace is bounded by its eigenvalues.** Let `T` be symmetric for `tr (Xᴴ Y)` and
preserve the subspace `S`. If the eigenvalue of every eigenvector of `T` in `S` is at most `C`, then
`⟨X, T X⟩ ≤ C ⟨X, X⟩` for all `X ∈ S`. -/
theorem hsRe_le_of_eigenvalue_le_on {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : ∀ X Y, ((T X)ᴴ * Y).trace = (Xᴴ * T Y).trace) {S : Submodule ℂ (Matrix ι ι ℂ)} (hS : ∀ X ∈ S, T X ∈ S)
    {C : ℝ} (h : ∀ (lam : ℝ), ∀ X ∈ S, X ≠ 0 → T X = (lam : ℂ) • X → lam ≤ C) {X : Matrix ι ι ℂ} (hX : X ∈ S) :
    hsRe X (T X) ≤ C * hsRe X X := by
  have hsym : (hsOp T).IsSymmetric := fun v w => by
    obtain ⟨Y, rfl⟩ := vecE.surjective v
    obtain ⟨Z, rfl⟩ := vecE.surjective w
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, hT]
  have hV : ∀ v ∈ S.map vecE.toLinearMap, hsOp T v ∈ S.map vecE.toLinearMap := by
    rintro _ ⟨Y, hY, rfl⟩
    exact ⟨T Y, hS Y hY, (hsOp_vecE T Y).symm⟩
  have h1 := re_inner_le_of_eigenvalue_le (hsym.restrict_invariant hV) (C := C) ?_ ⟨vecE X, X, hX, rfl⟩
  · change (inner ℂ (vecE X) (hsOp T (vecE X))).re ≤ C * ‖vecE X‖ ^ 2 at h1
    rwa [hsOp_vecE, re_inner_vecE, norm_sq_vecE] at h1
  · rintro lam ⟨_, Y, hY, rfl⟩ hne he
    refine h lam Y hY (fun h0 => hne (Subtype.ext ?_)) (vecE.injective ?_)
    · change vecE Y = 0
      rw [h0, map_zero]
    · have he' : hsOp T (vecE Y) = (lam : ℂ) • vecE Y := congrArg Subtype.val he
      rw [← hsOp_vecE, he', map_smul]

/-- The composition of commuting projections over a list depends only on the set of members of the list. -/
theorem listComp_eq_of_mem_iff {κ : Type*} {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l l' : List κ}
    (hE : ∀ i ∈ l, IsHSProjection (E i)) (hc : ∀ i ∈ l, ∀ k ∈ l, ∀ X, E i (E k X) = E k (E i X))
    (h : ∀ i, i ∈ l ↔ i ∈ l') : listComp E l = listComp E l' := by
  classical
  have h1 := list_prod_eq_of_mem_iff (f := fun i => hsCLM (E i))
    (fun i hi => (hE i hi).isStarProjection_hsCLM.isIdempotentElem) (fun i hi k hk => commute_hsCLM (hc i hi k hk)) h
  rw [← hsCLM_listComp, ← hsCLM_listComp] at h1
  refine LinearMap.ext fun X => vecE.injective ?_
  rw [← hsCLM_vecE, ← hsCLM_vecE, h1]

end Forms

/-! ## Intervals of the chain -/

section Intervals

variable {n : ℕ}

/-- The sites `k` of the chain with `a ≤ k < b`. -/
def chainInterval (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun k => a ≤ k.1 ∧ k.1 < b

theorem mem_chainInterval {a b : ℕ} {k : Fin n} : k ∈ chainInterval n a b ↔ a ≤ k.1 ∧ k.1 < b := by
  simp [chainInterval]

/-- The sites `a, a + 1, …, a + m - 1` as an embedding of a chain of `m` sites. -/
def intervalEmb (a m : ℕ) (h : a + m ≤ n) : Fin m ↪ Fin n where
  toFun k := ⟨a + k.1, by omega⟩
  inj' k k' hk := by
    have h' := congrArg Fin.val hk
    simp only at h'
    exact Fin.ext (by omega)

theorem map_intervalEmb {a m : ℕ} (h : a + m ≤ n) :
    Finset.univ.map (intervalEmb a m h) = chainInterval n a (a + m) := by
  ext k
  rw [mem_chainInterval, Finset.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    change a ≤ a + i.1 ∧ a + i.1 < a + m
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨k.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change a + (k.1 - a) = k.1
    omega

/-- The edges `(i, i + 1)` of the chain with `i % 2 = r` whose two sites lie in `[a, b)`. -/
def intervalGates (n a b r : ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).filter fun i => i.1 % 2 = r ∧ a ≤ i.1 ∧ i.1 + 1 < b

theorem mem_intervalGates {a b r : ℕ} {i : Fin (n - 1)} :
    i ∈ intervalGates n a b r ↔ i.1 % 2 = r ∧ a ≤ i.1 ∧ i.1 + 1 < b := by
  simp [intervalGates]

variable {q t : ℕ}

/-- The composition of the averages over the gates `intervalGates n a b r`. -/
def intervalLayer (q t n a b r : ℕ) : Op n q t →ₗ[ℂ] Op n q t := listComp (edgeTwirlL q t) (intervalGates n a b r)

theorem edgeTwirlL_comm_of_mem_intervalGates (q t a b r : ℕ) :
    ∀ i ∈ intervalGates n a b r, ∀ k ∈ intervalGates n a b r, ∀ X : Op n q t,
      edgeTwirlL q t i (edgeTwirlL q t k X) = edgeTwirlL q t k (edgeTwirlL q t i X) := fun _ hi _ hk X =>
  PathGap.edgeTwirlL_comm_of_parity q t ((mem_intervalGates.1 hi).1.trans (mem_intervalGates.1 hk).1.symm) X

theorem isHSProjection_intervalLayer (q t n a b r : ℕ) : IsHSProjection (intervalLayer q t n a b r) :=
  isHSProjection_listComp (fun i _ => PathGap.isHSProjection_edgeTwirlL q t i)
    (edgeTwirlL_comm_of_mem_intervalGates q t a b r)

/-- The operator `T = L₀' L₁' L₀'` of the interval `[a, b)`: the averages over the gates inside the interval with even
left end, then those with odd left end, then again those with even left end. -/
def intervalSandwich (q t n a b : ℕ) : Op n q t →ₗ[ℂ] Op n q t :=
  intervalLayer q t n a b 0 ∘ₗ intervalLayer q t n a b 1 ∘ₗ intervalLayer q t n a b 0

theorem intervalSandwich_apply (q t n a b : ℕ) (X : Op n q t) : intervalSandwich q t n a b X =
    intervalLayer q t n a b 0 (intervalLayer q t n a b 1 (intervalLayer q t n a b 0 X)) := rfl

/-- `⟨X, T X⟩ = ‖L₁' L₀' X‖²` for the operator `T = L₀' L₁' L₀'` of an interval. -/
theorem hsRe_intervalSandwich_eq (q t n a b : ℕ) (X : Op n q t) : hsRe X (intervalSandwich q t n a b X) =
    hsRe (intervalLayer q t n a b 1 (intervalLayer q t n a b 0 X))
      (intervalLayer q t n a b 1 (intervalLayer q t n a b 0 X)) :=
  hsRe_sandwich_eq (isHSProjection_intervalLayer q t n a b 0) (isHSProjection_intervalLayer q t n a b 1) X

/-! ## Transfer from a short chain to an interval -/

/-- **The slices along an interval that starts at an even site turn the layers of the interval into those of a chain of
`m` sites.** -/
theorem slice_intervalLayer {a m : ℕ} (ha : Even a) (h : a + m ≤ n) (r : ℕ)
    (w : PathGap.OutPair (intervalEmb a m h) t q) (X : Op n q t) :
    PathGap.slice (intervalEmb a m h) t w (intervalLayer q t n a (a + m) r X) =
      layerTwirlL q t m r (PathGap.slice (intervalEmb a m h) t w X) := by
  have ha' : a % 2 = 0 := Nat.even_iff.1 ha
  let f : Fin (m - 1) → Fin (n - 1) := fun i => ⟨a + i.1, by have := i.2; omega⟩
  have h1 : intervalLayer q t n a (a + m) r =
      listComp (edgeTwirlL q t) (((List.finRange (m - 1)).filter fun i => i.1 % 2 = r).map f) := by
    refine listComp_eq_of_mem_iff (fun i _ => PathGap.isHSProjection_edgeTwirlL q t i)
      (edgeTwirlL_comm_of_mem_intervalGates q t a (a + m) r) fun k => ?_
    rw [mem_intervalGates, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨k.1 - a, by omega⟩, PathGap.mem_layer.2 ?_, Fin.ext ?_⟩
      · change (k.1 - a) % 2 = r
        omega
      · change a + (k.1 - a) = k.1
        omega
    · rintro ⟨i, hi, rfl⟩
      have h1 := PathGap.mem_layer.1 hi
      have h2 := i.2
      change (a + i.1) % 2 = r ∧ a ≤ a + i.1 ∧ a + i.1 + 1 < a + m
      omega
  rw [h1, layerTwirlL]
  generalize (List.finRange (m - 1)).filter (fun i => i.1 % 2 = r) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, listComp_cons, listComp_cons, ← ih]
    exact PathGap.slice_edgeTwirlL (intervalEmb a m h) t (i := f i) (e := i) (Fin.ext rfl) (Fin.ext rfl) w _

/-- The slices along the interval turn the operator `T` of the interval into `L₀ L₁ L₀` for the two layers of the short
chain. -/
theorem slice_intervalSandwich {a m : ℕ} (ha : Even a) (h : a + m ≤ n)
    (w : PathGap.OutPair (intervalEmb a m h) t q) (X : Op n q t) :
    PathGap.slice (intervalEmb a m h) t w (intervalSandwich q t n a (a + m) X) =
      layerTwirlL q t m 0 (layerTwirlL q t m 1 (layerTwirlL q t m 0 (PathGap.slice (intervalEmb a m h) t w X))) := by
  rw [intervalSandwich_apply, slice_intervalLayer ha, slice_intervalLayer ha, slice_intervalLayer ha]

/-- The slices along the interval turn the Haar average over the interval into the global average of the short chain. -/
theorem slice_regionTwirl_chainInterval {a m : ℕ} (h : a + m ≤ n) (w : PathGap.OutPair (intervalEmb a m h) t q)
    (X : Op n q t) :
    PathGap.slice (intervalEmb a m h) t w (PathGap.regionTwirl q t (chainInterval n a (a + m)) X) =
      globalTwirlL q t m (PathGap.slice (intervalEmb a m h) t w X) := by
  rw [← map_intervalEmb h]
  exact PathGap.slice_regionTwirl (intervalEmb a m h) t w X

/-- **Transfer of a bound on a quadratic form.** Let the interval `[a, a + m)` start at an even site. Suppose that on a
chain of `m` sites `‖L₁ L₀ Y‖² ≤ ⟨Y, B Y⟩` for every `Y` with the property `P`, where the layer `L₀` acts first. If the
slices of `X` along the interval have the property `P` and the slices of `Z` are the images of those of `X` under `B`,
then `⟨X, T X⟩ ≤ ⟨X, Z⟩` for the operator `T` of the interval. By `hsRe_intervalSandwich_eq` the left side is also the
squared norm of the image of `X` under the two layers of the interval. -/
theorem hsRe_intervalSandwich_le_of_slices {a m : ℕ} (ha : Even a) (h : a + m ≤ n) {P : Op m q t → Prop}
    {B : Op m q t → Op m q t}
    (hB : ∀ Y, P Y → hsRe (layerTwirlL q t m 1 (layerTwirlL q t m 0 Y)) (layerTwirlL q t m 1 (layerTwirlL q t m 0 Y)) ≤
      hsRe Y (B Y)) {X Z : Op n q t} (hP : ∀ w, P (PathGap.slice (intervalEmb a m h) t w X))
    (hZ : ∀ w, PathGap.slice (intervalEmb a m h) t w Z = B (PathGap.slice (intervalEmb a m h) t w X)) :
    hsRe X (intervalSandwich q t n a (a + m) X) ≤ hsRe X Z := by
  rw [← PathGap.sum_hsRe_slice (intervalEmb a m h) t, ← PathGap.sum_hsRe_slice (intervalEmb a m h) t X Z]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [slice_intervalSandwich ha, hsRe_sandwich_eq (PathGap.isHSProjection_layerTwirlL q t m 0)
    (PathGap.isHSProjection_layerTwirlL q t m 1), hZ]
  exact hB _ (hP w)

/-- **Transfer of a bound for eigenvectors.** Let the interval `[a, a + m)` start at an even site. Let `C` act on
operators of the short chain and `C'` on operators of the whole chain, such that the slices along the interval turn
`C'` into `C`; the example is the Casimir operator of the interval. If `‖L₁ L₀ Y‖² ≤ K ‖Y‖²` for every `Y` on the
short chain with `C Y = v Y`, then `⟨X, T X⟩ ≤ K ⟨X, X⟩` for every `X` on the whole chain with `C' X = v X`. -/
theorem hsRe_intervalSandwich_le_of_eigenvector {a m : ℕ} (ha : Even a) (h : a + m ≤ n) {C : Op m q t → Op m q t}
    {C' : Op n q t → Op n q t}
    (hC : ∀ w X, PathGap.slice (intervalEmb a m h) t w (C' X) = C (PathGap.slice (intervalEmb a m h) t w X)) {v : ℂ}
    {K : ℝ} (hK : ∀ Y, C Y = v • Y → hsRe (layerTwirlL q t m 1 (layerTwirlL q t m 0 Y))
      (layerTwirlL q t m 1 (layerTwirlL q t m 0 Y)) ≤ K * hsRe Y Y) {X : Op n q t} (hX : C' X = v • X) :
    hsRe X (intervalSandwich q t n a (a + m) X) ≤ K * hsRe X X := by
  rw [← hsRe_smul_right]
  refine hsRe_intervalSandwich_le_of_slices ha h (P := fun Y => C Y = v • Y) (B := fun Y => (K : ℂ) • Y)
    (fun Y hY => ?_) (fun w => ?_) (fun w => map_smul _ _ _)
  · rw [hsRe_smul_right]
    exact hK Y hY
  · rw [← hC, hX, map_smul]

/-- `0 ≤ (2 q / (q² + 1))² < 1` for `q ≥ 2`. -/
theorem sq_two_overlap_lt_one {q : ℕ} (hq : 2 ≤ q) : (2 * PathGap.overlap q) ^ 2 < 1 := by
  have h0 : 0 ≤ 2 * PathGap.overlap q := mul_nonneg zero_le_two (PathGap.overlap_nonneg q)
  have h1 := pathGapGe_value_pos hq
  rw [← PathGap.one_sub_two_overlap q] at h1
  exact pow_lt_one₀ h0 (by linarith only [h1]) two_ne_zero

/-- The uniform bound on a chain of `m ≥ 2` sites: `⟨Y, L₀ L₁ L₀ Y⟩ ≤ g ⟨Y, Y⟩ + (1 - g) ⟨Y, G Y⟩` with
`g = (2 q / (q² + 1))²` and the global average `G`. -/
theorem hsRe_layers_sandwich_le {m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (Y : Op m q t) :
    hsRe Y (layerTwirlL q t m 0 (layerTwirlL q t m 1 (layerTwirlL q t m 0 Y))) ≤
      (2 * PathGap.overlap q) ^ 2 * hsRe Y Y + (1 - (2 * PathGap.overlap q) ^ 2) * hsRe Y (globalTwirlL q t m Y) := by
  refine hsRe_sandwich_le_of_two_layers (PathGap.isHSProjection_layerTwirlL q t m 0)
    (PathGap.isHSProjection_layerTwirlL q t m 1) (PathGap.isHSProjection_globalTwirlL q t m) (fun X => ?_) (fun X => ?_)
    (fun X => ?_) Y
  · rw [PathGap.layerTwirlL_apply]
    exact PathGap.layerTwirl_globalTwirl q t m 0 X
  · rw [PathGap.layerTwirlL_apply]
    exact PathGap.layerTwirl_globalTwirl q t m 1 X
  · rw [PathGap.layerTwirlL_apply, PathGap.layerTwirlL_apply]
    exact brickworkBound_two_overlap hq hm t X

/-- **The uniform bound on an interval.** Let `[a, b)` be an interval of at least two sites that starts at an even site,
`T` its operator `L₀' L₁' L₀'` and `F` the Haar average over it. Then
`⟨X, T X⟩ ≤ g ⟨X, X⟩ + (1 - g) ⟨X, F X⟩` with `g = (2 q / (q² + 1))²`. -/
theorem hsRe_intervalSandwich_le_uniform {a b : ℕ} (hq : 2 ≤ q) (ha : Even a) (hab : a + 2 ≤ b) (hb : b ≤ n)
    (X : Op n q t) :
    hsRe X (intervalSandwich q t n a b X) ≤ (2 * PathGap.overlap q) ^ 2 * hsRe X X +
      (1 - (2 * PathGap.overlap q) ^ 2) * hsRe X (PathGap.regionTwirl q t (chainInterval n a b) X) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  rw [← hsRe_smul_right, ← hsRe_smul_right, ← hsRe_add_right]
  refine hsRe_intervalSandwich_le_of_slices ha hb (P := fun _ => True)
    (B := fun Y => (((2 * PathGap.overlap q) ^ 2 : ℝ) : ℂ) • Y +
      ((1 - (2 * PathGap.overlap q) ^ 2 : ℝ) : ℂ) • globalTwirlL q t m Y)
    (fun Y _ => ?_) (fun _ => trivial) (fun w => ?_)
  · rw [hsRe_add_right, hsRe_smul_right, hsRe_smul_right,
      ← hsRe_sandwich_eq (PathGap.isHSProjection_layerTwirlL q t m 0) (PathGap.isHSProjection_layerTwirlL q t m 1)]
    exact hsRe_layers_sandwich_le hq (by omega) Y
  · rw [map_add, map_smul, map_smul, slice_regionTwirl_chainInterval]

/-! ## Commutation -/

/-- The average over an interval absorbs the averages over the edges inside it: it commutes with them. -/
theorem edgeTwirlL_regionTwirl_comm_of_mem {a b : ℕ} (hb : b ≤ n) {e : Fin (n - 1)} (h1 : a ≤ e.1) (h2 : e.1 + 1 < b)
    (X : Op n q t) : PathGap.regionTwirl q t (chainInterval n a b) (edgeTwirlL q t e X) =
      edgeTwirlL q t e (PathGap.regionTwirl q t (chainInterval n a b) X) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have h3 : ∀ Y : Op n q t, edgeTwirlL q t e (PathGap.regionTwirl q t (chainInterval n a (a + m)) Y) =
      PathGap.regionTwirl q t (chainInterval n a (a + m)) Y := fun Y => by
    refine PathGap.eq_of_slice_eq (intervalEmb a m hb) t fun w => ?_
    let i : Fin (m - 1) := ⟨e.1 - a, by omega⟩
    have hL : intervalEmb a m hb (siteL i) = siteL e := Fin.ext (by
      change a + (e.1 - a) = e.1
      omega)
    have hR : intervalEmb a m hb (siteR i) = siteR e := Fin.ext (by
      change a + (e.1 - a + 1) = e.1 + 1
      omega)
    rw [PathGap.slice_edgeTwirlL (intervalEmb a m hb) t hL hR, slice_regionTwirl_chainInterval]
    exact PathGap.edgeTwirl_globalTwirl q t i _
  rw [h3, (PathGap.isHSProjection_edgeTwirlL q t e).comp_eq_of_comp_eq (PathGap.isHSProjection_regionTwirl q t _) h3 X]

/-- **The average over an interval commutes with the average over every edge that lies inside the interval or is
disjoint from it.** -/
theorem edgeTwirlL_regionTwirl_comm {a b : ℕ} (hb : b ≤ n) {e : Fin (n - 1)}
    (he : (a ≤ e.1 ∧ e.1 + 1 < b) ∨ e.1 + 1 < a ∨ b ≤ e.1) (X : Op n q t) :
    PathGap.regionTwirl q t (chainInterval n a b) (edgeTwirlL q t e X) =
      edgeTwirlL q t e (PathGap.regionTwirl q t (chainInterval n a b) X) := by
  rcases he with ⟨h1, h2⟩ | he
  · exact edgeTwirlL_regionTwirl_comm_of_mem hb h1 h2 X
  · rw [PathGap.edgeTwirlL_eq_regionTwirl]
    refine PathGap.regionTwirl_comm q t (Finset.disjoint_left.2 fun k hk hk' => ?_) X
    rw [mem_chainInterval] at hk
    simp only [PathGap.edgeSites, siteL, siteR, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk'
    omega

/-- The averages over disjoint intervals commute. -/
theorem regionTwirl_chainInterval_comm {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) (X : Op n q t) :
    PathGap.regionTwirl q t (chainInterval n a b) (PathGap.regionTwirl q t (chainInterval n a' b') X) =
      PathGap.regionTwirl q t (chainInterval n a' b') (PathGap.regionTwirl q t (chainInterval n a b) X) := by
  refine PathGap.regionTwirl_comm q t (Finset.disjoint_left.2 fun k hk hk' => ?_) X
  rw [mem_chainInterval] at hk hk'
  omega

/-- The averages over two edges that are not neighbours commute. -/
theorem edgeTwirlL_comm_of_ne {i k : Fin (n - 1)} (h1 : i.1 + 1 ≠ k.1) (h2 : k.1 + 1 ≠ i.1) (X : Op n q t) :
    edgeTwirlL q t i (edgeTwirlL q t k X) = edgeTwirlL q t k (edgeTwirlL q t i X) := by
  rcases lt_trichotomy i.1 k.1 with h | h | h
  · exact PathGap.edgeTwirlL_comm q t (by omega) X
  · rw [Fin.ext h]
  · exact (PathGap.edgeTwirlL_comm q t (by omega) X).symm

/-- A subspace that is invariant under the averages over all edges is invariant under the average over a layer. -/
theorem layerTwirlL_mem {S : Submodule ℂ (Op n q t)} (hS : ∀ e, ∀ X ∈ S, edgeTwirlL q t e X ∈ S) (r : ℕ) :
    ∀ X ∈ S, layerTwirlL q t n r X ∈ S := by
  intro X hX
  rw [layerTwirlL]
  induction (List.finRange (n - 1)).filter (fun i => i.1 % 2 = r) with
  | nil => exact hX
  | cons i l ih => exact hS i _ ih

end Intervals

/-! ## Blocks -/

section Blocks

variable {n q j m : ℕ} {start : ℕ → ℕ}

/-- **Eigenvectors and one family of disjoint intervals.** Let the chain be cut into `m` blocks
`[start i, start (i + 1))` that start at even sites, and let `I_i`, `i < m - 1`, be the union of the blocks `i` and
`i + 1`. Let `p` select indices such that the intervals `I_i` with `p i` are disjoint. Under the assumptions on `D i`
in the module docstring, `L₀ L₁ L₀ X = λ X` implies `λ ∑ ⟨X, D i X⟩ ≤ a / (1 - g) ⟨X, X⟩`, where the sum is over the
`i` with `p i`. -/
theorem eigenvalue_mul_sum_blocks_le (hq : 2 ≤ q) (hst : StrictMono start) (hend : start m = n)
    (heven : ∀ i < m, Even (start i)) {D : Fin (m - 1) → Op n q j →ₗ[ℂ] Op n q j}
    (hD : ∀ i X Y, ((D i X)ᴴ * Y).trace = (Xᴴ * D i Y).trace) (hD0 : ∀ i X, 0 ≤ hsRe X (D i X))
    (hDE : ∀ (i : Fin (m - 1)) (e : Fin (n - 1)),
      (start i.1 ≤ e.1 ∧ e.1 + 1 < start (i.1 + 2)) ∨ e.1 + 1 < start i.1 ∨ start (i.1 + 2) ≤ e.1 →
        ∀ X, D i (edgeTwirlL q j e X) = edgeTwirlL q j e (D i X)) {a : ℝ} (ha : 0 ≤ a)
    (hDT : ∀ (i : Fin (m - 1)) (X : Op n q j),
      hsRe X (D i (intervalSandwich q j n (start i.1) (start (i.1 + 2)) X)) ≤
        a * hsRe X (X - PathGap.regionTwirl q j (chainInterval n (start i.1) (start (i.1 + 2))) X))
    (p : Fin (m - 1) → Prop) [DecidablePred p]
    (hp : ∀ i k, p i → p k → i ≠ k → i.1 + 2 ≤ k.1 ∨ k.1 + 2 ≤ i.1) {lam : ℝ} {X : Op n q j}
    (hX : layerTwirlL q j n 0 (layerTwirlL q j n 1 (layerTwirlL q j n 0 X)) = (lam : ℂ) • X) :
    lam * ∑ i : {i // p i}, hsRe X (D i.1 X) ≤ a / (1 - (2 * PathGap.overlap q) ^ 2) * hsRe X X := by
  have hle : ∀ i : Fin (m - 1), start (i.1 + 2) ≤ n := fun i => by
    rw [← hend]
    exact hst.monotone (by omega)
  have hsep : ∀ i k : {i // p i}, i ≠ k → start (i.1.1 + 2) ≤ start k.1.1 ∨ start (k.1.1 + 2) ≤ start i.1.1 :=
    fun i k hik => (hp i.1 k.1 i.2 k.2 fun h => hik (Subtype.ext h)).imp (fun h => hst.monotone h)
      fun h => hst.monotone h
  -- an edge inside the interval of `k` lies inside the interval of `i` or is disjoint from it
  have hloc : ∀ (i k : {i // p i}) (r : ℕ), ∀ e ∈ intervalGates n (start k.1.1) (start (k.1.1 + 2)) r,
      (start i.1.1 ≤ e.1 ∧ e.1 + 1 < start (i.1.1 + 2)) ∨ e.1 + 1 < start i.1.1 ∨ start (i.1.1 + 2) ≤ e.1 := by
    intro i k r e he
    obtain ⟨-, h1, h2⟩ := mem_intervalGates.1 he
    by_cases hik : i = k
    · subst hik
      exact Or.inl ⟨h1, h2⟩
    · have := hsep i k hik
      omega
  refine hs_eigenvector_sum_blocks_le (β := {i // p i}) (O := edgeTwirlL q j) (E := edgeTwirlL q j)
    (lo := (List.finRange (n - 1)).filter fun i => i.1 % 2 = 0)
    (le := (List.finRange (n - 1)).filter fun i => i.1 % 2 = 1)
    (bo := fun i => intervalGates n (start i.1.1) (start (i.1.1 + 2)) 0)
    (be := fun i => intervalGates n (start i.1.1) (start (i.1.1 + 2)) 1) (D := fun i => D i.1)
    (F := fun i => PathGap.regionTwirl q j (chainInterval n (start i.1.1) (start (i.1.1 + 2))))
    (fun k _ => PathGap.isHSProjection_edgeTwirlL q j k) (fun k _ => PathGap.isHSProjection_edgeTwirlL q j k)
    (PathGap.edgeTwirlL_comm_of_mem_layer q j 0) (PathGap.edgeTwirlL_comm_of_mem_layer q j 1)
    (fun i k hk => PathGap.mem_layer.2 (mem_intervalGates.1 hk).1)
    (fun i k hk => PathGap.mem_layer.2 (mem_intervalGates.1 hk).1) ?_ ?_ (fun i => hD i.1) (fun i => hD0 i.1)
    (fun i => PathGap.isHSProjection_regionTwirl q j _) (fun i k e he => hDE i.1 e (hloc i k 0 e he))
    (fun i k e he => hDE i.1 e (hloc i k 1 e he))
    (fun i k e he => edgeTwirlL_regionTwirl_comm (hle i.1) (hloc i k 0 e he))
    (fun i k e he => edgeTwirlL_regionTwirl_comm (hle i.1) (hloc i k 1 e he)) ?_ ha (sq_nonneg _)
    (sq_two_overlap_lt_one hq) (fun i => hDT i.1) ?_ hX
  · -- no gate lies in two intervals
    intro i k hik e he he'
    obtain ⟨-, h1, h2⟩ := mem_intervalGates.1 he
    obtain ⟨-, h3, h4⟩ := mem_intervalGates.1 he'
    have := hsep i k hik
    omega
  · -- a gate of the first layer outside an interval commutes with the gates of the second layer inside
    intro i k hk hk' e he
    have h1 := PathGap.mem_layer.1 hk
    obtain ⟨h2, h3, h4⟩ := mem_intervalGates.1 he
    have h5 : start i.1.1 % 2 = 0 := Nat.even_iff.1 (heven i.1.1 (by have := i.1.2; omega))
    have h6 : start (i.1.1 + 2) = n ∨ start (i.1.1 + 2) % 2 = 0 := by
      rcases Nat.lt_or_ge (i.1.1 + 2) m with h | h
      · exact Or.inr (Nat.even_iff.1 (heven _ h))
      · have h' : i.1.1 + 2 = m := by have := i.1.2; omega
        exact Or.inl (by rw [h', hend])
    have h7 := k.2
    have h8 : ¬ (start i.1.1 ≤ k.1 ∧ k.1 + 1 < start (i.1.1 + 2)) := fun h =>
      hk' (mem_intervalGates.2 ⟨h1, h⟩)
    exact edgeTwirlL_comm_of_ne (by omega) (by omega)
  · intro i k Y
    by_cases hik : i = k
    · subst hik
      rfl
    · exact regionTwirl_chainInterval_comm (hsep i k hik) Y
  · intro i Y
    refine hsRe_intervalSandwich_le_uniform hq (heven i.1.1 (by have := i.1.2; omega)) ?_ (hle i.1) Y
    have h1 := hst (Nat.lt_succ_self i.1.1)
    have h2 := hst (Nat.lt_succ_self (i.1.1 + 1))
    change start i.1.1 < start (i.1.1 + 1) at h1
    change start (i.1.1 + 1) < start (i.1.1 + 2) at h2
    omega

/-- **From the blocks to the two layers, on an invariant subspace.** Let the chain be cut into `m` blocks
`[start i, start (i + 1))` that start at even sites, and let `I_i`, `i < m - 1`, be the union of the blocks `i` and
`i + 1`. Let `S` be a subspace that is invariant under the averages over all edges. Let `D i` be symmetric nonnegative
maps that commute with the average over every edge that lies inside `I_i` or is disjoint from it, let
`⟨X, D i T_i X⟩ ≤ a ⟨X, X - F_i X⟩` for all `X`, and let `κ ⟨X, X⟩ ≤ ∑ i, ⟨X, D i X⟩` for `X ∈ S`, with `κ > 0`. Then
for `X ∈ S` both `‖L₀ L₁ X‖²` and `‖L₁ L₀ X‖²` are at most `2 a / (κ (1 - g)) ‖X‖²`, with `g = (2 q / (q² + 1))²`. -/
theorem hsRe_two_layers_le_of_blocks (hq : 2 ≤ q) (hst : StrictMono start) (hend : start m = n)
    (heven : ∀ i < m, Even (start i)) {D : Fin (m - 1) → Op n q j →ₗ[ℂ] Op n q j}
    (hD : ∀ i X Y, ((D i X)ᴴ * Y).trace = (Xᴴ * D i Y).trace) (hD0 : ∀ i X, 0 ≤ hsRe X (D i X))
    (hDE : ∀ (i : Fin (m - 1)) (e : Fin (n - 1)),
      (start i.1 ≤ e.1 ∧ e.1 + 1 < start (i.1 + 2)) ∨ e.1 + 1 < start i.1 ∨ start (i.1 + 2) ≤ e.1 →
        ∀ X, D i (edgeTwirlL q j e X) = edgeTwirlL q j e (D i X)) {a : ℝ} (ha : 0 ≤ a)
    (hDT : ∀ (i : Fin (m - 1)) (X : Op n q j),
      hsRe X (D i (intervalSandwich q j n (start i.1) (start (i.1 + 2)) X)) ≤
        a * hsRe X (X - PathGap.regionTwirl q j (chainInterval n (start i.1) (start (i.1 + 2))) X))
    {S : Submodule ℂ (Op n q j)} (hS : ∀ e, ∀ X ∈ S, edgeTwirlL q j e X ∈ S) {κ : ℝ} (hκ : 0 < κ)
    (hsum : ∀ X ∈ S, κ * hsRe X X ≤ ∑ i, hsRe X (D i X)) {X : Op n q j} (hX : X ∈ S) :
    hsRe (layerTwirlL q j n 0 (layerTwirlL q j n 1 X)) (layerTwirlL q j n 0 (layerTwirlL q j n 1 X)) ≤
        2 * a / (κ * (1 - (2 * PathGap.overlap q) ^ 2)) * hsRe X X ∧
      hsRe (layerTwirlL q j n 1 (layerTwirlL q j n 0 X)) (layerTwirlL q j n 1 (layerTwirlL q j n 0 X)) ≤
        2 * a / (κ * (1 - (2 * PathGap.overlap q) ^ 2)) * hsRe X X := by
  have h0 := PathGap.isHSProjection_layerTwirlL q j n 0
  have h1 := PathGap.isHSProjection_layerTwirlL q j n 1
  have hS0 := layerTwirlL_mem hS 0
  have hS1 := layerTwirlL_mem hS 1
  have hg : 0 < 1 - (2 * PathGap.overlap q) ^ 2 := sub_pos.2 (sq_two_overlap_lt_one hq)
  -- the eigenvalues of `L₀ L₁ L₀` on `S`
  have key : ∀ (lam : ℝ), ∀ Y ∈ S, Y ≠ 0 →
      (layerTwirlL q j n 0 ∘ₗ layerTwirlL q j n 1 ∘ₗ layerTwirlL q j n 0) Y = (lam : ℂ) • Y →
        lam ≤ 2 * a / (κ * (1 - (2 * PathGap.overlap q) ^ 2)) := by
    intro lam Y hY hY0 hlam
    have hpos : 0 < hsRe Y Y := hsRe_self_pos hY0
    have hlam0 : 0 ≤ lam := by
      have h2 : 0 ≤ hsRe Y ((layerTwirlL q j n 0 ∘ₗ layerTwirlL q j n 1 ∘ₗ layerTwirlL q j n 0) Y) :=
        (hsRe_self_nonneg _).trans_eq (hsRe_sandwich_eq h0 h1 Y).symm
      rw [hlam, hsRe_smul_right] at h2
      exact nonneg_of_mul_nonneg_left h2 hpos
    have hA := eigenvalue_mul_sum_blocks_le hq hst hend heven hD hD0 hDE ha hDT (fun i => i.1 % 2 = 0)
      (fun i k hi hk hik => by
        have h' : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        omega) hlam
    have hB := eigenvalue_mul_sum_blocks_le hq hst hend heven hD hD0 hDE ha hDT (fun i => ¬ i.1 % 2 = 0)
      (fun i k hi hk hik => by
        have h' : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        omega) hlam
    have hAB := Fintype.sum_subtype_add_sum_subtype (fun i : Fin (m - 1) => i.1 % 2 = 0) fun i => hsRe Y (D i Y)
    have h3 := mul_le_mul_of_nonneg_left (hsum Y hY) hlam0
    rw [← hAB, mul_add] at h3
    have h4 : lam * κ * hsRe Y Y ≤ 2 * a / (1 - (2 * PathGap.overlap q) ^ 2) * hsRe Y Y := by
      have e : 2 * a / (1 - (2 * PathGap.overlap q) ^ 2) = 2 * (a / (1 - (2 * PathGap.overlap q) ^ 2)) := by ring
      rw [e]
      linarith only [h3, hA, hB]
    have h5 := le_of_mul_le_mul_right h4 hpos
    rw [le_div_iff₀ (mul_pos hκ hg), ← mul_assoc]
    exact (le_div_iff₀ hg).1 h5
  have h10 : ∀ Y ∈ S, hsRe (layerTwirlL q j n 1 (layerTwirlL q j n 0 Y)) (layerTwirlL q j n 1 (layerTwirlL q j n 0 Y)) ≤
      2 * a / (κ * (1 - (2 * PathGap.overlap q) ^ 2)) * hsRe Y Y := by
    intro Y hY
    rw [← hsRe_sandwich_eq h0 h1]
    refine hsRe_le_of_eigenvalue_le_on (T := layerTwirlL q j n 0 ∘ₗ layerTwirlL q j n 1 ∘ₗ layerTwirlL q j n 0)
      (fun Z W => ?_) (fun Z hZ => hS0 _ (hS1 _ (hS0 _ hZ))) key hY
    simp only [LinearMap.comp_apply]
    rw [h0.trace_symm, h1.trace_symm, h0.trace_symm]
  exact ⟨hsRe_comp_swap_le h1 h0 hS1 hS0 h10 hX, h10 X hX⟩

/-! ## Traceless operators -/

/-- The subspace of traceless operators on `j` copies of the chain. -/
def tracelessOps (q j n : ℕ) : Submodule ℂ (Op n q j) where
  carrier := {X | Rqc.Weingarten.IsTraceless X}
  zero_mem' _ _ _ _ := Finset.sum_eq_zero fun _ _ => rfl
  add_mem' {X Y} hX hY r s I J := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    rw [hX r s I J, hY r s I J, add_zero]
  smul_mem' c X hX r s I J := by
    simp only [Matrix.smul_apply, ← Finset.smul_sum]
    rw [hX r s I J, smul_zero]

theorem mem_tracelessOps {X : Op n q j} : X ∈ tracelessOps q j n ↔ Rqc.Weingarten.IsTraceless X := Iff.rfl

/-- The average over an edge preserves traceless operators. -/
theorem edgeTwirlL_mem_tracelessOps (e : Fin (n - 1)) {X : Op n q j} (hX : X ∈ tracelessOps q j n) :
    edgeTwirlL q j e X ∈ tracelessOps q j n :=
  Rqc.Weingarten.IsTraceless.groupTwirl_comp (haarι (Fin q × Fin q)) hX (PathGap.gateRep e)

/-- The layer average of `Designs/Strong/Relative/DegreeDecay/Statement.lean` is that of the library `PathGap`. -/
theorem chainLayerTwirl_eq_layerTwirlL (r : ℕ) (X : Op n q j) : chainLayerTwirl q j n r X = layerTwirlL q j n r X := by
  rw [PathGap.layerTwirlL_apply]
  unfold chainLayerTwirl chainLayer PathGap.layerTwirl
  rw [List.foldr_map]
  rfl

/-- **From the blocks to two brickwork layers on traceless operators.** Let the chain of `n` sites be cut into `m`
blocks `[start i, start (i + 1))` that start at even sites; such partitions come from `Rqc.exists_blockPartition`. For
`i < m - 1` let `I_i = [start i, start (i + 2))` be the union of the blocks `i` and `i + 1`, `T_i = intervalSandwich`
its operator `L₀' L₁' L₀'`, and `F_i` the Haar average over the unitary group of `I_i`. Let `D i` be linear maps such
that

* `D i` is symmetric and nonnegative for the Hilbert–Schmidt pairing;
* `D i` commutes with the average over every edge `(e, e + 1)` that lies inside `I_i` or is disjoint from it;
* `⟨X, D i T_i X⟩ ≤ a ⟨X, X - F_i X⟩` for every operator `X`;
* `(j / 2) ⟨X, X⟩ ≤ ∑ i, ⟨X, D i X⟩` for every traceless `X`.

Then two brickwork layers, first the edges with odd and then those with even left end, satisfy
`‖L₀ L₁ X‖² ≤ 4 a / (j (1 - g)) ‖X‖²` for every traceless `X`, with `g = (2 q / (q² + 1))²`. -/
theorem hsRe_chainLayerTwirl_le_of_blocks (hq : 2 ≤ q) (hj : 1 ≤ j) (hst : StrictMono start) (hend : start m = n)
    (heven : ∀ i < m, Even (start i)) {D : Fin (m - 1) → Op n q j →ₗ[ℂ] Op n q j}
    (hD : ∀ i X Y, ((D i X)ᴴ * Y).trace = (Xᴴ * D i Y).trace) (hD0 : ∀ i X, 0 ≤ hsRe X (D i X))
    (hDE : ∀ (i : Fin (m - 1)) (e : Fin (n - 1)),
      (start i.1 ≤ e.1 ∧ e.1 + 1 < start (i.1 + 2)) ∨ e.1 + 1 < start i.1 ∨ start (i.1 + 2) ≤ e.1 →
        ∀ X, D i (edgeTwirlL q j e X) = edgeTwirlL q j e (D i X)) {a : ℝ} (ha : 0 ≤ a)
    (hDT : ∀ (i : Fin (m - 1)) (X : Op n q j),
      hsRe X (D i (intervalSandwich q j n (start i.1) (start (i.1 + 2)) X)) ≤
        a * hsRe X (X - PathGap.regionTwirl q j (chainInterval n (start i.1) (start (i.1 + 2))) X))
    (hsum : ∀ X : Op n q j, IsTracelessR X → (j : ℝ) / 2 * hsRe X X ≤ ∑ i, hsRe X (D i X)) {X : Op n q j}
    (hX : IsTracelessR X) :
    hsRe (chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X)) (chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X)) ≤
      4 * a / (j * (1 - (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2)) * hsRe X X := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h := (hsRe_two_layers_le_of_blocks hq hst hend heven hD hD0 hDE ha hDT (S := tracelessOps q j n)
    (fun e _ hY => edgeTwirlL_mem_tracelessOps e hY) (half_pos hj0) (fun Y hY => hsum Y hY) hX).1
  rw [chainLayerTwirl_eq_layerTwirlL, chainLayerTwirl_eq_layerTwirlL]
  refine h.trans_eq ?_
  rw [PathGap.overlap, ← mul_div_assoc]
  congr 1
  rw [show (j : ℝ) / 2 * (1 - (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) =
    j * (1 - (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) / 2 by ring, div_div_eq_mul_div]
  congr 1
  ring

end Blocks

end StrongKDesign

end
