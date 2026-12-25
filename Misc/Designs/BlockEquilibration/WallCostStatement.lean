import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement

/-!
# Wall cost `m*` in place of the window count: statements

Audit surface for the note *Wall cost m\* in place of the window count K* (2026-11-26,
`BlockEquilibration/note/wall_cost.md`). Imports only Mathlib (through
`Designs/TwoCopies/ConnectedBlocks/EquilibrationStatement.lean`). The proofs are in `BlockEquilibration/WallCost/`.

Conventions of the note. A schedule `S : List (Gate n)` fires in list order, `P_S = P_{e₁} ⋯ P_{e_m}`
(`schedKernel`). `Π` is the projection onto `span{1, χ}` in `L²(π)` (`projPi`). A *wall* through a list `W`,
processed in list order, is a sequence of sets `D_t`: at a gate with exactly one endpoint in `D` (a crossing) the
wall goes to `D ∪ e` or `D \ e`, otherwise it stays; it is persistent if every `D_t` is live (nonempty and not
everything). `mstarFrom W A` is the least number of crossings of a persistent wall from `A` (`⊤` if there is none),
and `mstar W` its minimum over `A`. `epow c m` is `c ^ m` with `c ^ ⊤ = 0`.

The partition process of the note is adapted to a filtration, with merge probability `≥ p' = 1 - θ` at every
conflict and directions chosen by an adaptive adversary. Here it is represented by its Bellman value
`advValue θ f W t`: the largest expected value of `f(p_end)` over all adaptive adversaries (who choose the direction
and any merge probability in `[1 - θ, 1]` at each conflict, knowing the past). Every process satisfying
condition (P) of the note has `E f(p_end) ≤ advValue`, so the bounds below are the note's bounds.
`fixValue θ D t` is the expectation for fixed directions `D` and merge probability exactly `1 - θ`; it is the
function `Fval` of `Designs/TwoCopies/ConnectedBlocks/ClusterProcess.lean`, and `fixValue θ D ⊥` over the orientations
`D` of `S.reverse` is the quantity `δ(S)` of the log-depth proof.

## Main statements

* `WallL2Strong`, `WallL2` (Theorem 1): `‖P_S - Π‖² ≤ c_n^{m*(S^rev S)} = c_n^{2 m*(S)}`, `c_n = η cos(π/n)`.
* `MstarReverse`, `MstarDouble`, `MstarSuperadd`, `MstarNotAdditive` (Theorem 2).
* `WallL2Lower`, `WallL2Exact3` (Theorem 3): `β^{m*(S)} ≤ ‖P_S - Π‖`, with equality at `n = 3`.
* `ExpMoment`, `LemmaC`, `WindowMoment`, `WindowMomentFrom` (Lemma 4, Corollary 4.1).
* `WallUnion`, `WallUnionCount` (Theorem 5), `BurnIn`, `BurnInSimple`, `BurnInRatio` (Corollary 5.1).
* `LayerBound`, `BrickworkMstar`, `HypercubeMstar` (Lemmas 5.2, 5.3), `BrickworkRatio`, `HypercubeRatio`
  (Corollary 5.4).
* `Smoothing`, `Hybrid` (Theorem 6).
* `FixLeAdv`, `WallLowerFix`, `WallLowerDelta` (Proposition 7).
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Constants -/

/-- `β = q/(q²+1)`. -/
def beta (q : ℝ) : ℝ := q / (q ^ 2 + 1)

/-- `c_n = η cos(π/n) = 2β cos(π/n)`. -/
def cWall (n : ℕ) (q : ℝ) : ℝ := 2 * beta q * Real.cos (Real.pi / n)

/-- `c ^ m` for `m : ℕ∞`, with `c ^ ⊤ = 0`. -/
def epow (c : ℝ) : ℕ∞ → ℝ := ENat.recTopCoe 0 fun k => c ^ k

/-! ## Walls -/

/-- A live set: neither empty nor all sites. -/
def IsLive (A : Finset (Fin n)) : Prop := A.Nonempty ∧ A ≠ univ

instance (A : Finset (Fin n)) : Decidable (IsLive A) := by unfold IsLive; infer_instance

/-- The gate `e` has exactly one endpoint in `A`. -/
def IsCross (A : Finset (Fin n)) (e : Gate n) : Prop := ¬ (e.fst ∈ A ↔ e.snd ∈ A)

instance (A : Finset (Fin n)) (e : Gate n) : Decidable (IsCross A e) := by unfold IsCross; infer_instance

/-- `m*(W; A)`: the least number of crossings of a persistent wall through `W` (processed in list order) started
at `A`; `⊤` if there is none (in particular if `A` is not live). At a crossing the wall goes to `A ∪ e` (the outside
endpoint joins) or `A \ e` (the inside endpoint leaves). -/
def mstarFrom : List (Gate n) → Finset (Fin n) → ℕ∞
  | [], A => if IsLive A then 0 else ⊤
  | e :: W, A =>
    if IsLive A then
      if IsCross A e then
        1 + min (mstarFrom W (A ∪ {e.fst, e.snd})) (mstarFrom W (A \ {e.fst, e.snd}))
      else mstarFrom W A
    else ⊤

/-- `m*(W) = min_A m*(W; A)`. -/
def mstar (W : List (Gate n)) : ℕ∞ := ⨅ A : Finset (Fin n), mstarFrom W A

/-! ## `L²(π)` -/

/-- `‖f‖²` in `L²(π)`. -/
def l2sq (q : ℝ) (f : Config n → ℝ) : ℝ := ∑ x, piWeight q x * f x ^ 2

/-- `Π(σ, τ) = π_s(τ) 1[σ, τ in the same sector]`: the `L²(π)`-orthogonal projection onto `span{1, χ}`. -/
def projPi (q : ℝ) : Matrix (Config n) (Config n) ℝ := fun σ τ =>
  if parity σ = parity τ then sectorWeight q τ else 0

/-! ## The partition process -/

/-- The partition joining `a` and `b` and nothing else. -/
def joinPair (a b : Fin n) : Setoid (Fin n) := Relation.EqvGen.setoid fun x y => x = a ∧ y = b

/-- Site `u` leaves its part and joins the part of `v`. -/
def moveTo (t : Setoid (Fin n)) (u v : Fin n) : Setoid (Fin n) := t.comap (Function.update id u v)

/-- The number of parts. -/
def nParts (t : Setoid (Fin n)) : ℕ := Nat.card (Quotient t)

/-- `t ∨ B`: `t` joined along all gates of `B`. -/
def joinList : List (Gate n) → Setoid (Fin n) → Setoid (Fin n)
  | [], t => t
  | e :: B, t => joinList B (t ⊔ joinPair e.fst e.snd)

open Classical in
/-- The adversarial value `sup E[f(p_end)]` of the partition process on `W`, processed in list order, from `t`.
At a gate inside a part nothing happens. At a conflict the adversary picks a merge probability `r ∈ [1 - th, 1]`
and a direction; the value `r · merge + (1 - r) · move` is largest at `r = 1` or `r = 1 - th`. -/
def advValue (th : ℝ) (f : Setoid (Fin n) → ℝ) : List (Gate n) → Setoid (Fin n) → ℝ
  | [], t => f t
  | e :: W, t =>
    if t e.fst e.snd then advValue th f W t
    else max (advValue th f W (t ⊔ joinPair e.fst e.snd))
      ((1 - th) * advValue th f W (t ⊔ joinPair e.fst e.snd) +
        th * max (advValue th f W (moveTo t e.fst e.snd)) (advValue th f W (moveTo t e.snd e.fst)))

/-- The excess `|p| - 1`. -/
def excess (t : Setoid (Fin n)) : ℝ := (nParts t : ℝ) - 1

/-- The process with fixed directions (`(u, v)`: `u` joins the part of `v`) and merge probability `1 - th`:
the expected final excess (the function `Fval` of `Designs/TwoCopies/ConnectedBlocks/ClusterProcess.lean`). -/
def fixValue (th : ℝ) : List (Fin n × Fin n) → Setoid (Fin n) → ℝ
  | [], t => excess t
  | d :: D, t => (1 - th) * fixValue th D (t ⊔ joinPair d.1 d.2) + th * fixValue th D (moveTo t d.1 d.2)

/-- `D` is an orientation of `W`. -/
def IsOrientation (W : List (Gate n)) (D : List (Fin n × Fin n)) : Prop :=
  List.Forall₂ (fun e d => d = (e.fst, e.snd) ∨ d = (e.snd, e.fst)) W D

/-- `t` refines `{A, Aᶜ}`, i.e. `A` is a union of parts of `t`. -/
def Saturated (t : Setoid (Fin n)) (A : Finset (Fin n)) : Prop := ∀ x y, t x y → (x ∈ A ↔ y ∈ A)

/-! ## Architectures -/

/-- The gates of a list are pairwise disjoint. -/
def IsMatching (M : List (Gate n)) : Prop :=
  M.Pairwise fun e f => e.fst ≠ f.fst ∧ e.fst ≠ f.snd ∧ e.snd ≠ f.fst ∧ e.snd ≠ f.snd

/-- Brickwork layer of parity `par` on the path `0 - 1 - ⋯ - (n-1)`: the gates `(i, i+1)` with `i ≡ par (mod 2)`. -/
def brickLayer (n par : ℕ) : List (Gate n) :=
  (List.finRange n).filterMap fun i =>
    if h : i.val % 2 = par % 2 ∧ i.val + 1 < n then
      some ⟨i, ⟨i.val + 1, h.2⟩, fun hc => by simpa using congrArg Fin.val hc⟩
    else none

/-- `L` brickwork layers, of parities `0, 1, 0, …`. -/
def brickwork (n L : ℕ) : List (Gate n) := ((List.range L).map (brickLayer n)).flatten

/-- The hypercube layer in direction `k < d` on the sites `Fin (2^d)`: the gates `(x, x xor 2^k)` with bit `k` of `x`
equal to `0`. -/
def hcLayer (d k : ℕ) : List (Gate (2 ^ d)) :=
  if hk : k < d then
    (List.finRange (2 ^ d)).filterMap fun x =>
      if x.val.testBit k = false then
        some ⟨x, ⟨x.val ^^^ 2 ^ k, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) hk)⟩,
          fun hc => by
            have h1 := congrArg Fin.val hc
            simp only at h1
            have h2 : (2 : ℕ) ^ k = 0 := by
              have := congrArg (x.val ^^^ ·) h1
              simpa using this.symm
            exact absurd h2 (by positivity)⟩
      else none
  else []

/-- `L` hypercube layers in cyclic order of directions: layer `l` has direction `k₀ + l` (`up`) or `k₀ - l` (mod `d`). -/
def hcSched (d k₀ : ℕ) (up : Bool) (L : ℕ) : List (Gate (2 ^ d)) :=
  ((List.range L).map fun l => hcLayer d (if up then (k₀ + l) % d else (k₀ + (d - 1) * l) % d)).flatten

/-! ## Theorem 1 -/

/-- **Theorem 1**, strong form: `‖P_S - Π‖²_{L²(π)} ≤ c_n^{m*(S^rev S)}`. -/
def WallL2Strong : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)) (f : Config n → ℝ), 2 ≤ n → 1 < q →
    l2sq q ((schedKernel q S - projPi q).mulVec f) ≤
      epow (cWall n q) (mstar (S.reverse ++ S)) * l2sq q f

/-- **Theorem 1**: `‖P_S - Π‖_{L²(π)} ≤ c_n^{m*(S)}`. -/
def WallL2 : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)) (f : Config n → ℝ), 2 ≤ n → 1 < q →
    l2sq q ((schedKernel q S - projPi q).mulVec f) ≤ epow (cWall n q) (mstar S) ^ 2 * l2sq q f

/-! ## Theorem 2 -/

/-- **Theorem 2(a)**: `m*(S) = m*(S^rev)`. -/
def MstarReverse : Prop := ∀ (n : ℕ) (S : List (Gate n)), 2 ≤ n → mstar S.reverse = mstar S

/-- **Theorem 2(b)**: `m*(S^rev S) = m*(S S^rev) = 2 m*(S)`. -/
def MstarDouble : Prop :=
  ∀ (n : ℕ) (S : List (Gate n)), 2 ≤ n →
    mstar (S.reverse ++ S) = 2 * mstar S ∧ mstar (S ++ S.reverse) = 2 * mstar S

/-- **Theorem 2(c)**: superadditivity. -/
def MstarSuperadd : Prop :=
  ∀ (n : ℕ) (S₁ S₂ : List (Gate n)), mstar S₁ + mstar S₂ ≤ mstar (S₁ ++ S₂)

/-- Superadditivity can be strict: `n = 3`, `S₁ = (01)`, `S₂ = (12)`. -/
def MstarNotAdditive : Prop :=
  ∃ e₁ e₂ : Gate 3, e₁.fst = 0 ∧ e₁.snd = 1 ∧ e₂.fst = 1 ∧ e₂.snd = 2 ∧
    mstar [e₁] = 0 ∧ mstar [e₂] = 0 ∧ mstar [e₁, e₂] = 1

/-! ## Theorem 3 -/

/-- **Theorem 3**: `β^{m*(S)} ≤ ‖P_S - Π‖_{L²(π)}`: every `C` with `‖(P_S - Π) f‖² ≤ C ‖f‖²` has `β^{2m*(S)} ≤ C`. -/
def WallL2Lower : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)) (C : ℝ), 2 ≤ n → 1 < q →
    (∀ f : Config n → ℝ, l2sq q ((schedKernel q S - projPi q).mulVec f) ≤ C * l2sq q f) →
    epow (beta q) (mstar S) ^ 2 ≤ C

/-- **Theorem 3** at `n = 3`: `‖P_S - Π‖ = β^{m*(S)}` exactly. -/
def WallL2Exact3 : Prop :=
  ∀ (q : ℝ) (S : List (Gate 3)), 1 < q →
    (∀ f : Config 3 → ℝ, l2sq q ((schedKernel q S - projPi q).mulVec f) ≤
      epow (beta q) (mstar S) ^ 2 * l2sq q f) ∧
    ∀ C : ℝ, (∀ f : Config 3 → ℝ, l2sq q ((schedKernel q S - projPi q).mulVec f) ≤ C * l2sq q f) →
      epow (beta q) (mstar S) ^ 2 ≤ C

/-! ## Lemma 4 and Corollary 4.1 -/

/-- **Lemma 4**: `E[(1+a)^{|p_end| - 1}] ≤ (1+a)^{J-1} (1+aθ)^{|p|-J}`, `J = |p ∨ B|`. -/
def ExpMoment : Prop :=
  ∀ (n : ℕ) (q a : ℝ) (B : List (Gate n)) (p : Setoid (Fin n)), 1 ≤ n → 1 < q → 0 ≤ a →
    advValue (theta q) (fun t => (1 + a) ^ (nParts t - 1)) B p ≤
      (1 + a) ^ (nParts (joinList B p) - 1) * (1 + a * theta q) ^ (nParts p - nParts (joinList B p))

/-- **Lemma C**: `E[|p_end| - 1] ≤ (J - 1) + θ(|p| - J)`. -/
def LemmaC : Prop :=
  ∀ (n : ℕ) (q : ℝ) (B : List (Gate n)) (p : Setoid (Fin n)), 1 ≤ n → 1 < q →
    advValue (theta q) excess B p ≤
      ((nParts (joinList B p) : ℝ) - 1) + theta q * ((nParts p : ℝ) - nParts (joinList B p))

/-- **Corollary 4.1**: `K ≥ 1` disjoint windows, from singletons: `E[(1+a)^{x_end}] ≤ (1 + aθ^K)^{n-2}`. -/
def WindowMoment : Prop :=
  ∀ (n : ℕ) (q a : ℝ) (L : List (Gate n)) (K : ℕ), 2 ≤ n → 1 < q → 0 ≤ a → 1 ≤ K →
    HasDisjointWindows L K →
    advValue (theta q) (fun t => (1 + a) ^ (nParts t - 1)) L ⊥ ≤ (1 + a * theta q ^ K) ^ (n - 2)

/-- **Corollary 4.1** from any start `p`: `E[(1+a)^{x_end}] ≤ (1 + aθ^K)^{|p|-1}`. -/
def WindowMomentFrom : Prop :=
  ∀ (n : ℕ) (q a : ℝ) (L : List (Gate n)) (K : ℕ) (p : Setoid (Fin n)), 1 ≤ n → 1 < q → 0 ≤ a →
    HasDisjointWindows L K →
    advValue (theta q) (fun t => (1 + a) ^ (nParts t - 1)) L p ≤ (1 + a * theta q ^ K) ^ (nParts p - 1)

/-! ## Theorem 5 and Corollary 5.1 -/

open Classical in
/-- **Theorem 5** (wall union bound): with the part of the site `z` as the distinguished token,
`E[x_end] ≤ ∑_C θ^{m*(W; A_C)}` over the nonempty unions `A_C` of parts of `p` not containing `z`. -/
def WallUnion : Prop :=
  ∀ (n : ℕ) (q : ℝ) (W : List (Gate n)) (p : Setoid (Fin n)) (z : Fin n), 1 < q →
    advValue (theta q) excess W p ≤
      ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ z ∉ A ∧ Saturated p A),
        epow (theta q) (mstarFrom W A)

/-- **Theorem 5**, counting form: `E[x_end] ≤ (2^{|p|-1} - 1) θ^{m*(W)}`. -/
def WallUnionCount : Prop :=
  ∀ (n : ℕ) (q : ℝ) (W : List (Gate n)) (p : Setoid (Fin n)), 1 ≤ n → 1 < q →
    advValue (theta q) excess W p ≤ (2 ^ (nParts p - 1) - 1) * epow (theta q) (mstar W)

/-- **Corollary 5.1** (burn-in, then walls): `E[x_end] ≤ ((1 + θ^K)^{n-2} - 1) θ^{m*(W)}` for the processed list
`L W`, `L` with `K ≥ 1` disjoint windows, from singletons. -/
def BurnIn : Prop :=
  ∀ (n : ℕ) (q : ℝ) (L W : List (Gate n)) (K : ℕ), 2 ≤ n → 1 < q → 1 ≤ K → HasDisjointWindows L K →
    advValue (theta q) excess (L ++ W) ⊥ ≤
      ((1 + theta q ^ K) ^ (n - 2) - 1) * epow (theta q) (mstar W)

/-- **Corollary 5.1**, simplified: if `(n-2) θ^K ≤ 1` the bound is `≤ (e - 1)(n - 2) θ^K θ^{m*(W)}`. -/
def BurnInSimple : Prop :=
  ∀ (n : ℕ) (q : ℝ) (L W : List (Gate n)) (K : ℕ), 2 ≤ n → 1 < q → 1 ≤ K → HasDisjointWindows L K →
    ((n : ℝ) - 2) * theta q ^ K ≤ 1 →
    advValue (theta q) excess (L ++ W) ⊥ ≤
      (Real.exp 1 - 1) * ((n : ℝ) - 2) * theta q ^ K * epow (theta q) (mstar W)

/-- The `δ` of Corollary 5.1: `((1 + θ^K)^{n-2} - 1) θ^{m*(U)}`. -/
def deltaWall (n : ℕ) (q : ℝ) (K : ℕ) (U : List (Gate n)) : ℝ :=
  ((1 + theta q ^ K) ^ (n - 2) - 1) * epow (theta q) (mstar U)

/-- **Corollary 5.1**, theorem form: `S = U V` or `S = V U` (firing order), `V` with `K ≥ 1` disjoint windows,
`δ = ((1 + θ^K)^{n-2} - 1) θ^{m*(U)} < 1`: every same-sector ratio lies in `[1 - δ, 1/(1 - δ)]`. -/
def BurnInRatio : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S U V : List (Gate n)) (K : ℕ), 2 ≤ n → 1 < q → 1 ≤ K →
    (S = U ++ V ∨ S = V ++ U) → HasDisjointWindows V K → deltaWall n q K U < 1 →
    ∀ σ τ : Config n, parity σ = parity τ →
      1 - deltaWall n q K U ≤ schedKernel q S σ τ / sectorWeight q τ ∧
      schedKernel q S σ τ / sectorWeight q τ ≤ 1 / (1 - deltaWall n q K U)

/-! ## Lemmas 5.2, 5.3 and Corollary 5.4 -/

/-- **Lemma 5.2**: layers that are matchings, with every two consecutive layers together connected on all sites,
give `m* ≥ L - 1`. -/
def LayerBound : Prop :=
  ∀ (n : ℕ) (Ms : List (List (Gate n))), (∀ M ∈ Ms, IsMatching M) →
    Ms.IsChain (fun M M' => (gateGraph (M ++ M')).Connected) →
    ((Ms.length - 1 : ℕ) : ℕ∞) ≤ mstar Ms.flatten

/-- 1D brickwork on `n ≥ 3` sites: `m*(L layers) = L - 1`. -/
def BrickworkMstar : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → mstar (brickwork n L) = ((L - 1 : ℕ) : ℕ∞)

/-- **Lemma 5.3**: `L` hypercube layers in cyclic order of directions, `d ≥ 2`: `m* ≥ 2L - 2d + 2`. -/
def HypercubeMstar : Prop :=
  ∀ (d k₀ : ℕ) (up : Bool) (L : ℕ), 2 ≤ d →
    ((2 * L + 2 - 2 * d : ℕ) : ℕ∞) ≤ mstar (hcSched d k₀ up L)

/-- **Corollary 5.4(a)**: 1D brickwork with `P` periods (`2P` layers) on `n ≥ 4` sites, `K` periods of burn-in,
`1 ≤ K < P`: the ratio bounds with `δ = ((1 + θ^K)^{n-2} - 1) θ^{2(P-K) - 1}`. -/
def BrickworkRatio : Prop :=
  ∀ (n : ℕ) (q : ℝ) (P K : ℕ), 4 ≤ n → 1 < q → 1 ≤ K → K < P →
    ((1 + theta q ^ K) ^ (n - 2) - 1) * theta q ^ (2 * (P - K) - 1) < 1 →
    ∀ σ τ : Config n, parity σ = parity τ →
      1 - ((1 + theta q ^ K) ^ (n - 2) - 1) * theta q ^ (2 * (P - K) - 1) ≤
        schedKernel q (brickwork n (2 * P)) σ τ / sectorWeight q τ ∧
      schedKernel q (brickwork n (2 * P)) σ τ / sectorWeight q τ ≤
        1 / (1 - ((1 + theta q ^ K) ^ (n - 2) - 1) * theta q ^ (2 * (P - K) - 1))

/-- **Corollary 5.4(b)**: `N` hypercube layers in cyclic order, `K` sweeps of burn-in (`dK ≤ N`), `L = N - dK`:
the ratio bounds with `δ = ((1 + θ^K)^{2^d - 2} - 1) θ^{max(0, 2L - 2d + 2)}`. -/
def HypercubeRatio : Prop :=
  ∀ (d k₀ : ℕ) (up : Bool) (N K : ℕ) (q : ℝ), 2 ≤ d → 1 < q → 1 ≤ K → d * K ≤ N →
    ((1 + theta q ^ K) ^ (2 ^ d - 2) - 1) * theta q ^ (2 * (N - d * K) + 2 - 2 * d) < 1 →
    ∀ σ τ : Config (2 ^ d), parity σ = parity τ →
      1 - ((1 + theta q ^ K) ^ (2 ^ d - 2) - 1) * theta q ^ (2 * (N - d * K) + 2 - 2 * d) ≤
        schedKernel q (hcSched d k₀ up N) σ τ / sectorWeight q τ ∧
      schedKernel q (hcSched d k₀ up N) σ τ / sectorWeight q τ ≤
        1 / (1 - ((1 + theta q ^ K) ^ (2 ^ d - 2) - 1) * theta q ^ (2 * (N - d * K) + 2 - 2 * d))

/-! ## Theorem 6 -/

/-- The diagonal excess `P_S(σ, σ)/π_s(σ) - 1`. -/
def diagExcess (q : ℝ) (S : List (Gate n)) (σ : Config n) : ℝ :=
  schedKernel q S σ σ / sectorWeight q σ - 1

/-- **Theorem 6** (smoothing factorization): for `S = S₁ S₂ S₃` and `‖P_{S₂} - Π‖ ≤ C`,
`|P_S(σ,τ)/π_s(τ) - 1| ≤ √a(σ) · C · √b(τ)`, with `a`, `b` the diagonal excesses of `S₁ S₁^rev` and `S₃^rev S₃`,
which are `≥ 0`. -/
def Smoothing : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S₁ S₂ S₃ : List (Gate n)) (C : ℝ), 1 < q → 0 ≤ C →
    (∀ f : Config n → ℝ, l2sq q ((schedKernel q S₂ - projPi q).mulVec f) ≤ C ^ 2 * l2sq q f) →
    ∀ σ τ : Config n, parity σ = parity τ →
      0 ≤ diagExcess q (S₁ ++ S₁.reverse) σ ∧ 0 ≤ diagExcess q (S₃.reverse ++ S₃) τ ∧
      |schedKernel q (S₁ ++ S₂ ++ S₃) σ τ / sectorWeight q τ - 1| ≤
        Real.sqrt (diagExcess q (S₁ ++ S₁.reverse) σ) * C * Real.sqrt (diagExcess q (S₃.reverse ++ S₃) τ)

/-- **Theorem 6** (hybrid theorem): `S₁`, `S₃` with `k₁, k₃ ≥ 1` disjoint windows and
`δᵢ = (n-2) θ^{2kᵢ} < 1` give `ε(S₁ S₂ S₃) ≤ √(δ₁δ₃/((1-δ₁)(1-δ₃))) c_n^{m*(S₂)}`. -/
def Hybrid : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S₁ S₂ S₃ : List (Gate n)) (k₁ k₃ : ℕ), 2 ≤ n → 1 < q → 1 ≤ k₁ → 1 ≤ k₃ →
    HasDisjointWindows S₁ k₁ → HasDisjointWindows S₃ k₃ →
    delta n q (2 * k₁) < 1 → delta n q (2 * k₃) < 1 →
    relError q (S₁ ++ S₂ ++ S₃) ≤
      Real.sqrt (delta n q (2 * k₁) * delta n q (2 * k₃) /
        ((1 - delta n q (2 * k₁)) * (1 - delta n q (2 * k₃)))) * epow (cWall n q) (mstar S₂)

/-! ## Proposition 7 -/

/-- Fixed directions are one strategy of the adversary. -/
def FixLeAdv : Prop :=
  ∀ (n : ℕ) (q : ℝ) (W : List (Gate n)) (D : List (Fin n × Fin n)) (p : Setoid (Fin n)), 1 < q →
    IsOrientation W D → fixValue (theta q) D p ≤ advValue (theta q) excess W p

/-- **Proposition 7**: if `p` refines `{A, Aᶜ}`, some fixed directions give `E[x_end] ≥ θ^{m*(W; A)}`. -/
def WallLowerFix : Prop :=
  ∀ (n : ℕ) (q : ℝ) (W : List (Gate n)) (A : Finset (Fin n)) (p : Setoid (Fin n)), 1 ≤ n → 1 < q →
    Saturated p A → ∃ D, IsOrientation W D ∧ epow (theta q) (mstarFrom W A) ≤ fixValue (theta q) D p

/-- **Proposition 7**: `δ(S) ≥ θ^{m*(S)}`, where `δ(S)` is the largest `fixValue θ D ⊥` over the orientations `D`
of `S^rev` (the process of the log-depth proof). -/
def WallLowerDelta : Prop :=
  ∀ (n : ℕ) (q : ℝ) (S : List (Gate n)), 2 ≤ n → 1 < q →
    ∃ D, IsOrientation S.reverse D ∧ epow (theta q) (mstar S) ≤ fixValue (theta q) D ⊥

end BlockEquilibration
