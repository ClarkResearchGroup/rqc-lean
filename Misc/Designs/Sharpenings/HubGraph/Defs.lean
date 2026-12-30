import Misc.Designs.Sharpenings.HubGraph.Statement
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCoverCount
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinalRestrict

/-!
# Random edges of a hub graph: definitions and intermediate statements

The proof of `StrongDesignHubGraph` is split into statements about random edges with a law `w` that depends only on the
blocks of the two sites (`GoodWeight`). The class of these laws is closed under leaving out a small part of every block.

Fix the set `Z` of the sites without a gate. The circuit is the identity on `Z`, and on the other `N` sites it is given by a
list of random edges conditioned to touch every site. This conditional law is a policy (`IsPolicy`): the law of the next gate
depends on the number of gates to come and on the set `U` of the sites still to be touched, and is close to `w`.

## Main definitions

* `siteRate`, `rateTo`, `cell`, `IsHubCell`, `GoodWeight`: the laws of the edges.
* `restrictW w s`: the law `w`, conditioned on the edges inside the sites `s`.
* `IsPolicy`, `polMean`: policies, and means over the lists of gates drawn from a policy.
* `Window`: in every block, at most a fraction `1/q² + ε₁` of the sites is outside the support.
* `noiseSet`: the gates that share no site with another gate of the list and have an end in a given support.
* `wMean`, `roughW`: the mean over a random edge with law `w`, and with a law close to `w`.
* `circAccQ`, `embAccQ`, `offAccQ`, `haarAccQ`: acceptance probabilities for arbitrary types of the two queries.

## Intermediate statements

Policy: `CoverPolicy`. Opposite directions: `SmoothList`, `NoiseEnough`, `UntouchedDecay`, `HubReach`, `WindowFill`,
`WindowKeep`, `DiscEarly`, `DiscLate`, `SuppCover`. Same direction: `LabelRough`, `LabelCover`. Untouched sites: `HideSame`,
`HideOne`, `HideMany`, `UntouchedSmall`, `UntouchedLaw`. Reduction: `ListRestrictionW`, `RestrictSame`, `RestrictOpposite`.
Graph: `HubWeight`. Assembly: `HubDesign`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-! ## Laws of the edges -/

/-- The sites of the block `b`. -/
def cell (blk : Fin N → Fin m) (b : Fin m) : Finset (Fin N) := univ.filter fun x => blk x = b

/-- The probability that the edge has the end `x`. -/
def siteRate (w : Edge N → ℝ) (x : Fin N) : ℝ := ∑ e, if Ends x e then w e else 0

/-- The probability that the edge has the end `x` and its other end in `A`. -/
def rateTo (w : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) : ℝ :=
  ∑ e : Edge N, if (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) then w e else 0

/-- The block `a` is a hub: its sites are hit from inside the block with probability at least `L/N`, and at least once in
three hits. -/
def IsHubCell (L : ℝ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (a : Fin m) : Prop :=
  ∀ x, blk x = a → L / N ≤ rateTo w x (cell blk a) ∧ siteRate w x ≤ 3 * rateTo w x (cell blk a)

/-- `w` is a probability on the edges that depends only on the blocks of the two ends. Every block has at least `c N` sites,
every edge has probability zero or between `c/N²` and `C/N²`, every site is hit with probability at least `(1 - ε₀) 2/N`, the
graph of the blocks is connected, and one block is a hub. -/
structure GoodWeight (c C ε₀ L : ℝ) (blk : Fin N → Fin m) (w : Edge N → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  sum_one : ∑ e, w e = 1
  blocks : ∀ e e' : Edge N, blk e.1.1 = blk e'.1.1 → blk e.1.2 = blk e'.1.2 → w e = w e'
  symm : ∀ e e' : Edge N, e'.1.1 = e.1.2 → e'.1.2 = e.1.1 → w e' = w e
  card_ge : ∀ b, c * N ≤ (cell blk b).card
  le : ∀ e, w e ≤ C / (N : ℝ) ^ 2
  ge : ∀ e, w e = 0 ∨ c / (N : ℝ) ^ 2 ≤ w e
  rate_ge : ∀ x, (1 - ε₀) * (2 / N) ≤ siteRate w x
  conn : ∀ A : Finset (Fin m), A.Nonempty → A ≠ univ → ∃ e : Edge N, blk e.1.1 ∈ A ∧ blk e.1.2 ∉ A ∧ w e ≠ 0
  hub : ∃ a, IsHubCell L blk w a

/-- The probability that the edge has both ends in the sites `s`. -/
def massIn (w : Edge n → ℝ) (s : Fin N ↪ Fin n) : ℝ := ∑ e : Edge N, w (mapEdge s e)

/-- The law `w`, conditioned on the edges with both ends in the sites `s`. -/
def restrictW (w : Edge n → ℝ) (s : Fin N ↪ Fin n) (e : Edge N) : ℝ := w (mapEdge s e) / massIn w s

/-! ## Covering probabilities and policies -/

/-- The probability that `t` random edges with law `w` touch every site of `U`. -/
def covW (w : Edge N → ℝ) : ℕ → Finset (Fin N) → ℝ
  | 0, U => covInd U
  | t + 1, U => ∑ e, w e * covW w t (del U e)

/-- A policy gives the next gate a law that depends on the number `t` of the gates after it and on the set `U` of the sites
still to be touched. -/
abbrev Policy (N : ℕ) := ℕ → Finset (Fin N) → Edge N → ℝ

/-- The mean of `f` over the lists of `k` gates drawn from the policy `v`, the first gate first, when `s` gates follow and the
sites of `U` are still to be touched. The total mass may be smaller than one. -/
def polMean (v : Policy N) (s : ℕ) : ℕ → Finset (Fin N) → (List (Edge N) → ℝ) → ℝ
  | 0, _, f => f []
  | k + 1, U, f => ∑ e, v (s + k) U e * polMean v s k (del U e) fun S => f (e :: S)

/-- The policy `v` is close to the law `w`. It stops (mass zero) when more than `ε (t + 1)` sites are still to be touched.
Otherwise every edge has at least the probability `(1 - ε) w e`, and an edge has a larger probability than `w e` only if it
touches a site of `U`. The bounds are those of the law conditioned to touch every site. -/
structure IsPolicy (ε : ℝ) (w : Edge N → ℝ) (v : Policy N) : Prop where
  nonneg : ∀ t U e, 0 ≤ v t U e
  sum_le : ∀ t U, ∑ e, v t U e ≤ 1
  stop : ∀ (t : ℕ) (U : Finset (Fin N)) e, ε * (t + 1) < U.card → v t U e = 0
  lower : ∀ (t : ℕ) (U : Finset (Fin N)) e, (U.card : ℝ) ≤ ε * (t + 1) → (1 - ε) * w e ≤ v t U e
  upper_zero : ∀ t U e, e.1.1 ∉ U → e.1.2 ∉ U → v t U e ≤ w e
  upper_one : ∀ (t : ℕ) U e, 1 ≤ t → e.1.1 ∉ U ∨ e.1.2 ∉ U → v t U e ≤ w e * (1 + 2 * N / t)
  upper_two : ∀ (t : ℕ) U e, 1 ≤ t → v t U e ≤ w e * (1 + 2 * N / t) ^ 2
  ratio : ∀ t U, ∃ ρ : Fin N → ℝ, ∀ u ∈ U, ∀ e : Edge N, Ends u e → (∀ k ∈ U, Ends k e → k = u) → v t U e = ρ u * w e
  hazard : ∀ (t : ℕ) (U : Finset (Fin N)), (U.card : ℝ) ≤ ε * (t + 1) → ∀ u ∈ U, 1 / ((t : ℝ) + 1) ≤ siteRate (v t U) u

/-- The policy of the lists of random edges with law `w`, conditioned to touch every site, and stopped when more than
`ε (t + 1)` sites are still to be touched. -/
def tiltPolicy (ε : ℝ) (w : Edge N → ℝ) : Policy N := fun t U e =>
  if (U.card : ℝ) ≤ ε * (t + 1) then w e * covW w t (del U e) / covW w (t + 1) U else 0

/-- **The conditional law is a policy.** For `T ≥ (1/4) N log N` the lists that touch every site but are stopped have at most
the fraction `δ` of the mass. -/
def CoverPolicy : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 4 → 0 < δ → ∃ N₀ : ℕ, ∀ (N T : ℕ) (w : Edge N → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1), N₀ ≤ N → (∀ x, 1 / (N : ℝ) ≤ siteRate w x) → 1 / 4 * (N * Real.log N) ≤ T →
    IsPolicy ε w (tiltPolicy ε w) ∧ coverMass (randomEdges w h0 h1 T) = covW w T univ ∧ 0 < covW w T univ ∧
      (∀ f : List (Edge N) → ℝ, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * f S) =
        covW w T univ * polMean (tiltPolicy ε w) 0 T univ f) ∧
      1 - δ ≤ polMean (tiltPolicy ε w) 0 T univ fun _ => 1

/-! ## Opposite directions: the support chain

The support chain of a list `S` is `suppEx q S.reverse`: there the first gate of `S` acts first. -/

/-- In every block at most the fraction `1/q² + ε₁` of the sites is outside `B`. -/
def Window (q : ℕ) (ε₁ : ℝ) (blk : Fin N → Fin m) (B : Finset (Fin N)) : Prop :=
  ∀ b, ((cell blk b \ B).card : ℝ) ≤ (1 / (q : ℝ) ^ 2 + ε₁) * (cell blk b).card

open Classical in
/-- The positions in `S` of the gates that share no site with another gate of `S`, have their first end in `β`, and have an end
in `A`. -/
def noiseSet (S : List (Edge N)) (A β : Finset (Fin N)) : Finset (Fin S.length) :=
  univ.filter fun i => (∀ j, j ≠ i → ¬ Ends (S.get i).1.1 (S.get j) ∧ ¬ Ends (S.get i).1.2 (S.get j)) ∧
    (S.get i).1.1 ∈ β ∧ ((S.get i).1.1 ∈ A ∨ (S.get i).1.2 ∈ A)

/-- **Few differences are invisible.** `g` depends only on the number of sites in each block. The supports started from
`A ⊆ A'` are compared at the end of a fixed list `S`. In the block `i` the outcomes of the gates of `noiseSet` hide a difference
of one site up to an error of order `1/√(number of these gates)`. -/
def SmoothList : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (b : Fin N → Fin M) (g : Finset (Fin N) → ℝ),
    (∀ A, 0 ≤ g A ∧ g A ≤ 1) →
    (∀ A A' : Finset (Fin N), (∀ i, (A ∩ cell b i).card = (A' ∩ cell b i).card) → g A = g A') →
    ∀ (S : List (Edge N)) (A A' : Finset (Fin N)), A ⊆ A' →
      |suppEx q S (fun φ => g (φ A)) - suppEx q S fun φ => g (φ A')| ≤
        suppEx q S fun φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
          √((noiseSet S A (cell b i)).card + 1))

open Classical in
/-- **Enough isolated gates at the end.** Among the last `J ≈ θ N` gates there are, with probability at least `1 - δ`, at least
`c' |β|` gates of `noiseSet`, for every large set `β` inside a block that is mostly touched already. -/
def NoiseEnough : Prop :=
  ∀ (m : ℕ) (c C δ : ℝ), 0 < c → 0 < δ → ∃ θ c' ε' : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < c' ∧ 0 < ε' ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N →
      GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v → ∀ (U A β : Finset (Fin N)) (b : Fin m), β ⊆ cell blk b →
      N₀ ≤ β.card → 2 * (β ∩ U).card ≤ β.card → (∀ b', (cell blk b').card ≤ 2 * (A ∩ cell blk b').card) →
      polMean v 0 ⌈θ * N⌉₊ U (fun S => if ((noiseSet S A β).card : ℝ) < c' * β.card then 1 else 0) ≤ δ

/-- **The number of untouched sites decays.** -/
def UntouchedDecay : Prop :=
  ∀ (N m : ℕ) (c C ε : ℝ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), 0 < ε → ε ≤ 1 / 4 → 1 ≤ N →
    GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v → ∀ (s k : ℕ) (U β : Finset (Fin N)),
    polMean v s k U (fun S => ((Cover.rest U S ∩ β).card : ℝ)) ≤ β.card * Real.exp (-(k / N))

open Classical in
/-- **From one site to the hub.** After `η N log N` gates the support contains a fraction `θ` of the hub, from every nonempty
start. The strength `L` of the hub depends on `q` and `η` only. -/
def HubReach : Prop :=
  ∀ (q : ℕ) (η : ℝ), 2 ≤ q → 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ) (c C δ : ℝ), 0 < c → 0 < δ →
    ∃ θ ε' s₀ : ℝ, 0 < θ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m)
      (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) L blk w → IsPolicy ε w v →
      ∀ a, IsHubCell L blk w a → ∀ s k : ℕ, s₀ * N ≤ s → η * (N * Real.log N) ≤ k →
      ∀ U B : Finset (Fin N), B.Nonempty →
        polMean v s k U (fun S => suppEx q S.reverse fun φ =>
          if ((φ B ∩ cell blk a).card : ℝ) < θ * (cell blk a).card then 1 else 0) ≤ δ

open Classical in
/-- **From the hub to every block.** If the support contains a fraction `θ` of the hub, it is in the window after `⌈k₁ N⌉`
gates. The number `s` of later gates is arbitrary, because a policy is within total variation distance `ε` of `w`. -/
def WindowFill : Prop :=
  ∀ (q m : ℕ) (c C L θ ε₁ δ : ℝ), 2 ≤ q → 0 < c → 0 < L → 0 < θ → 0 < ε₁ → 0 < δ → ∃ k₁ ε' : ℝ, 0 < k₁ ∧ 0 < ε' ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N →
      GoodWeight c C (1 / 4) L blk w → IsPolicy ε w v → ∀ a, IsHubCell L blk w a →
      ∀ (s : ℕ) (U B : Finset (Fin N)), θ * (cell blk a).card ≤ (B ∩ cell blk a).card →
        polMean v s ⌈k₁ * N⌉₊ U (fun S => suppEx q S.reverse fun φ => if Window q ε₁ blk (φ B) then 0 else 1) ≤ δ

open Classical in
/-- **The window is kept.** A support in the window `ε₁` is in the window `2 ε₁` after at most `N²` gates, up to an
exponentially small probability. The number `s` of later gates is arbitrary. -/
def WindowKeep : Prop :=
  ∀ (q m : ℕ) (c C ε₁ : ℝ), 2 ≤ q → 0 < c → 0 < ε₁ → ε₁ ≤ 1 / 10 → ∃ c₂ ε' : ℝ, 0 < c₂ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' →
    ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N →
      GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v → ∀ s k : ℕ, k ≤ N ^ 2 →
      ∀ U B : Finset (Fin N), Window q ε₁ blk B →
        polMean v s k U (fun S => suppEx q S.reverse fun φ => if Window q (2 * ε₁) blk (φ B) then 0 else 1) ≤
          Real.exp (-(c₂ * N))

/-- **Two supports approach each other at the sharp rate**, while at least `s₀ N` gates remain: the probability that the site
`x` is in one but not in the other decays like `exp (-2γ k/N)` with `γ = (q² - 1)/(q² + 1)`. -/
def DiscEarly : Prop :=
  ∀ (q : ℕ) (ζ : ℝ), 2 ≤ q → 0 < ζ → ∃ ε₀ ε₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < ε₁ ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c →
    ∃ K c₂ ε' s₀ : ℝ, 0 < c₂ ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m)
      (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C ε₀ 0 blk w → IsPolicy ε w v →
      ∀ s k : ℕ, s₀ * N ≤ s → k ≤ N ^ 2 → ∀ U B B' : Finset (Fin N), B ⊆ B' → Window q ε₁ blk B → ∀ x,
        polMean v s k U (fun S => suppEx q S.reverse fun φ => if x ∈ φ B' \ φ B then 1 else 0) ≤
          K * (Real.exp (-((1 - ζ) * (2 * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1))) * k / N)) + Real.exp (-(c₂ * N)))

/-- **The last gates.** During the last `k` gates, `s₀ N ≤ k ≤ (s₀ + 1) N`, the differences grow at most by a
constant factor, although the sites that are still untouched are hit at a high rate. -/
def DiscLate : Prop :=
  ∀ (q m : ℕ) (c C s₀ : ℝ), 2 ≤ q → 0 < c → 0 < s₀ → ∃ K ε' : ℝ, 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' →
    ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N →
      GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v → ∀ k : ℕ, s₀ * N ≤ k → (k : ℝ) ≤ (s₀ + 1) * N →
      ∀ U B B' : Finset (Fin N), B ⊆ B' → ∀ x,
        polMean v 0 k U (fun S => suppEx q S.reverse fun φ => if x ∈ φ B' \ φ B then 1 else 0) ≤
          K * ((if x ∈ B' \ B then 1 else 0) + ((B' \ B).card : ℝ) / N)

/-- **Opposite directions, on a covering list.** `T` random edges, conditioned to touch every site, bring the support chain
close to its limit from every nonempty start. -/
def SuppCover : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → ∃ ε₀ L : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < L ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c →
    ∃ N₀ : ℕ, ∀ (N T : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1), N₀ ≤ N →
      GoodWeight c C ε₀ L blk w → pairCount q η N ≤ T → ∀ (hc : 0 < coverMass (randomEdges w h0 h1 T)) (Q : Query)
      (g : Finset (Fin N) → ℝ), (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin N), V.Nonempty → W.Nonempty →
        |((condCover (randomEdges w h0 h1 T) hc).orient Q).mean (fun S => suppEx q S fun φ => g (φ V)) -
          ((condCover (randomEdges w h0 h1 T) hc).orient Q).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ δ

/-! ## The same direction: the label chain -/

/-- The mean of `G` after one gate on a random edge with law `w`. -/
def wMean (w : Edge N → ℝ) (q : ℝ) (G : SLab N → ℝ) (X : SLab N) : ℝ := ∑ e, w e * gateMean q G e X

/-- The mean of `G` after one gate, on a random edge with law `w` with probability `1 - ε`, and on the worst edge with
probability `ε`. -/
def roughW (w : Edge N → ℝ) (q ε : ℝ) (G : SLab N → ℝ) (X : SLab N) : ℝ :=
  (1 - ε) * wMean w q G X + ε * ⨆ e : Edge N, gateMean q G e X

/-- **The rate of the label chain**: `RoughRate` for the laws `w` of `GoodWeight`. -/
def LabelRough : Prop :=
  ∀ q η δ : ℝ, 2 ≤ q → 0 < η → 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 5 ∧ ∃ N₀ : ℕ, ∀ (N T : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ), N₀ ≤ N →
      GoodWeight c C ε₀ 0 blk w → pairCount q η N ≤ T →
      ∀ X : SLab N, (roughW w q ε)^[2 * T] (powParts q 15) X ≤ (1 + δ) * X.h q

/-- **The same direction, on a covering list**: `CoverTV` for the laws `w` of `GoodWeight`. -/
def LabelCover : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c →
    ∃ N₀ : ℕ, ∀ (N T : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1), N₀ ≤ N →
      GoodWeight c C ε₀ 0 blk w → pairCount q η N ≤ T → ∀ (hc : 0 < coverMass (randomEdges w h0 h1 T)) (σ : Config N),
        ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges w h0 h1 T) hc) σ τ) 0 ≤ δ ∧
        ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges w h0 h1 T) hc).rev σ τ) 0 ≤ δ

/-! ## Acceptance probabilities and the reduction to the touched sites -/

section Accept

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The acceptance probability of the queries `Q₁, Q₂` to the circuit with the gates `S`. -/
def circAccQ (Q₁ Q₂ : Query) (x : Experiment n q α) (S : List (Edge n)) : ℝ :=
  ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂gateMeasure q S.length

/-- The acceptance probability of the queries `Q₁, Q₂` to a Haar unitary on the sites `s`, the identity on the other sites. -/
def embAccQ (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) : ℝ :=
  ∫ U : UG (Reg N q), accept Q₁ Q₂ x (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) ∂haar (Reg N q)

/-- The acceptance probability for a unitary that is the identity on `Z` and Haar on the other sites. -/
def offAccQ (Q₁ Q₂ : Query) (x : Experiment n q α) (Z : Finset (Fin n)) : ℝ := embAccQ Q₁ Q₂ x (siteOf Z)

/-- The acceptance probability of the queries `Q₁, Q₂` to a Haar unitary. -/
def haarAccQ (Q₁ Q₂ : Query) (x : Experiment n q α) : ℝ :=
  ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

end Accept

/-- **The untouched set**: `ListRestriction` for every law `w` of the edges. -/
def ListRestrictionW : Prop :=
  ∀ (n N T : ℕ) (s : Fin N ↪ Fin n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (h0' : ∀ e, 0 ≤ restrictW w s e) (h1' : ∑ e, restrictW w s e = 1), 0 < massIn w s → ∀ f : List (Edge n) → ℝ,
    (randomEdges w h0 h1 T).mean (fun S => if untouched S = (univ.map s)ᶜ then f S else 0) =
      massIn w s ^ T * (randomEdges (restrictW w s) h0' h1' T).mean fun S =>
        if untouched S = ∅ then f (S.map (mapEdge s)) else 0

/-- **Reduction to the label chain**: `RestrictedAdvantage` for all pairs of queries in the same direction. -/
def RestrictSame : Prop :=
  ∀ (n q N : ℕ) (s : Fin N ↪ Fin n) (Q₁ Q₂ : Query), 2 ≤ q → 2 ≤ N → Q₁.forward = Q₂.forward →
    ∀ (X : RandomSchedule N) (δ : ℝ), X.mean (fun S => if untouched S = ∅ then 0 else 1) = 0 →
    (∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X σ τ) 0 ≤ δ) →
    (∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X.rev σ τ) 0 ≤ δ) →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |X.mean (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge s))) - embAccQ Q₁ Q₂ x s| ≤ δ

/-- **Reduction to the averaged support chain**, for queries in opposite directions, with the untouched sites in the memory of
the experiment. -/
def RestrictOpposite : Prop :=
  ∀ (n q N : ℕ) (s : Fin N ↪ Fin n) (Q₁ Q₂ : Query), 2 ≤ q → 2 ≤ N → Q₁.forward ≠ Q₂.forward →
    ∀ (X : RandomSchedule N) (δ : ℝ), X.mean (fun S => if untouched S = ∅ then 0 else 1) = 0 →
    (∀ g : Finset (Fin N) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin N), V.Nonempty → W.Nonempty →
      |(X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) -
        (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ δ) →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |X.mean (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge s))) - embAccQ Q₁ Q₂ x s| ≤ δ

/-! ## The untouched sites are hidden -/

/-- **The identity on a small random set is hidden from two queries in the same direction**: `IdentityHiding` for all pairs of
queries in the same direction. -/
def HideSame : Prop :=
  ∀ (n q : ℕ) (Q₁ Q₂ : Query), 2 ≤ q → 4 ≤ n → Q₁.forward = Q₂.forward → ∀ (ι : Type) [Fintype ι] (p : ι → ℝ)
    (Z : ι → Finset (Fin n)), (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 → (∀ i, 4 * (Z i).card ≤ n) → ∀ V : ℝ,
    ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |∑ i, p i * (offAccQ Q₁ Q₂ x (Z i) - haarAccQ Q₁ Q₂ x)| ≤
        2 * ((q : ℝ)⁻¹) ^ (n / 2) + √(2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2))

/-- **The identity at one random site is hidden from two queries in opposite directions.** -/
def HideOne : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
    ∀ β : Finset (Fin n), β.Nonempty → ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |(∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card - haarAccQ Q₁ Q₂ x| ≤ K / √(β.card : ℝ)

/-- **The identity on a random set is hidden from two queries in opposite directions**, if the probability of the set depends
only on the number of its sites in each block and the set has much fewer than `√n` sites. -/
def HideMany : Prop :=
  ∀ (q m : ℕ) (c δ : ℝ), 2 ≤ q → 0 < c → 0 < δ → ∃ ν : ℝ, 0 < ν ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (blk : Fin n → Fin m)
    (Q₁ Q₂ : Query) (p : Finset (Fin n) → ℝ), n₀ ≤ n → (∀ b, c * n ≤ (cell blk b).card) → Q₁.forward ≠ Q₂.forward →
    (∀ Z, 0 ≤ p Z) → ∑ Z, p Z ≤ 1 →
    (∀ Z Z' : Finset (Fin n), (∀ b, (Z ∩ cell blk b).card = (Z' ∩ cell blk b).card) → p Z = p Z') →
    (∀ Z, p Z ≠ 0 → (Z.card : ℝ) ≤ ν * √(n : ℝ)) →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |∑ Z, p Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤ δ

/-- **Moments of the untouched set** at `(1 + η) (1/4) n log n` gates or more. The constant `ε₀` depends on `η` only, so that
`δ` may be chosen after the constants of the graph. -/
def UntouchedSmall : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ (m : ℕ) (c C Q δ : ℝ), 0 < c → 1 ≤ Q → 0 < δ →
    ∃ n₀ : ℕ, ∀ (n T : ℕ) (blk : Fin n → Fin m) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1), n₀ ≤ n →
      GoodWeight c C ε₀ 0 blk w → (1 + η) * (1 / 4 * (n * Real.log n)) ≤ T →
      (randomEdges w h0 h1 T).mean (fun S => ((untouched S).card : ℝ)) ≤ δ * √(n : ℝ) ∧
      (randomEdges w h0 h1 T).mean (fun S => (randomEdges w h0 h1 T).mean fun S' =>
        Q ^ (untouched S ∩ untouched S').card) ≤ 1 + δ

/-- **The law of the untouched set** depends only on the number of its sites in each block. -/
def UntouchedLaw : Prop :=
  ∀ (n m T : ℕ) (blk : Fin n → Fin m) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1),
    (∀ e e' : Edge n, blk e.1.1 = blk e'.1.1 → blk e.1.2 = blk e'.1.2 → w e = w e') → ∀ Z Z' : Finset (Fin n),
    (∀ b, (Z ∩ cell blk b).card = (Z' ∩ cell blk b).card) →
    (randomEdges w h0 h1 T).mean (fun S => if untouched S = Z then 1 else 0) =
      (randomEdges w h0 h1 T).mean fun S => if untouched S = Z' then 1 else 0

/-! ## The graph and the assembly -/

/-- `G` is a hub graph with a hub of at most `κ n` sites, and the uniform law on its edges is a `GoodWeight` with the constants
`(c, C, ε₀, L)`, also after a fraction `δ₀` of the sites of every block is left out. -/
def IsRobust (κ ε₀ L : ℝ) (m : ℕ) (c C δ₀ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hub : Finset (Fin n))
    (blk : Fin n → Fin m) : Prop :=
  IsHubGraph G hub ∧ (hub.card : ℝ) ≤ κ * n ∧ (∀ b, c * n ≤ (cell blk b).card) ∧ ∀ (N : ℕ) (s : Fin N ↪ Fin n),
    (∀ b, ((cell blk b \ univ.map s).card : ℝ) ≤ δ₀ * (cell blk b).card) →
      0 < massIn (reW G) s ∧ GoodWeight c C ε₀ L (fun i => blk (s i)) (restrictW (reW G) s)

/-- **Hub graphs exist** for every small hub, every `ε₀ > 0` and every strength `L` of the hub. -/
def HubWeight : Prop :=
  ∀ κ ε₀ L : ℝ, 0 < κ → 0 < ε₀ → 0 < L → ∃ (m : ℕ) (c C δ₀ : ℝ), 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (hub : Finset (Fin n)) (blk : Fin n → Fin m),
      IsRobust κ ε₀ L m c C δ₀ G hub blk

open ApproxDesign (IsStrongDesign scheduleLaw) in
/-- **The design property** of the graphs of `HubWeight`, for given `q, η, ε`. -/
def HubDesign : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧ ∀ (m : ℕ) (c C δ₀ κ ε₀' L' : ℝ),
    0 < c → 0 < δ₀ → δ₀ ≤ 1 / 4 → ε₀' ≤ ε₀ → L ≤ L' → ∃ n₀ : ℕ, ∀ (n T : ℕ) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (hub : Finset (Fin n)) (blk : Fin n → Fin m) (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
      n₀ ≤ n → IsRobust κ ε₀' L' m c C δ₀ G hub blk → pairCount q η n ≤ T →
        IsStrongDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 ε

end StrongDesign.HubGraph

end
