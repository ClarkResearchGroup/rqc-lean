# Theorem V: blocks in general

Excerpt (Sections 4, 4b, 4c) of the unified Lyapunov-bound note (Sections 1–3 and 5–6 not included here; Section 1–2
notation is that of `unified.md`: `λ, γ, m₀, c, k_o, M_o, D_o, Ω_o, P_o, F, (F1)–(F3), Lemma A`). Every step was checked
exhaustively on small cases (Section 6 of the full note, in `Notes/second_moments_collected_proofs.md`).

Proved in Lean, in the form of Section 4c: Theorem V for fixed blocks (`TheoremV`,
`Misc/Designs/StrongDesign/TheoremVStatement.lean`), and the averaged form for independent, identically distributed
blocks from a finite family with no gates between them (`TheoremVAvg`,
`Designs/TwoCopies/WeightFunction/WeightRandomBlocksStatement.lean`; `RandomMatchings`, in the first file, is the case of
random perfect matchings). Both use `wallWt`, the smaller value over the two orientations of a block, in place of w_o(W, A). The
numbers for the five architectures in Section 4b have not been checked independently.

Theorem 3c, Lemma M and the star counterexample ("Section 6" of `strong_additive.md`), cited below, are not in this folder.
They are in `Notes/second_moments_collected_proofs.md`.

## 4. Fixed schedules: windows on a bounded-growth graph

**Theorem W.** Let G be connected with maximum degree Δ, and let S consist of gates on edges of G and contain R
disjoint consecutive blocks, each containing every edge of G at least once. Then for every λ in [1, q²),
α(S) ≤ Ω_max² λ^{diam} (1 − ρ)^R, ρ := c (m₀ + 1)/(4 λ Δ Ω_max² (m₀ + Ω_max)). So α(S) ≤ η once
R ≥ (diam log λ + 2 log Ω_max + log(1/η))/ρ. Compared with Theorem 4: no upper bound on how often an edge fires in a
window, extra gates on edges of G allowed anywhere, no ignition and no epochs, and the same range (growth below q²).
At q = 2 on a binary tree, λ = 3: ρ = 1.2e-4 (the proof of Theorem 4 carried an ignition probability of about
1e-137).

*Proof.* Let V₀ be the state at the start of a block, not absorbed, and o a minimising centre (M_o(V₀) ≥ 1). By
Lemma A and m₀ + M ≤ m₀ + Ω_o, with the sum over the conflicts of the block,
E P_o(V_end) ≤ P_o(V₀) − a_o c (m₀ + Ω_o)^{-2} E[Σ_conflicts k_o(outer endpoint)].
Charging, as in Lemma 3: let Mt be a matching of edges of G that have exactly one endpoint in V₀. At its first firing
an edge e of Mt is a conflict, or its endpoints already agree, so an earlier conflict of the block involved an
endpoint of e. The outer endpoint of that conflict has weight ≥ k_min(e)/λ (k_min = smaller endpoint weight), and each
conflict is charged by at most two edges of Mt. So on every path Σ_conflicts k_o(outer endpoint) ≥
(1/(2λ)) Σ_{e ∈ Mt} k_min(e). Matching, as in Lemma B(b): tops with the same parent number at most Δ and have equal
weight, so one top per parent gives a matching of weight ≥ D'/(Δ Ω_max); likewise one entry per parent gives a
matching of weight ≥ M_o(V₀)/(Δ Ω_max). If o ∈ V₀ use the first (D' = D). If not, use the heavier of the two, of
weight ≥ (D' + M)/(2 Δ Ω_max), and D ≤ D' + Ω_o, M ≥ 1. In both cases
E F(V_end) ≤ E P_o(V_end) ≤ (1 − ρ) P_o(V₀) = (1 − ρ) F(V₀). Gates outside the blocks do not increase E F (Lemma A).
Finish with (F1) and (F3). ∎

Strong 2-designs: with η = ε/n, R ≥ (diam log λ + 2 log Ω_max + log(n/ε))/ρ gives ε_mix ≤ ε for S and S^rev (the
reverse of a block is a block), and also ε_same ≤ (n − 2) η_q^R ≤ ε with η_q = 2q/(q² + 1), because
ρ ≤ c/4 ≤ 1/12 < log(1/η_q). So this R bounds ε_str(S).

For λ = 1 (expanders, complete graph) Theorem W is useless because Ω_max = n: within one window the mass can change by
a large factor, so the per-conflict gain c k/(m₀ + M)² cannot be compared with its value at the start of the window by
the crude bound m₀ + M ≤ m₀ + Ω_o. Theorem V below removes this by counting only the conflicts that occur before the
mass doubles, and contains Theorem W.

## 4b. Blocks in general (Theorem V), and five standard architectures

A block is any list of consecutive gates. Weighted wall cost: for a block W, a centre o and a set A let mw_o(W, A) be
the minimum cut in the circuit diagram of W between the input wires of A and the input wires of the complement, where
every piece of the wire of site i has capacity k_o(i). For λ = 1 this is the wall cost m_W(A) of the wall-profile
note, the least number of conflicts in W started from A.
κ_λ(W) := min of mw_o(W, A)(m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A)) over centres o and A ∉ {∅, [n]} with M_o(A) ≥ 1.

**Theorem V.** Let λ ∈ [1, q²). If λ > 1 let every gate of S lie on an edge of G; for λ = 1 the gates are arbitrary
and G plays no role. Let S contain disjoint consecutive blocks W_1, …, W_R. Then
α(S) ≤ Ω_max² λ^{diam} ∏_{k=1}^{R} (1 − (c/(4λ)) κ_λ(W_k)). If the blocks are random, each independent of everything
before it, the same bound holds for the expectation of α over the blocks, with κ_λ(W_k) replaced by
κ̄_k := the minimum over (o, A) of the expectation of the ratio.

*Proof.* Fix a block W, its starting state V₀ (not absorbed) and a minimising centre o; M₀ := M_o(V₀). By Lemma A,
E ψ(M_o(V_end)) ≤ ψ(M₀) − c E[Σ over the conflicts of k_o(outer endpoint)/(m₀ + M_o(V just before))²].
(i) The mass increases only at wins, by the weight of the outer endpoint. So as long as the outer weights of the
earlier conflicts add up to at most m₀ + M₀, the denominator is at most 4 (m₀ + M₀)².
(ii) On every path the outer weights of the conflicts of the block add up to at least mw_o(W, V₀)/λ: a run is a cut
(Lemma M of the full wall-profile note); a win cuts the wire of the outer endpoint and a loss the wire of the inner
endpoint, whose weight is at most λ times that of the outer one.
(iii) mw_o(W, V₀) ≤ M₀ (cut every input wire of V₀).
Count only the conflicts covered by (i): their outer weights add up to at least min(total, m₀ + M₀) ≥ mw_o(W, V₀)/λ by
(ii) and (iii). So on every path the sum in the bracket is at least mw_o(W, V₀)/(4λ(m₀ + M₀)²), and with
P_o = a_o (ψ(M_o) − ψ(Ω_o)) this gives E F(V_end) ≤ E P_o(V_end) ≤ (1 − (c/(4λ)) κ_λ(W)) F(V₀). Gates outside the
blocks do not increase E F (Lemma A). Finish with (F1) and (F3). For random blocks take the expectation over the block
before minimising over (o, V₀). ∎

**Lemma C (bounds on κ).**
(a) λ = 1: κ₁(W) ≥ h(W)/(1 + m₀), where h(W) := min_A m_W(A)/min(|A|, n − |A|) is the wall expansion of the block;
m_W(A) is at least the largest number of gates of a single layer of W that straddle A.
(b) λ > 1, W contains every edge of G, maximum degree Δ: κ_λ(W) ≥ 1/(2 Δ Ω_max (m₀ + 1)).
(c) λ = 1, W = one uniformly random perfect-matching layer: κ̄ ≥ 1/(1 + m₀).
(d) Hypercube on n = 2^d sites, W = one layer per dimension, in any order: m_W(A) = min(|A|, n − |A|), so h(W) = 1.

*Proof.* (a) If |A| = s ≤ n/2 the ratio is ≥ h s (m₀ + n)/((m₀ + s)(n − s)) ≥ h/(m₀ + 1); if s > n/2 it is ≥ h.
(b) Disjoint boundary pairs {a_i, b_i} carry a flow min(k_o(a_i), k_o(b_i)) each (along the wire of a_i to their first
gate and back along the wire of b_i), so mw_o is at least the weight of any matching of boundary pairs. The matchings
in the proof of Theorem W have weight ≥ D/(Δ Ω_max) if o ∈ A and ≥ (D' + M)/(2 Δ Ω_max) otherwise; conclude as in
Lemma B(b).
(c) m_W(A) is the number N of matched pairs straddling A, and E N = s(n − s)/(n − 1) for |A| = s.
(d) Induction on d. Let A₀, A₁ be the two slices of A along the bit of the first layer, a := |A₀ ∩ A₁|,
u := |A₀ ∪ A₁|, N := 2^{d−1}. The first layer has u − a conflicts and leaves a set B × {0,1} with a ≤ |B| ≤ u. The
other layers act separately on the two copies of the (d−1)-cube, each started from B, so they contain at least
2 min(|B|, N − |B|) ≥ 2 min(a, N − u) conflicts. And (u − a) + 2 min(a, N − u) = min(a + u, 2N − a − u). ∎

**Five architectures** (η = ε/n bounds ε_mix; as in Section 4 the same-type sector needs fewer blocks). At λ = 1 put
r₁ := c/(4(1 + m₀)) = drift²/(4(2 + drift)²): 0.0133 at q = 2, 0.0204 at q = 3.

1. d-dimensional brickwork on a grid of side l (n = l^d; block = 2d layers containing every grid edge once). (b) with
   any λ ∈ (1, q²): Δ = 2d, Ω_max ≤ Σ_j (2j + 1)^d λ^{−j}, diam = d(l − 1). So α ≤ η after
   R = O_d(n^{1/d} + log(1/η)) blocks, i.e. depth O_d(n^{1/d} + log(n/ε)): the lightcone depth.
2. Brickwork on the binary tree (block = the 3 layers of a proper edge colouring). (b) with λ ∈ (2, q²): Δ = 3,
   Ω_max ≤ 1 + 3/(λ − 2), diam ≤ 2 log₂ n. So R = O(log n + log(1/η)) blocks: depth O(log(n/ε)), again the lightcone
   depth. (q = 2: ρ = 4e-5 from (b) at λ = 2.5, or 1.2e-4 from Theorem W at λ = 3.)
3. Hypercube (block = one layer per dimension, depth log₂ n). (a) and (d): α ≤ n²(1 − r₁)^R, so
   R ≥ (2 log n + log(1/η))/r₁ blocks suffice: depth O(log n · log(n/ε)). The lightcone depth is log₂ n, so this is the
   lightcone depth times a logarithm.
4. Independent uniformly random perfect-matching layers. (c): E α ≤ n²(1 − r₁)^L after L layers, which replaces
   Theorem 3c(i) (75 (2 log n + log(1/η)) layers at q = 2 instead of 1565 log(n/η) + 3630). Typical draw, by Markov's
   inequality: for every δ, all but a fraction δ of the architectures have α ≤ η once
   L ≥ (2 log n + log(1/(η δ)))/r₁. With δ = 1/n: depth O(log(n/ε)) for a typical draw.
5. Star (centre joined to n − 1 leaves; a window = every leaf once; no two gates are parallel). Three cases. Fixed
   leaf order: every wall costs 1 or 2 per window (h = 2/n), and about n/3.75 windows are really needed at q = 2
   (Section 6 of the full version of `strong_additive.md`), although the lightcone is complete after two windows. Bounds: Theorem 3a,
   3.11 n + 4.5 log(n/ε) windows; the wall-profile form of Theorem 3b, wall time n/2, i.e.
   13.5 n + 97 log(n/η) + 510 windows; Theorem V with (a), (n/(2 r₁))(2 log n + log(1/η)) windows, one logarithm too
   many. So the right order n comes from 3a and from the profile theorem. Fresh uniformly random leaf order in every
   window: for A with s leaves inside and t outside, the expected wall cost is at least s t/(n − 1) (split the order
   into consecutive pairs of gates; a pair with one leaf in A and one outside forces a conflict), and it is at least 1
   always; so κ̄ ≥ 1/(2(1 + m₀)) and the averaged form of Theorem V gives E α ≤ n²(1 − r₁/2)^R: O(log(n/ε)) windows.
   Leaves sampled independently: R4, or Theorem U with λ = 1 (n ĉ ≥ 1/(n − 1)): O(n log(n/ε)) gates, again
   O(log(n/ε)) windows' worth.

Summary: lightcone depth plus log(n/ε) when the weighted volume is bounded (growth below q²: grids, trees);
log(n/ε)/h blocks in terms of the wall expansion h (h bounded below: random matchings, complete graph, hypercube
blocks, the star with random order); for a given architecture take the smaller of the two bounds (minimise over λ).
"Lightcone or log" is therefore right when h is bounded below or the growth is below q², and wrong for the star with a
fixed leaf order, where h = 2/n and the answer is the wall time, of order n.

## 4c. Theorem V stated for formalization (no minimum cuts)

This is the version to formalize: it contains Theorem W and, through its averaged form, Theorem U up to constants, and
it makes Theorem 4 unnecessary. Everything is elementary: one algebraic inequality (Lemma A), an induction over the
gate list, and two counting arguments.

Setting: Sections 1 and 2 (λ, γ, m₀, c, k_o, M_o, D_o, Ω_o, P_o, F, (F1)–(F3), Lemma A). G is a connected graph on
[n]. A block W is a finite list of gates. A run of W from A is a sequence of outcomes (win or loss) for the conflicts
that occur; at a conflict on {i, j} with i in the current set and j not, the outer endpoint is j.
w_o(W, A) := the least, over all runs of W from A, of the sum over the conflicts of k_o(outer endpoint),
g_o(W, A) := min(w_o(W, A), m₀ + M_o(A)),
ρ(W) := (c/4) min of g_o(W, A)(m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A)) over centres o and A ∉ {∅, [n]} with M_o(A) ≥ 1.

**Theorem V (formal form).** Let λ ∈ [1, q²); if λ > 1 every gate of S is on an edge of G. If S contains disjoint
consecutive blocks W_1, …, W_R, then α(S) ≤ Ω_max² λ^{diam} ∏_k (1 − ρ(W_k)).

Steps. (1) Lemma A. (2) For a fixed centre o and any gate list, summing Lemma A over the gates:
E ψ(M_o(V_end)) ≤ ψ(M_o(V₀)) − c E[Σ over conflicts r of κ_r/(m₀ + M_r)²], κ_r the outer weight and M_r the mass just
before conflict r. (3) Pathwise: M_r ≤ M_o(V₀) + Σ_{r' < r} κ_{r'}, so every conflict whose earlier outer weights add
up to at most m₀ + M_o(V₀) has m₀ + M_r ≤ 2(m₀ + M_o(V₀)); these conflicts form an initial segment whose outer
weights add up to at least min(total, m₀ + M_o(V₀)) ≥ g_o(W, V₀). (4) Hence, for o minimising P_o(V₀) (so
M_o(V₀) ≥ 1 by (F2)), E F(V_end) ≤ E P_o(V_end) ≤ (1 − ρ(W)) F(V₀). (5) Gates outside the blocks do not increase
E F; (F1), (F3).

**Corollary L (lightcone regime).** λ > 1, maximum degree Δ, every block contains every edge of G:
ρ(W) ≥ c/(8 λ Δ Ω_max (m₀ + 1)), so α(S) ≤ η once
R ≥ (diam log λ + 2 log Ω_max + log(1/η)) · 8 λ Δ Ω_max (m₀ + 1)/c.
Steps. (L1) Charging: if Mt is a set of disjoint pairs of W, each with exactly one endpoint in A, then on every run
the outer weights of the conflicts add up to at least (1/λ) Σ_{e ∈ Mt} k_min(e): map e to the first conflict that
changes the membership of an endpoint v of e; the map is injective because a conflict changes one site; the outer
endpoint of that conflict is v or a neighbour of v. Also Σ_{e ∈ Mt} k_min(e) ≤ M_o(A). So
g_o(W, A) ≥ (1/λ) Σ_{e ∈ Mt} k_min(e). (L2) Matchings from a breadth-first tree from o, as in the proof of Theorem W:
weight ≥ D_o(A)/(Δ Ω_max) if o ∈ A, and ≥ (D' + M_o(A))/(2 Δ Ω_max) otherwise, with D_o(A) ≤ D' + Ω_o.
(L3) Arithmetic as in Lemma C(b).

**Corollary E (logarithmic regime).** λ = 1 (any gates). If every run of W from every A contains at least
h min(|A|, n − |A|) conflicts (0 < h ≤ 1), then ρ(W) ≥ c h/(4(1 + m₀)), so α(S) ≤ η once
R ≥ (2 log n + log(1/η)) · 4(1 + m₀)/(c h). Sufficient for h: some layer of disjoint gates of W has
h min(|A|, n − |A|) gates straddling A (a layer makes exactly that many conflicts when it is the first one, and in
general use (L1) with λ = 1).

**Averaged form.** If the blocks are random and block k is independent of everything before it, the same bound holds
for the expectation of α with ρ(W_k) replaced by (c/4) min over (o, A) of
E[g_o(W_k, A)](m₀ + Ω_o)/((m₀ + M_o(A)) D_o(A)). (Single random gates give Theorem U up to constants; a random
perfect-matching layer has E g ≥ s(n − s)/(n − 1) for |A| = s.)

Constants at q = 2, λ = 1: c = 3/13, m₀ = 10/3, c/(4(1 + m₀)) = 0.0133. At λ = 3 (binary tree): c = 1/11, m₀ = 10.
