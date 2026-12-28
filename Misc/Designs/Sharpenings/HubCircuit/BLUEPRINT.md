# Blueprint: `StrongDesignFewGates`

Target: `theorem strongDesignFewGates : StrongDesignFewGates` (`Statement.lean`). Nothing here has been compiled, and the proof has
had no second reader. All definitions, the calculus of gate lists (proved) and the interface statements (as `Prop`s) are in
`Defs.lean`. Everything below is in `namespace StrongDesign.HubCircuit`.

The circuit is not the one of the note (`Notes/27_12_strong_additive_optimal_circuits.tex`); it is simpler to analyse. There is one
sweep of fresh hypercube layers in the middle, and the hub meets every cell in the same number of sites.

## 1. Files and parts

| Part | File | Proves |
|---|---|---|
| ACTIVE | `ActiveLineDecay.lean` | `theorem lineDecay (C : PairChain) : LineDecay C` |
| ACTIVE | `ActiveChain.lean` | `theorem activeReduction`, `activeScrambler`; `activeHub` in `ActiveHub.lean` (each `(q) (hq : 2 ≤ q)`) |
| LABEL | `LabelMiddle.lean` | `theorem midTheorem (C : PairChain) (h : LineDecay C) : MidTheorem C` |
| LABEL | `LabelChain.lean` | `theorem labelReduction`, `labelScrambler`; `labelHub` in `LabelHub.lean` (each `(q) (hq : 2 ≤ q)`) |
| ASSEMBLY | `Assembly.lean` | `theorem strongDesignFewGates_of` (Section 6: all of the above as hypotheses) |
| ASSEMBLY | `Proof.lean` | `theorem strongDesignFewGates : StrongDesignFewGates`, three lines, imports all |

`ActiveChain.lean`, `LabelChain.lean`, `LabelMiddle.lean`, `ActiveLineDecay.lean`, `Assembly.lean` import `Defs.lean` and not each other, so they
can be written at the same time.

## 2. The circuit and the idea

Sites `Site T m N a = (Cube T × Fin (2^m)) × (Fin N ⊕ Fin a)`: a cell and a slot. Hub: slots `Fin a`. Parameters at the end:
`ℓ = 2 (Nat.log 2 D + 1)`, `a = 2^ℓ`, `N = 2^(2ℓ) - 2^ℓ`, `T ≈ (1+η/2) D ln 2/(2L)`, `m = D - T - 2ℓ`, `L = ln((q²+1)/2)`. So the cells
have `2^(2ℓ) ≤ 16 D⁴` sites, the hub `2^(D-ℓ) ≤ 2^D/D²`.

`hubCircuit s r ds = A ++ midPart ds ++ A.reverse`, `A = cellPart s ++ hubPart r ++ cellPart s ++ hubPart r`, where `s`, `r` are
repetitions of hypercube blocks (`cubeSched`) moved to a cell and to the hub by arbitrary bijections. By `hubCircuit_eq` and
`hubCircuit_reverse` the circuit and its reverse both have the form
`cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ M ++ hubPart r' ++ Rest`, with `r' = r.reverse`, `M = midPart ds` or its reverse.

Time order for either chain: (i) after the second `cellPart s` the cells are independent, each close (constant error) to its product
law outside the hub; (ii) `hubPart r` does not touch the sites outside the hub; (iii) `M` brings the law outside the hub to within
`o(1)` of the product law (`MidTheorem`); (iv) `hubPart r'` then resets the hub to equilibrium given its invariant; for active sets the
invariant is "nonempty", for labels it is the parity, which is fixed by the total parity and the labels outside the hub. After (iv) the law
no longer depends on the start, so `Rest` is irrelevant. For active sets, `cellPart s ++ hubPart r` at the beginning brings an
active site to the hub part of every cell.

The sharp constant comes from `LineDecay`: the mean square deviation of a set of `2^s` sites grows by the factor
`2 (2ρ²)² = 2u²` when `s → s+1`, while the number of sets halves, so the total falls by `u² = e^(-2L)` per layer.

### Tools in `Defs.lean` (all proved)

`run_append`, `run_const`, `run_add`, `run_sub`, `run_const_mul`, `run_sum_mul`, `run_le_on`, `run_mono`, `run_mem`, `run_abs_sub_le_on`,
`run_abs_sub_le`, `run_of_indep`; `run_embed` (gates on the image of an injective map), `run_equiv`; `ker`, `ker_nonneg`, `sum_ker`,
`run_eq_sum_ker`; `run_prod`, `run_blocks` (independence; the gates of different blocks may alternate in the list);
`sum_prodW_run` (stationarity); `sum_abs_sub_le_of_test`; `blockOf_cellPart`, `cellPart_block`; `isSweepOf_append`; `length_hubCircuit`.

## 3. Part ACTIVE

### 3a. `ActiveLineDecay.lean` (about 400 lines)

Notation: `u = 2ρ²`. `one g`-basis of a pair: `g^a ⊗ g^b`.

```lean
/-- `(ρ, ρ, τ)` on `(1,0), (0,1), (1,1)`. -/
def pmG (C : PairChain) (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then C.τ else C.ρ) else (if z.2 then C.ρ else 0)
/-- The matrix of a gate in the basis `1, g`. -/
def pm (C : PairChain) (z y : Bool × Bool) : ℝ :=
  if z = (false, false) then (if y = (false, false) then 1 else 0) else pmG C z * pmG C y
def g1 (C : PairChain) (a b : Bool) : ℝ := if a then C.g b else 1     -- `g^a` at the label `b`
```

* **LD1.** `∑ a', ∑ b', C.K a b a' b' * (g1 C z.1 a' * g1 C z.2 b') = ∑ y, pm C z y * (g1 C y.1 a * g1 C y.2 b)`. Cases on `z`: `K_sum`,
  `K_left`, `K_right`, `K_both`.
* **LD2.** `pm C z y = pm C y z`; `∑ y, pm C z y * pm C y z' = pm C z z'` (uses `norm_eq`); `∑ z, (if z = 00 then 0 else pmG C z ^ 2) = 1`.

For a finite type `W` and `v : (W → Bool × Bool) → ℝ` put `(P v) z = ∑ y, (∏ w, pm C (z w) (y w)) * v y`.

* **LD3 (contraction).** `∑ z, (P v z)^2 ≤ ∑ z, v z^2`. The product kernel is symmetric and idempotent (LD2 with
  `Finset.prod_univ_sum` and `Fintype.piFinset_univ`), so `0 ≤ ∑ (v - P v)^2 = ∑ v^2 - ∑ (P v)^2`.

Let `deg z` be the number of `true` in `z` (over both entries of all pairs), and for `0 < lam ≤ 1`
`Θ v = ∑_{deg z = 1} v z² + lam ∑_{deg z ≥ 2} v z²`; the same for functions on `W → Bool`. So `lam ∑_{z ≠ 0} v² ≤ Θ v ≤ ∑ v²`.

* **LD4 (one half).** For `v : (W → Bool) → ℝ` with `v 0 = 0` let `v ⊗ δ` be `y ↦ v (fst ∘ y) * [snd ∘ y = 0]`. Then
  `Θ (P (v ⊗ δ)) ≤ (2ρ⁴ + lam ρ²) Θ v`; the same for `δ ⊗ v`.
  Proof. `pm z (b,0) = [z=00]` for `b = 0` and `ρ pmG z` for `b = 1`. So `P (v ⊗ δ) z = v (x z) ∏_{w : z w ≠ 00} ρ pmG (z w)`,
  `(x z) w = [z w ≠ 00]`. For fixed `x` with `k` ones, `∑_{z : x z = x} ∏ ρ² pmG² = ρ^(2k)`. If `k = 1`, the `z` of degree 1 give
  `2ρ⁴` and those of degree 2 at most `ρ²`: total `≤ 2ρ⁴ + lam ρ²`, and the weight of `v x²` in `Θ v` is 1. If `k ≥ 2`, every `z` has
  degree `≥ 2`: total `lam ρ^(2k) ≤ lam ρ⁴`, and the weight in `Θ v` is `lam`.
* **LD5 (two halves).** `Θ (P (v₀ ⊗ v₁)) ≤ ∑ (P (v₀ ⊗ v₁))² ≤ (∑ v₀²)(∑ v₁²) ≤ Θ v₀ Θ v₁ / lam²` (`v₀ 0 = v₁ 0 = 0`).
* **LD6 (merging).** If `F_i = δ_0 + v_i`, then `P (F₀ ⊗ F₁) = δ_0 + v'`, `v' = P(v₀⊗δ) + P(δ⊗v₁) + P(v₀⊗v₁)`, `v' 0 = 0`, and for `e > 0`
  `Θ v' ≤ 2(1+e)(2ρ⁴ + lam ρ²)(Θ v₀ + Θ v₁) + (1 + 1/e) lam⁻² Θ v₀ Θ v₁`, from
  `(α+β+γ)² ≤ 2(1+e)(α² + β²) + (1+1/e) γ²`.
* **LD7 (reduction to `ds = List.finRange T`).** If `ds.Perm (List.finRange T)`, there is `σ : Equiv.Perm (Fin T)` with
  `ds = (List.finRange T).map σ` (`ds.Nodup`, `ds.length = T`, `σ i = ds[i]`, injective hence bijective). The relabelling
  `x ↦ x ∘ σ` of `Cube T` maps a `CubeSweep ds` to a `CubeSweep (List.finRange T)`; use `run_equiv`. The assertion of `LineDecay` is
  invariant since `p`, `b` are arbitrary families; the set `A ≠ 0` is mapped to itself.
* **LD8 (the recursion for the coefficients).** Split the last coordinate, `Cube (T+1) ≃ Cube T × Bool`,
  `x ↦ (fun i => x i.castSucc, x (Fin.last T))` (inverse `Fin.snoc (α := fun _ => Bool)`, see `finSnocEquiv` in
  `Misc/AdaptiveTests/TesterRepresent.lean`). `List.finRange (T+1)` is `(List.finRange T).map Fin.castSucc ++ [Fin.last T]`
  (`List.finRange_succ_last`; if the name is wrong, prove it by `List.ext_getElem`). By `isSweepOf_append`, `M = M' ++ L`. In blocks indexed by the
  last coordinate, `blockOf b M'` is a `CubeSweep (List.finRange T)` (filtering a list preserves `Nodup` and the membership
  condition). In blocks indexed by `Cube T` (pairs `(w,false),(w,true)`), `blockOf w L = [(false, true)]`: it is `Nodup` with exactly that member.
  `run C (M' ++ L) (prodG A) = run C M' (run C L (prodG A))`; by `run_prod` and LD1
  `run C L (prodG A) = ∑ y, (∏ w, pm C (A(w,0),A(w,1)) (y w)) * prodG C y'` with `y' (w,b)` the entry `b` of `y w`; by `run_prod` for the
  blocks `b` the mean of `prodG C y'` after `M'` is the product of the means in the two halves, and the starting law is a product. Hence
  `lineCoef C M b = P (F₀ ⊗ F₁)`, `F_c = lineCoef C (blockOf c M') (b restricted to the half c)`, and `F_c 0 = 1` (`run_const`, `∑ b = 1`).
* **LD9 (expectation).** Let `X_T` be the supremum over data as in `LineDecay` of the mean of `Θ`. State it as a bound:
  if `z ≤ z₀` then `∑ o, (∏ p) * Θ (lineCoef … - δ_0) ≤ (2κ)^T z`, by induction on `T`.
  Base `T = 0`: one site, `Θ = β²`, `β = ∑ b(c) g(c)`. Step: average LD6 over `o`; `Cube T × Bool → Ω` splits into two independent
  halves, so the mean of `Θ v₀ Θ v₁` is the product of the means. With `y ≤ (2κ)^T z ≤ z₀` for both halves (note `2κ ≤ 1`),
  the new mean is `≤ [4(1+e)(2ρ⁴ + lam ρ²) + (1+1/e) lam⁻² z₀] y = [(1+e)(2u² + 4 lam ρ²) + (1+1/e) lam⁻² z₀] y ≤ 2κ y`.
* **LD10 (constants).** `δ = κ - u² ∈ (0, 1/2]`, `lam = δ/4`, `e = δ/8`, `z₀ = δ lam²/(2(1+1/e))`, `Λ = 1/lam`. As `ρ² ≤ 1/2`:
  `2u² + 4 lam ρ² ≤ 2u² + δ/2 ≤ 9/4`, times `e` at most `9δ/32`; the last term is `δ/2`; the sum is `≤ 2u² + 2δ = 2κ`.
  Finally `∑_{A ≠ 0} lineCoef² ≤ Θ/lam`.

### 3b. `ActiveChain.lean` (about 400 lines). `C = activeChain q hq`, `p = C.w false = 1/q² ≤ 1/4`.

**Link to the support chain.** For `T : Finset (Fin n)` let `ch T v = decide (v ∈ T)`.

* **AC1.** `act C e.1 f (ch T) = ∑ mk, wt q mk * f (ch (gateS e mk T))` (`Graphical.wt`, `gateS`, `suppOut`, `bits`). Cases on the two
  memberships. `(rh q)² (rt q)² = coefA q`, `(rh q)² = coefB q`. The update equals `ch (gateS e mk T)` by `mem_setPair_fst`, `mem_setPair_snd`,
  `mem_setPair_of_ne`.
* **AC2.** `run C (pairs S) f (ch T) = suppEx q S.reverse fun φ => f (ch (φ T))`. Induction on `S`, with `suppEx_append`, `suppEx_cons`,
  `suppEx_nil` (`suppEx` lets the last gate act first).
* **`activeReduction`.** `RandomSchedule.advantage_opposite_le_osc` (`Misc/Designs/Sharpenings/MatchingsHoles/Criterion.lean`) with
  `X = RandomSchedule.fixed S`. `(fixed S).orient Q₂` has mean `F S` or `F S.reverse` (`mean_fixed`, `mean_rev`; cases on `Q₂`). For `g` there use
  `f x = g (univ.filter fun v => x v = true)`. `(fixed S).advantage` is `advantage S.get` by
  `unfold RandomSchedule.advantage; simp only [RandomSchedule.mean_fixed]` (as in `advantage_mixed_le_voterPart`).

**The scrambler.** Let `S = cubeSched d R`, `n = 2^d ≥ 2`, `S'` one of `S`, `S.reverse`.

* **AC3.** `MixesActive C (pairs S'.reverse) (2 * voterPart q S')`: AC2, `suppKernel_sum`,
  `tv_suppKernel_pihat_le : tv (suppKernel q S T) (pihat q n) ≤ ∑ y, alphaAt q S y`, and `alphaAt = ex … notAbs` by
  `Coins.alphaAt_eq_alphaFrom`, `Coins.alphaFrom_eq_ex` (`List.ofFn_get`). For `0 ≤ f ≤ 1`, `|∑ μ f - ∑ ν f| ≤ 2 tv μ ν`; with the triangle
  inequality this gives at worst `4 * voterPart`, which is as good.
* **AC4.** `voterPart q S' ≤ n exp(-L)²` if `16 (1 + log (n/2)) + 18 L ≤ log 2 * R`. `mean_voterPart_le` with
  `Bs = List.replicate R (fixed B)`, `B = hcBlock d 1` or `B.reverse`, `β = log 2`, `g` from
  `exists_profile n hn (fun s => (s : ℝ)) hf`; both orders are in the conclusion of `exists_profile`. Its hypothesis is `hypercubeWall d 1`
  (cast). `countBlocks` of the constant list is `R` (`List.countP_replicate`, pattern in the proof of `twoDesignMatchings`). The sum
  `∑ 1/g k ≤ 2 sigmaF` is bounded by `sigma_id_le`. The mean over the concatenation of fixed blocks is evaluation at
  `(List.replicate R B).flatten`: `mean_concat_replicate_fixed` in `Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Proof.lean` is private;
  copy its six lines. `S.reverse = (replicate R B.reverse).flatten` by `List.reverse_flatten, List.map_replicate, List.reverse_replicate`.
* **`activeScrambler`.** `L = log (4 n / z')`, `z' = min z 1`; then `4 n exp(-L)² ≤ z`. The condition on `R` is linear in `d` (`log n = d log 2`), and
  `d ≥ 1` absorbs constants: `c = (16 + 18 log(4/z'))/log 2 + 40` suffices.

**The hub theorem `activeHub`.** Let `V` be any finite site set.

* **AC5.** The empty state is fixed: `run C S f (fun _ => false) = f (fun _ => false)`.
* **AC6.** `MixesActive C S z → (∀ e ∈ S, e.1 ≠ e.2) → 0 ≤ f ≤ 1 → (∃ v, x v = true) → |run C S f x - ∑ y, prodW C y * f y| ≤ z + p ^ Fintype.card V`.
  Let `0` be the empty state, `P₀ = prodW C 0 = p^|V| < 1`, `μ' f = ∑_{y ≠ 0} prodW y f y/(1-P₀)`. By `sum_prodW_run` and AC5,
  `μ' (run S f) = μ' f`, so `|run S f x - μ' f| ≤ z`. And `μ f = (1-P₀) μ' f + P₀ f 0`, so `|μ' f - μ f| ≤ P₀`. (`V` is nonempty.)
* **AC7 (nonempty is preserved).** If `e.1 ≠ e.2` and one of the two sites is active, `K ≠ 0` leaves one active. So `run_abs_sub_le_on`
  applies with `I x = (∃ h : Hub, x (hubSite h) = true)` for the gates of `hubPart r` and of `M` (both ends of a gate of `M` have the same slot).
* **AC8 (cells).** For `F : (Site → Bool) → ℝ`, `run C (cellPart s) F x = ∑ Y, (∏ c, ker C s (fun u => x (c,u)) (Y c)) * F (fun v => Y v.1 v.2)`:
  `run_blocks` with `cellPart_block`, `blockOf_cellPart`.
* **AC9 (hub).** `run C (hubPart r) F x = run C r (fun y => F (Function.extend hubSite y x)) (x ∘ hubSite)`: `run_embed`. If the hub part of `x`
  is nonempty, AC6 gives `|run C (hubPart r) F x - Φ x| ≤ z₂ + p^|Hub|`, `Φ x = ∑ y, prodW C y * F (extend hubSite y x)`, and `Φ x` depends only on
  `rest x`: `Φ x = H (rest x)`.

Let `f` be a test function, `F = run C Rest f`, `H` from AC9 for `r'` and `F`, `c = ∑ Y, (∏ prodW (Y c)) * H Y`,
`Y' = hubPart r ++ M ++ hubPart r'`. For a start `x` with an active site:

1. `|run (hubPart r ++ M ++ hubPart r') F y - run (hubPart r ++ M) (H ∘ rest) y| ≤ z₂ + p^a` if the hub part of `y` is nonempty (AC7,
   `|Hub| ≥ a`), and `≤ 1` always.
2. `run (hubPart r ++ M) (H ∘ rest) y = G (rest y)`, `G` from `MidMixes`: `run_of_indep` for `hubPart r`.
3. If every cell of `x'` has an active site: by AC8 the law of `rest` after `cellPart s` is `∏ lam c`, `lam c Y = ∑_{Y' : restriction Y} ker C s _ Y'`.
   AC6 and `sum_abs_sub_le_of_test` give `ℓ¹` distance `≤ 2 (z₁ + p^(N+a)) ≤ z₃`. So the mean of `G ∘ rest` is within `δ` of `c`.
   The probability that the hub part is empty is at most that for one cell, `≤ z₁ + p^(N+a) + p^a`.
   Together `|run (cellPart s ++ Y') F x' - c| ≤ δ + z₂ + p^a + z₁ + 2 p^a`.
4. First two pieces: after `cellPart s` from `x` the hub part of the cell that has an active site is empty with probability
   `≤ z₁ + p^(N+a) + p^a`; from a state with nonempty hub part, after `hubPart r` some cell has an empty hub part with probability
   `≤ z₂ + p^|Hub| + 2^(T+m) p^a` (AC6 for one event, then a union bound under `prodW`). All means are in `[0,1]`, `c ∈ [0,1]`.
5. Sum: `|run (…) f x - c| ≤ 2 z₁ + 2 z₂ + δ + 7 · 2^(T+m) p^a` and `p ≤ 1/2`. Two starts: twice this, which is `hubErr`.

## 4. Part LABEL

### 4a. `LabelMiddle.lean` (about 400 lines)

* **MI1 (completeness).** `∑ A, prodG C A x * prodG C A y = if x = y then (prodW C y)⁻¹ else 0`. The left side is
  `∏ v, (1 + g(x v) g(y v))` (`Finset.prod_univ_sum`). On one site `1 + g(a) g(b) = [a=b]/w(b)`: from `w_sum, g_mean, g_sq` (two values:
  `g(true) = -w(false) s`, `g(false) = w(true) s`, `s² = 1/(w(true) w(false))`; or show that the `2 × 2` matrix with rows
  `√w, √w g` is orthogonal, so its columns are orthonormal).
* **MI2 (total variation from the coefficients).** For `ν : (V → Bool) → ℝ`, `cf A = ∑ x, ν x * prodG C A x`, `∑ ν = 1`, `0 ≤ f ≤ 1`:
  `|∑ x, ν x * f x - ∑ x, prodW C x * f x| ≤ √(∑ A ∈ univ.erase 0, cf A ^ 2)`.
  Proof. `f = ∑_A fh(A) prodG A`, `fh(A) = ∑ y, prodW y f y prodG A y` (MI1), `∑_A fh(A)² = ∑ prodW f² ≤ 1` (MI1), `cf 0 = 1`, `fh 0 = ∑ prodW f`; then
  Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), `Real.abs_le_sqrt`.
* **MI3 (one slot).** Sites `Cube T × Fin (2^m)`, gates `M` of the form "in every line `j` the block is a `CubeSweep ds`"
  (`blockOf` after `Equiv.prodComm`). Data: finite `Ω`, `p c : Ω → ℝ` a law, `b c ω` a law on `Bool`,
  `∀ c, ∑ ω, p c ω * |b c ω true - C.w true| ≤ z`, `z ≤ z₁`; `ψ : (cells → Ω) → (cells → Bool) → ℝ` with values in `[0,1]`. Then
  `|∑ o, (∏ p) * (∑ y, (∏ b c (o c) (y c)) * run C M (ψ o) y - ∑ y, prodW C y * ψ o y)| ≤ √((1 + Λ (2κ)^T)^(2^m) - 1)`.
  Proof. For fixed `o` apply MI2 to the final law; `cf A = ∏_j lineCoef (block j) … (A_j)` by `run_prod`, and `lineCoef 0 = 1`, so
  `1 + ∑_{A ≠ 0} cf² = ∏_j (1 + ∑_{A_j ≠ 0} lineCoef²)`. By Cauchy–Schwarz over `o` the mean of the root is at most the root of the
  mean; the lines are independent under `∏ p`; `LineDecay` bounds each factor by `1 + Λ (2κ)^T z₀'`, `z₀' ≤ 1`.
  Hypothesis of `LineDecay`: `β = ∑ b(c) g(c) = (b(true) - w(true)) (g(true) - g(false))`, `|b(true) - w(true)| ≤ 1`, so the mean of `β²` is at most
  `(g(true) - g(false))² z`; take `z₁ = min(z₀', 1)/(1 + (g(true) - g(false))²)`.
* **MI4 (`M` by slots).** Relabel `Site T m N a` as `(Fin (2^m) × Slot N a) × Cube T`. If `SiteSweep ds M`, every block is a `CubeSweep ds M_(j,u)`
  (filter). By `run_blocks` and `sum_ker` (the slots `Sum.inr` are summed out)
  `run C M (H ∘ rest) x = G (rest x)`, `G Y = ∑ Y', (∏ (j,i), ker C M_(j, inl i) (Y line) (Y' line)) * H Y'`.
* **MI5 (one slot after the other).** Induction on `N` with a family of gate lists `M_(j,i)`, `i < N`: for laws `lam c` on `Fin N → Bool` with
  `ℓ¹` distance `≤ z` from `prodW`, `|∑ (∏ lam) G - ∑ (∏ prodW) H| ≤ N * B`, `B` the bound of MI3, provided `2 z ≤ z₁`.
  Step `N+1`: split off the last slot (`Fin.snoc`). With `H'(Y) = ∑_{y} prodW y H(Y, y)`:
  `|∑ (∏ lam) G - ∑ (∏ prodW) H| ≤ |∑ (∏ lam) (G - G')| + |∑ (∏ lam') G' - ∑ (∏ prodW) H'|`, `G'` the function for `H'` and the first `N` slots, `lam'` the
  marginal of `lam` (its `ℓ¹` distance is not larger). The second term is the induction hypothesis. The first is MI3 with `Ω = Fin N → Bool`,
  `p c = lam' c`, `b c ω y = lam c (ω,y)/lam' c ω` (put `b = w` if `lam' c ω = 0`), `ψ o y = ∑ Y', (∏ kernels of the first N slots)(o, Y') H(Y', y)`.
  Here `∑_ω p |b(true) - w(true)| = ∑_ω |lam(ω,true) - lam'(ω) w(true)| ≤ 2 z`.
  Only the earlier slots are fixed: given all other labels of a cell, the last label would be determined by the parity.
* **`midTheorem`.** MI4 and MI5, `z₀ := z₁/2`. The order `ds` is arbitrary in `LineDecay`, so nothing else is needed for `M.reverse`.

### 4b. `LabelChain.lean` (about 350 lines). `C = labelChain q hq`, `t = 1/q ≤ 1/2`.

* **LC1.** `C.w b = BlockEquilibration.siteW q b`, `prodW C x = piWeight q x`, `sgn x = parity x` for `V = Fin n` (`rfl`).
* **LC2.** `run C (pairs S) f x = (schedKernel (q:ℝ) (S.map toGate) *ᵥ f) x`. Induction with `sched_nil_mulVec`, `sched_cons_mulVec`, `gate_mulVec`
  (`Misc/Designs/Sharpenings/LabelChain/GateLists.lean`). One gate: cases on the two labels; `coin q true true = (q+1)²/(2(q²+1))`,
  `coin q false false = (q-1)²/(2(q²+1))`, else `1/2`; the two updates that occur are `x` and `(toGate e).flip x`. Both chains let the head act first.
* **`labelReduction`.** `advantage_same_le_labelKernel` with `X = fixed S`; `labelKernel q (fixed S) = schedKernel q (S.map toGate)` (`labelKernel_apply`,
  `mean_fixed`; `mean_rev` for `X.rev`); its hypotheses from `sum_pos_sector_sub_le_of_osc` with `labelKernel_stationary`, `labelKernel_parity`; the
  last term is 0 since every site is touched.
* **`labelScrambler`.** `sum_pos_sector_sub_le`, `avgDir_Fval_eq_sameVal` give `∑ τ, max (sectorKernel σ τ - schedKernel (S.map toGate) σ τ) 0 ≤ classPart q S.reverse`
  (`eta q = 2q/(q²+1)` by `rfl`). For `0 ≤ f ≤ 1` and rows with sum 1 the means differ by at most this; `sectorKernel` has equal rows for equal parity; so
  `MixesParity C (pairs S) (2 * classPart q S.reverse)`. Then `mean_classPart_le`, `mean_classPart_reverse_le` with the blocks of AC4 and
  `crossesCuts_of_charges`: `classPart ≤ 2 n exp(-L)` if `18 L ≤ log 2 * R`, `L = log(4 n/z)`.
  (`MixesParity` for `n = 2^d ≥ 2` as `d ≥ 1`.)

**The hub theorem `labelHub`.**

* **LC3 (parity is preserved).** `e.1 ≠ e.2`, `K ≠ 0` imply `sgn` unchanged.
* **LC4 (equilibrium in a sector).** For nonempty `V`, `Z σ = ∑_{y : sgn y = σ} prodW y = (1 + σ t^|V|)/2 > 0` for `σ = ±1` (`∑ prodW y sgn y = t^|V|`).
  `MixesParity C S z`, `e.1 ≠ e.2` in `S`: `|run C S f x - (∑_{y : sgn y = sgn x} prodW y f y)/Z (sgn x)| ≤ z` (stationarity `sum_prodW_run` applied to
  `f · [sgn = σ]`, and LC3).
* **LC5 (a cell outside the hub).** For `f` on `Fin N → Bool`, `0 ≤ f ≤ 1`:
  `|run C s (fun y => f (fun i => y (Sum.inl i))) x - ∑ Y, prodW C Y * f Y| ≤ z₁ + 4 (1/2)^a`. By LC4, and since the sector law gives `Y` the weight
  `prodW Y (1 + σ sgn(Y) t^a)/(1 + σ t^(N+a))`, whose ratio to `prodW Y` differs from 1 by at most `(t^a + t^(N+a))/(1 - t^(N+a)) ≤ 4 t^a`.
  So the `ℓ¹` distance is `≤ 2 (z₁ + 4 (1/2)^a) ≤ z₃` (`sum_abs_sub_le_of_test`).
* **LC6 (hub).** As AC9: for `F` a test function and `sgn x = σ`, `|run C (hubPart r') F x - H_σ (rest x)| ≤ z₂`,
  `H_σ Y = ` mean of `F` over the hub labels with law `prodW` conditioned on the parity `σ ∏_c sgn (Y c)`.
* **Conclusion.** From any `x` with `sgn x = σ`: the first two pieces lead to some state of parity `σ` (`run_abs_sub_le_on` with
  `I y = (sgn y = σ)`), so it suffices to bound `|run (cellPart s ++ hubPart r ++ M ++ hubPart r') F x' - c_σ|` for every `x'` of parity `σ`,
  `c_σ = ∑ (∏ prodW) H_σ`: at most `z₂` (LC6, LC3) plus `δ` (`MidMixes` with `lam c` the law of LC5; AC8 holds for every chain). Two starts:
  `2 (z₂ + δ) ≤ hubErr`; `z₁ ≥ 0` because `MixesParity C s z₁` holds with `x = y`.

AC8 and AC9 are three-line consequences of `Defs.lean`; each part proves its own copy.

## 5. Checks of the two Props that carry the proof

* `LineDecay`: `ρ² = 1/(q²+1)` for both chains (`activeChain_rho_sq`, `labelChain_rho_sq`), so `(2ρ²)² = e^(-2L) ≤ 4/25`.
* `MidMixes … z₀ …` is used with the constant `z₀`, while `T, m, N → ∞`. The factor `N ≤ 16 D⁴` is harmless because the root is exponentially small in `D`.

## 6. Part ASSEMBLY (`Assembly.lean`, about 500 lines)

```lean
theorem strongDesignFewGates_of
    (hm₁ : ∀ q (hq : 2 ≤ q), MidTheorem (activeChain q hq)) (hm₂ : ∀ q (hq : 2 ≤ q), MidTheorem (labelChain q hq))
    (hs₁ : ∀ q (hq : 2 ≤ q), ActiveScrambler q hq) (hs₂ : ∀ q (hq : 2 ≤ q), LabelScrambler q hq)
    (hr₁ : ∀ q (hq : 2 ≤ q), ActiveReduction q hq) (hr₂ : ∀ q (hq : 2 ≤ q), LabelReduction q hq)
    (hh₁ : ∀ q (hq : 2 ≤ q), ActiveHub q hq) (hh₂ : ∀ q (hq : 2 ≤ q), LabelHub q hq) : StrongDesignFewGates
-- Proof.lean:
theorem strongDesignFewGates : StrongDesignFewGates :=
  strongDesignFewGates_of (fun _ _ => midTheorem _ (lineDecay _)) (fun _ _ => midTheorem _ (lineDecay _))
    activeScrambler labelScrambler activeReduction labelReduction activeHub labelHub
```

**Combinatorics of the circuit.**

* **AS1.** `SiteSweep ds (midPart ds)` and `SiteSweep ds.reverse (midPart ds).reverse`. `IsLayer (fun v => v.1.1 j = false) (siteUp j) (siteLayer j)`:
  `List.Nodup.map` with an injective map, `Finset.nodup_toList`, `List.mem_map`, `Finset.mem_toList`. A reversed layer is a layer. `isSweepOf_append`.
  `ds = List.finRange T`, `ds.reverse.Perm (List.finRange T)` (`List.reverse_perm`).
* **AS2.** Every gate of `midPart ds` and of its reverse satisfies `e.1 ≠ e.2 ∧ e.1.2 = e.2.2`. Every gate of `hubCircuit s r ds` has `e.1 ≠ e.2` if those of `s`
  and `r` have (`hubSite_injective`).
* **AS3.** If `T ≥ 1`, every site is an end of a gate of `midPart (List.finRange T)`.
* **AS4.** `∀ L : List (Fin n × Fin n), (∀ e ∈ L, e.1 ≠ e.2) → ∃ S : List (Edge n), pairs S = L` (induction).
  For `e : Site T m N a ≃ Fin (2^D)` take `S` with `pairs S = (hubCircuit s r ds).map (Prod.map e e)`. Then `S.length = (hubCircuit s r ds).length`,
  `pairs S.reverse = ((hubCircuit s r ds).reverse).map (Prod.map e e)` (`List.map_reverse`), and `EveryTouched S.get` by AS3 (`List.mem_iff_get`).
* **AS5.** `(cubeSched d R).length ≤ R * (d * 2^d)`: `hcLayer d i` is a `filterMap` of a list of length `2^d` (`List.length_filterMap_le`).

**Bijections.** `s = (pairs (cubeSched (2ℓ) R₁)).map (Prod.map σ σ)`, `σ : Fin (2^(2ℓ)) ≃ Slot N a := Fintype.equivOfCardEq _`, `N + a = 2^(2ℓ)`;
`r` the same from `cubeSched (T+m+ℓ) R₂` with `Fin (2^(T+m+ℓ)) ≃ Hub T m a` (`card_cell`); `e : Site T m N a ≃ Fin (2^D)`, `T + m + 2ℓ = D`.
`MixesActive.map_equiv`, `MixesParity.map_equiv` carry the scramblers over, and the mixing of `hubCircuit` to `S`.
`s.reverse` is not needed; `r.reverse` is `(pairs (cubeSched _ R₂).reverse).map _`.

**Constants.** Fix `q, η, ε`; `η₀ = min η 1`, `ε₀ = min ε 1`, `L = log((q²+1)/2) ≥ log(5/2) ≥ log 2`,
`κ = exp(-2L/(1+η₀/4))`. Then `(2ρ²)² = exp(-2L) < κ`, and `κ ≤ 1/2` since `2L/(5/4) ≥ log 2`. Let `Λ` be the larger and `z₀` the smaller
of the constants of `hm₁`, `hm₂` for `κ` (or treat the two chains one after the other). `z₁ = min(ε₀/32)(z₀/8)`, `z₂ = ε₀/32`; `c₁`, `c₂` the larger of the scrambler
constants at `z₁`, `z₂`.
For `D` large: `ℓ = 2 (Nat.log 2 D + 1)`, so `D² ≤ 2^ℓ ≤ 4 D²` (`Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self`); `a = 2^ℓ`, `N = 2^(2ℓ) - 2^ℓ ≤ 16 D⁴`;
`T = ⌈(1+η₀/2) D log 2/(2L)⌉₊`; `m = D - T - 2ℓ`; `R₁ = ⌈c₁ · 2ℓ⌉₊`, `R₂ = ⌈c₂ (D-ℓ)⌉₊`.

* **AS6 (room).** `T ≤ (3/2) D/2 + 1 = 3D/4 + 1` (from `L ≥ log 2`), so `T + 2ℓ ≤ D` as soon as `2ℓ + 1 ≤ D/4`. Also `T ≥ 1`.
* **AS7 (the middle).** `2^m (2κ)^T = 2^(m+T) κ^T ≤ 2^D exp(-2LT/(1+η₀/4)) ≤ exp(-c D)`, `c = log 2 · (η₀/4)/(1+η₀/4) > 0`. With `(1+x)^k ≤ exp(k x)` and
  `exp y - 1 ≤ 2y` for `0 ≤ y ≤ 1`: `δ = N √((1+Λ(2κ)^T)^(2^m) - 1) ≤ 16 D⁴ √(2Λ exp(-cD)) → 0`.
* **AS8 (error).** `2 z₁ + 8 (1/2)^a ≤ z₀` and `hubErr T m a z₁ z₂ δ ≤ ε₀/4 + 2δ + 14 · 2^D · 2^(-D²) ≤ ε`.
* **AS9 (gates).** `length_hubCircuit`, AS5: `length ≤ 2^D [4 R₁ 2ℓ + 4 R₂ D/D² + T/2] ≤ 2^D [8ℓ(2c₁ℓ+1) + 4(c₂+1) + (1+η₀/2) D log 2/(4L) + 1/2]`,
  and the allowed number is `2^D (1+η) D log 2/(4L)` (`Real.log_pow`). The difference `(η₀/2) D log 2/(4L)` beats the rest, since `ℓ² = O(log² D)`.
  Eventual inequalities: collect all of AS6–AS9 in one `∀ᶠ D in Filter.atTop`, with `ℓ ≤ 2 log D/log 2 + 2`,
  `Real.isLittleO_pow_log_id_atTop`, and `D^k exp(-cD) → 0` (`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`, after a change of variable).
* **AS10 (end).** `isStrongDesign_circuitLaw_iff_sErrLe`, `sErrLe_lawAvg_two_iff` (`Designs/Operational/Strong.lean`, `TwoQuery.lean`) for `S.get`; for `Q₁, Q₂` by cases
  `Q₁.forward = Q₂.forward`: `hr₂` or `hr₁`. `NeZero q` from `2 ≤ q`. The hub theorems are applied twice each, to `hubCircuit_eq` (`M = midPart ds`) and to
  `hubCircuit_reverse` (`M = (midPart ds).reverse`), both with `r' = r.reverse`.
