# Blueprint: `WeakDesignPairsSharp` (random pairs, no one-site gates, weak additive error)

Statement: `Statement.lean` (fixed). Definitions and intermediate statements: `PairsDefs.lean`, namespace `StrongDesign.WeakPairs`.
Nothing has been compiled, `PairsDefs.lean` included. No numerics were run.

## 0. Referee result

Two proofs were proposed: `Notes/wip/optimal_circuits/weak_pairs_L2.md` and `weak_pairs_coupling.md`.

- The target statement is true as written.
- `weak_pairs_coupling.md`: every step was derived again by hand. No error found. **This is the proof used here.**
- `weak_pairs_L2.md`: no error found, but only its main steps were checked; the constants of its Lemma 2 (a), (b) were not checked line by
  line. It is longer (its own estimate: 3350 lines against 1900) and is not used.

Changes made to the coupling proof:

1. The step that note calls its least certain one (identify a matrix on `n` sites with `kernelVal` of a restricted experiment) is gone. All
   matrices of Section 5 live on `n` sites, and `avg_output` is applied to `U ↦ embedBlock s U` directly.
2. In `IdentityHiding` the total weight may be smaller than one, so the second moment enters as `∑ pᵢ pⱼ (q^(4|Zᵢ∩Zⱼ|) - 1)`.
3. The bound for bad lists is written without slot numbers, by recursions in the number of gates (Section 3).
4. The conditional schedule is the same `Ω` with other weights (`condCover`). No subtype and no uniform measure on lists.
5. In Section 2 the counts of gates in the first and last phase are even, so that no square root of 2 occurs.

## 1. Notation and the dependency graph

`w = 1 - eta q = (q-1)²/(q²+1)`, `α = eta q / 2 = q/(q²+1)`, `γ = (q²-1)/(q²+1)`, `κ* = 2γ < 2`. `pairCount q η n = (1+η) n log n / (2 κ*)`.
`E_e f(e) = ∑ e, unifW N e * f e`. `M = pairMean q`, `gate_e G X = gateMean q G e X`, `R = roughMean q ε`, `h = SLab.h q`.

    UntouchedMoments ─────────────────────────────┐
    RoughRate ──> CoverTV ────────────────────────┤
    ListRestriction ──────────────────────────────┼──> weakDesignPairsSharp
    RestrictedAdvantage, IdentityHiding ──────────┘

| Part | Files | Theorems (namespace `StrongDesign.WeakPairs`) |
|---|---|---|
| Rate | `PairsRatePotential.lean`, `PairsRate.lean`, `PairsRateMoments.lean` | `roughRate : RoughRate`, `untouchedMoments : UntouchedMoments` |
| Cover | `PairsCoverCount.lean`, `PairsCover.lean`, `PairsCoverRestrict.lean` | `coverTV (h : RoughRate) : CoverTV`, `listRestriction : ListRestriction` |
| Final | `PairsFinalRestrict.lean`, `PairsFinalHiding.lean`, `PairsFinal.lean` | `restrictedAdvantage : RestrictedAdvantage`, `identityHiding : IdentityHiding`, `StrongDesign.weakDesignPairsSharp : WeakDesignPairsSharp` |

Each part imports only `PairsDefs` and older files. The exception is `PairsFinal.lean`, which imports `PairsRate`, `PairsRateMoments`,
`PairsCover`, `PairsCoverRestrict`.

Rules: no axiom, no `maxHeartbeats`, adjoint `ᴴ`, `linarith only [...]`, module docstring first, no `#print axioms`, umbrella and
Statement files untouched. A private declaration of another file is opened with `open private a b from Module.Name` (as in
`PairsRelative/Proof.lean`).

Shared tools. `RandomSchedule.mean_concat_cons` with `rw [randomEdges, List.replicate_succ]` gives
`(randomEdges w h0 h1 (T+1)).mean f = E_e (randomEdges w h0 h1 T).mean (fun S => f (e :: S))`: see `mean_randomEdges_tilt` in
`PairsRelative/Proof.lean`. `sum_unifW (hn : 2 ≤ n) : ∑ e, unifW n e = 1` (namespace `StrongKDesign`). `sum_edge` in
`PairsRelative/OneGate.lean` turns `∑ e` into a double sum over sites.

## 2. Part Rate: `RoughRate`

### 2.1 No gate raises the potential (`PairsRatePotential.lean`, with edits in `PairsRelative`)

Edit `PairsRelative/Potential.lean`:
- `exists_psi_rec`: ask for `K * (a * q⁻¹ ^ a) < w / (4 * (2 + K))` instead of `< w / 4`. The old bound follows, since `2 + K ≥ 1`. Add to the
  conclusion `1 ≤ A ∧ K * (2 + K) * ((A - 1) * q⁻¹ ^ (A - 1)) ≤ 3 * w / 4` (true: `A - 1 ≥ A₁`; the filter gives even `w/4`).
- `PartWeight`: new field
  `gain_nonpos : ∀ θ, 0 ≤ θ → ∀ a b s t, 1 ≤ a → 1 ≤ b → pairGain q (fun c u => partH q c u + θ * ψ c u) a s b t ≤ 0`.
  The structure is built only in `exists_partWeight`. (`PartWeight.fac` is defined later, in `Step.lean`, hence the explicit function.)

Proof of the field. `f a = a q⁻ᵃ`, `f_A = cutLinear q A`, `λ = 1 + θ`, `μ = θ K`, `Φ a t = λ partH q a t + μ f_A a`. The factor is `Φ` for `a ≥ 1`,
and `partH ≤ Φ` for `a = 0`. The value at 0 occurs only in the terms with `a - 1` or `b - 1`, with a plus sign and next to a nonnegative
factor. So it is enough to bound `pairGain q Φ a s b t`. Put `x = q⁻ᵃ`, `y = q⁻ᵇ`. First with `f` in place of `f_A`:
- `λ²` part: by `pairGain_partH` it is `-w h(a+b, st)` when the merge term is counted once; the merge term of `Φ` has only one factor `λ`. Sum:
  `λ w h - λ² w h = -w λ θ h(a+b, st)`.
- `λμ` part, for the first index: `α [f(a-1) h(b+1,t) + f(a+1) h(b-1,t)] - f(a) h(b,t) = -γ x - w a t x y`. Same with `a, b` exchanged.
- `μ²` part: `α x y [(a-1)(b+1) + (a+1)(b-1)] - a b x y = -x y (w a b + 2α) ≤ 0`.
- merge term: `w μ (a+b) x y ≤ λ μ w (a+b) x y`.
- The `λμ` parts and the merge term: `≤ -λμ [γ(x+y) - w x y (a(1-t) + b(1-s))] ≤ -λμ (γ - w)(x+y) ≤ 0`. Used: `2 a x ≤ 1`, `2 b y ≤ 1` (from `q ≥ 2`)
  and `w ≤ γ`, that is `(q-1)² ≤ q² - 1`.

With the cut-off:
- `a, b < A`: only `f_A(a+1)`, `f_A(b+1)`, `f_A(a+b)` can be smaller than the values of `f`, all with a plus sign. The bound stays.
- `a < A ≤ b`: the merge term is 0. The part linear in the first `f_A` is `≤ -γx + w a x y ≤ -γx + w x/2 ≤ 0`, by `a y ≤ b y ≤ 1/2`.
- `a > A`: all terms with `f_A(a±1)`, `f_A(a)` are 0.
- `a = A`: the term `-f_A(a)` is missing. With `e = f(A-1)` the extra positive terms are at most `2αλμe` (linear in the first `f_A`) and
  `μ² α e/2` (quadratic). Same for `b = A`.
- Sum of all extra terms: `≤ 2λμe + μ²e/4 ≤ λ θ K e (2 + K)`. And `h(a+b, st) ≥ 3/4`, as `a + b ≥ 2`. So the gain is
  `≤ λθ (K e (2+K) - 3w/4) ≤ 0`.

In Lean: `cases s <;> cases t`, then case split `a < A`, `a = A`, `a > A` and the same for `b`; the identities as in `pairGain_partH`
(`field_simp; ring` after generalising the powers). Write `a = a' + 1`, `b = b' + 1` first.

Then (`PairsRatePotential.lean`):
- `gateMean_fac_le : 2 ≤ q → 0 ≤ θ → gateMean q (partProd (P.fac θ)) e X ≤ partProd (P.fac θ) X`, from `gateMean_partProd`,
  `fac_pos`, `fac_zero_true` and `gain_nonpos`. (When both ends are in one part, `gateMean` is the identity.)
- `gateMean_h : gateMean q (SLab.h q) e X = X.h q` (inside `pairMean_h`), `gateMean_mono_parts` (as `pairMean_mono_parts`, one gate),
  `gateMean_powParts_le : 0 ≤ a → gateMean q (powParts q a) e X ≤ powParts q a X` (from `hgate` inside `pairMean_powParts_le`).

Edit `PairsRelative/Process.lean`: move out of the proof of `exists_iterate_le`, as named statements for a given `P`, the function
`cutPot q P η₁ θ : SLab n → ℝ` (there `J`), with `Λ = 1 + 2 P.B`, `z = e Λ`, and
- `cutPot_le` (there `hJΛ`): `0 ≤ θ → θ ≤ 1 → cutPot θ Y ≤ Λ ^ Y.parts * Y.h q`;
- `pairMean_cutPot_le` (`hJ1`): `pairMean q (cutPot θ) Y ≤ cutPot (θ * (1 - κ / n)) Y`;
- `powParts_one_le_cutPot` (second half of `hend`): `powParts q 1 Y ≤ cutPot 1 Y`;
- `cutPot_le_exp` (`hbegin`): `cutPot θ Y ≤ exp (2 * P.B * θ * n) * Y.h q + z * exp (-(η₁ * n)) * powParts q (z - 1) Y` for `0 ≤ θ`.

If editing `Process.lean` is not wanted, copy these into `PairsRatePotential.lean`; the field `gain_nonpos` cannot be avoided.

New: `gateMean_cutPot_le : 0 ≤ θ → θ ≤ 1 → gateMean q (cutPot θ) e X ≤ cutPot θ X`. If `X.parts ≤ η₁ n`: the number of parts does not increase, so the
first case applies everywhere, and `gateMean_fac_le` divided by `1 + θ`. Otherwise `cutPot θ Y ≤ Λ^(parts X) h(Y)` for `parts Y ≤ parts X`,
and `gateMean_h`.

### 2.2 The operator R (`PairsRate.lean`)

`roughMean_mono`, `gateMean_le_iSup`, `iSup_gateMean_le` are proved in `PairsDefs.lean`. Add, for `0 ≤ ε ≤ 1`, `2 ≤ n`:
- `roughMean_h : R h = h`; `roughMean_add_mul_le : 0 ≤ c → 0 ≤ d → R (fun Y => c * G Y + d * G' Y) X ≤ c * R G X + d * R G' X`;
  the same for iterates `R^[k]` (induction, with monotonicity); `R` keeps nonnegative functions nonnegative.

**Lemma 7.** Let `F : ℕ → SLab n → ℝ`, `0 ≤ F j`, `M (F j) ≤ F (j+1)`, `gate_e (F j) ≤ F j`. With `ρ = (1+ε)/2`, for all `i j`:
`R^[i] (F 0) X ≤ F j X + ρ^i * 2^j * F 0 X`.
Proof. Induction on `i`, for all `j`; use `Function.iterate_succ_apply'`. For `i = 0`: `2^j ≥ 1`. Step, `j ≥ 1`: the hypothesis for `(i, j-1)` in the mean gives
`M(R^i F₀) ≤ F_j + ρ^i 2^(j-1) F₀` (`M F₀ ≤ F₀`, as no gate raises it); the hypothesis for `(i, j)` in the supremum gives
`≤ F_j + ρ^i 2^j F₀`. Weighted sum: `(1-ε)/2 + ε = ρ`. Step, `j = 0`: `R^(i+1) F₀ ≤ F₀`.

**Powers.** For `a ≥ 0` and `ε ≤ 1/5`, with `F_j = powParts q (a r^j)`, `r = 1 - pPrime q / N`, `i = 2j`, `ρ ≤ 3/5`, `2ρ² ≤ 0.72`:
`R^[2j] (powParts q a) ≤ powParts q (a r^j) + 0.72^j powParts q a`, and `powParts q a X ≤ (1+a)^N X.h q`. Hence: for `a ≥ 0`, `s > 0` there is
`C : ℕ` (from `a`, `s`, `q`) such that for all `N ≥ 2`
`R^[2 * (C * N)] (powParts q a) X ≤ powParts q s X + exp (-N) * X.h q`.
Choose `C` with `a exp(-pPrime q * C) ≤ s` and `0.72^C (1+a) ≤ exp(-1)`.

### 2.3 Proof of `RoughRate`

Constants in this order (`q, η, δ` given):
1. `δ' = η/(8(1+η))`, `κ = (1-δ') κ*`. Then `κ(1-δ')(1+η) ≥ κ*(1+η/2)`, because `(1-δ')²(1+η) ≥ (1-2δ')(1+η) = 1 + 3η/4`. `κ'` between `κ` and `κ*`.
2. `P : PartWeight q κ'` (`exists_partWeight`), `η₁` from `exists_pairMean_fac_le`, `Λ`, `z`.
3. `ε ≤ 1/5` with `1 + ε ≤ 2^(δ'/2)` (real power).
4. `C₂` for `(a, s) = (15, 1)`; `Cₐ` for `(a, s) = (z-1, η₁/2)`.
5. `N₀`, below.

Let `m = 2T - 2(Cₐ + C₂)N` (for `N ≥ N₀` it is `≥ 0`), `j = ⌊(1-δ')m⌋`, `θ_j = (1-κ/N)^j`. Order of the phases: `R^[2T] = R^[2CₐN] ∘ R^[m] ∘ R^[2C₂N]`.
- `R^[2C₂N] (powParts 15) ≤ powParts 1 + e^(-N) h ≤ cutPot 1 + e^(-N) h`.
- Lemma 7 with `F_j = cutPot ((1-κ/N)^j)`: `R^[m] (cutPot 1) ≤ cutPot θ_j + ρ^m 2^j Λ^N h`. As `m - j ≥ δ' m`,
  `ρ^m 2^j = (1+ε)^m 2^(-(m-j)) ≤ 2^(-δ'm/2)`. For `m ≥ C'N` with `C' δ' (log 2)/2 ≥ 1 + log Λ` this gives `ρ^m 2^j Λ^N ≤ e^(-N)`.
- `cutPot θ_j ≤ exp(2 P.B N θ_j) h + z e^(-η₁N) powParts(z-1)`.
- `R^[2CₐN] (powParts (z-1)) ≤ powParts(η₁/2) + e^(-N) h ≤ (e^(η₁N/2) + 1) h`.

Sum: `R^[2T] (powParts 15) X ≤ [exp(2 P.B N θ_j) + z e^(-η₁N) (e^(η₁N/2) + 1) + 2 e^(-N)] X.h q`.

`N₀`: from `T ≥ pairCount`, `2T ≥ (1+η) N log N / κ*`, so `κ j / N ≥ κ(1-δ')(1+η) log N / κ* - C'' ≥ (1+η/2) log N - C''` with
`C'' = κ (2(Cₐ+C₂) + 1)`. So `N θ_j ≤ N exp(-κ j/N) ≤ e^(C'') N^(-η/2)`. All bounds are monotone in `T`, so `N₀` does not depend on `T`: ask that
`(1+η) N log N/κ* ≥ (2(Cₐ+C₂) + C') N`, that `exp(2 P.B e^(C'') N^(-η/2)) ≤ 1 + δ/2`, and that the other terms are `≤ δ/2`.
Models for the limits: `exists_powParts_le_of_poly` in `Count.lean`.

### 2.4 `UntouchedMoments` (`PairsRateMoments.lean`)

For `W : Finset (Fin n)`, `b = |W|`: `(randomEdges …).mean (fun S => if W ⊆ untouched S then 1 else 0) = c_b^T`, `c_b = (n-b)(n-b-1)/(n(n-1))`.
Induction on `T` with `mean_concat_cons`; `W ⊆ untouched (e::S)` iff `e` misses `W` and `W ⊆ untouched S`; one edge misses `W` with probability `c_b`
(`sum_edge`, or the number of ordered pairs of distinct elements of `Wᶜ`). And `0 ≤ c_b ≤ (1-b/n)² ≤ exp(-2b/n)`. (`b = n`: real
subtraction gives `c_n = 0`. `b = n-1`: also 0.) So `P(W ⊆ Z) ≤ exp(-2T/n)^b`.
- (i) `|Z| = ∑ k, 1({k} ⊆ Z)`.
- (ii) `Q^|Z ∩ Z'| = ∑ W, (Q-1)^|W| 1(W ⊆ Z) 1(W ⊆ Z')`: `Finset.sum_pow_mul_eq_add_pow` on the powerset of `Z ∩ Z'`. Then with `u = exp(-2T/n)`:
  `∑ W, (Q-1)^|W| P(W ⊆ Z)² ≤ ∑ W, ((Q-1) u²)^|W| = (1 + (Q-1)u²)^n ≤ exp(n(Q-1)u²)`, `u² = exp(-4T/n)`.

## 3. Part Cover: `CoverTV`

### 3.1 Covering probabilities (`PairsCoverCount.lean`)

`N` sites, `β = 1 - 2/N`, `κ₀ = 2/N`, `U \ e = (U.erase e.1.1).erase e.1.2`. Operators on `Finset (Fin N) → ℝ`:

    hit f U = E_e f(U \ e)       miss v f U = E_e 1(v ∉ e) f(U \ e)       touch v f U = E_e 1(v ∈ e) f(U \ e)
    p k = hit^[k] (fun U => if U = ∅ then 1 else 0)

`Covers U []` is `U = ∅`, `Covers U (e::S)` is `Covers (U \ e) S`. `Covers U S ↔ Disjoint U (untouched S)`; for `U = univ`: `↔ untouched S = ∅`.
- (a) `(randomEdges …k).mean (fun S => if Covers U S then 1 else 0) = p k U`. In particular `coverMass (randomEdges …T) = p T univ`.
- (b) `0 ≤ p k U ≤ 1`; `U ⊆ U' → p k U' ≤ p k U`; `p k U ≤ p (k+1) U` (induction; for `k = 0`, `U = ∅` both are 1).
- (c) `(k + 1 - |U|) p (k+1) U ≤ (k+1) p k U`. Induction on `k`. For `k = 0`: if `U ≠ ∅` the left side is `≤ 0`. Step:
  `(k+2-|U|) p_{k+2}(U) = E_e (k+1-|U\e|) p_{k+1}(U\e) + E_e (1+|U\e|-|U|) p_{k+1}(U\e)`. The first sum is `≤ (k+1) p_{k+1}(U)`. In the second, the bracket
  is 1 if `e` misses `U`, and otherwise `≤ 0`; so it is `≤ p_{k+1}(U)`.
  Consequence: `|U| ≤ ε(k+1)` implies `(1-ε) p (k+1) U ≤ p k U`.
- (d) For `f ≥ 0` antitone and `v ∉ W`: `β^|W| (miss v)^[k] f W ≤ β^k hit^[k] f W`. Induction on `k`, first gate split off. With `g = hit^[k-1] f`
  (nonnegative, antitone) one needs `E_e 1(v∉e) β^(|W|-|W\e|) g(W\e) ≤ β E_e g(W\e)`. If `e` meets `W`, then `β^(|W|-|W\e|) ≤ β`; the terms with `v ∈ e` are
  left over on the right and are `≥ β P(v ∈ e, e meets W) g(W)`. If `e` misses `W`, both sides have `g(W)`. With `A = P(e misses W and v)`,
  `B = P(e misses W)`: enough is `A ≤ βB + β(κ₀ - (B - A))`, that is `A(1-β) ≤ βκ₀`, that is `A ≤ β`, true.
  Used: `P(v ∈ e) = κ₀`, `P(v ∉ e) = β`.
- (e) For `u ∉ W`: `p k W ≤ p k (insert u W) + (miss u)^[k] p₀ W`. Induction: if `u ∈ e`, `(insert u W) \ e = W \ e`; if not, the hypothesis for `W \ e`.
- (f) If `T ≥ N + 1` and `2 β^(T-1-N) ≤ 1/2`, then for `u ≠ y`: `p (T-1) (univ \ {u,y}) ≤ 2 p T univ`. Use (e) twice. Both error terms are
  `≤ β^(T-1-N) p (T-1) (univ \ {u,y})` by (d) and (b). Then `p (T-1) univ ≤ p T univ`.

### 3.2 Good lists (`PairsCoverCount.lean`)

`GoodList ε U [] = True`, `GoodList ε U (e::S) = (|U| ≤ ε(|S|+1) ∧ GoodList ε (U \ e) S)`.
`late J U [] = 0`, `late J U (e::S) = (if |S|+1 ≤ J then |U ∩ {e.1.1, e.1.2}| / (|S|+1) else 0) + late J (U \ e) S`.
- (g) `Covers U S`, `|S| ≤ J` imply `|U| ≤ |S| late J U S` (induction: `|U| = |U ∩ e| + |U \ e|`, `1/|S| ≥ 1/(|S|+1)`).
- (h) `Covers U S`, `late J U S ≤ ε`, `N ≤ ε(J+1)` imply `GoodList ε U S`. Induction: if `|S|+1 > J` then `|U| ≤ N ≤ ε(J+1) ≤ ε(|S|+1)`; otherwise (g) for
  `e::S`. And `late J (U \ e) S ≤ late J U (e::S)`.
- (i) Let `t k U` be the mean of `1(Covers U S) late J U S` over `k` pairs. Then
  `t (k+1) U = E_e [ (if k+1 ≤ J then |U∩e|/(k+1) else 0) p k (U\e) + t k (U\e) ]`, `t 0 = 0`. For `u ∈ U` and `1 ≤ j ≤ k` put
  `ψ k j u (W) = (miss u)^[k-j] (touch u (p (j-1))) W`, with `W = U.erase u`. Claim: `t k U = ∑ u ∈ U, ∑ j ∈ Icc 1 (min k J), (1/j) ψ k j u (U.erase u)`.
  Induction on `k`. Used: `u ∈ U \ e ↔ u ∈ U ∧ u ∉ e`; `(U \ e).erase u = (U.erase u) \ e`; if `u ∈ e` then `U \ e = (U.erase u) \ e`;
  `|U ∩ e| = ∑ u ∈ U, 1(u ∈ e)`.
- (j) `ψ T j u W ≤ β^(T-j) β^(-|W|) (touch u (p (T-1))) W` for `u ∉ W`: (d) with `f = touch u (p (j-1))`, and `hit^[k] (touch u g) = touch u (hit^[k] g)`, since the
  gates are independent and `(W\e)\e' = (W\e')\e`. At `W = univ.erase u`, `e = {u,y}`: `W \ e = univ \ {u,y}`, so by (f)
  `touch u (p (T-1)) W ≤ 2 κ₀ p T univ`.
- (k) With `J = ⌊T/2⌋` and `T - J ≥ N`: `t T univ ≤ N (∑_{j≤J} 1/j) β^(T-J-N) 2κ₀ p T univ ≤ 4(1 + log T) exp(2 - T/N) p T univ`
  (`harmonic_le_one_add_log`; `β ≤ exp(-2/N)`, `T - J - N ≥ T/2 - N`).
- (l) **Bad lists.** By (h) and Markov: if `T ≥ 2N/ε`, `T ≥ 2N + 2` and `2β^(T-1-N) ≤ 1/2`, then the mean of `1(Covers univ S) 1(¬ GoodList ε univ S)` is
  `≤ ξ p T univ`, `ξ = (4 e²/ε)(1 + log T) exp(-T/N)`.
- (m) If `T ≥ pairCount q η N`, `τ = T/N` satisfies `τ ≥ (log N)/4`, so `log T = log N + log τ ≤ 5τ`, and `(1+5τ)e^(-τ) ≤ 10 e^(-τ/2) ≤ 10 N^(-1/8)`. So
  `ξ ≤ (40 e²/ε) N^(-1/8)` for all `N ≥ N₁(q, ε)`, which also gives the side conditions.

### 3.3 The process along good lists (`PairsCover.lean`)

`open private tilt tilt_append tilt_mono tilt_const_mul tilt_add tilt_h mean_tilt mean_mul_const den_pos kernel_eq from
Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks`, `open private final_le from Misc.Designs.Sharpenings.PairsRelative.Proof`.

**Lemma 5.** `G ≥ 0`, `0 ≤ ε ≤ 1`. For all `k, U, X`:
`(randomEdges …k).mean (fun S => if Covers U S ∧ GoodList ε U S then tilt q G S X else 0) ≤ p k U * R^[k] G X`.
Induction on `k`; the first element of the list is the first gate, `tilt q G (e::S) X = gateMean q (tilt q G S) e X` (see `mean_randomEdges_tilt`). If `|U| > ε(k+1)`
the left side is 0. Otherwise it is `≤ E_e p k (U\e) gate_e B`, `B = R^[k] G`. Put `m = (1-ε) p (k+1) U`. By (b), (c), `p k (U\e) ≥ p k U ≥ m`. So
`E_e p k (U\e) gate_e B = m M B + E_e (p k (U\e) - m) gate_e B ≤ m M B + (p (k+1) U - m) sup_e gate_e B = p (k+1) U * R B`.

**Two halves.** `X₀ = randomEdges (unifW N) … T`, `c = coverMass X₀ = p T univ > 0`, `Xc = condCover X₀ hc`. By `tilt_append` and Lemma 5 twice, for `G ≥ 0`:
`Xc.mean fun S' => Xc.mean fun S => 1(S' good) 1(S good) tilt q G (S' ++ S) X ≤ R^[2T] G X`.

**Reversal.** `(randomEdges w h0 h1 T).mean (fun S => f S.reverse) = (randomEdges w h0 h1 T).mean f` for every `f`: induction on `T`, taking off the first
gate on one side and the last on the other (`List.replicate_succ'`, `mean_append`). As `untouched S.reverse = untouched S`, also
`Xc.rev.mean f = Xc.mean f`, so `labelKernel q Xc.rev = labelKernel q Xc`, and the second inequality of `CoverTV` is the first one.

**Return probability.** `K_L σ τ = schedKernel q (L.map toGate) σ τ`, `L σ τ = labelKernel q Xc σ τ = Xc.mean K_S σ τ`, `Π = sectorKernel q`,
`k₁ σ τ = Xc.mean (1(S good) K_{S.reverse} σ τ)`, `k₂ σ τ = Xc.mean (1(S good) K_S σ τ)`. Then `0 ≤ k₁, k₂ ≤ L` (for `k₁` by reversal), all vanish between
different sectors, and the rows of `k₁`, `k₂` have sum `P(good) ≥ 1 - ξ`. For `τ` in the sector of `σ`: `Π σ τ = piWeight τ / m`, `m = sectorMass`. By `sched_balance`,
`k₂ σ τ / Π σ τ = (m / piWeight σ) Xc.mean (1(S' good) K_{S'.reverse} τ σ)`. Multiplying kernels, and with `kernel_eq`, `SLab.init_h`:

    ∑ τ, k₁ k₂ / Π (σ,τ) = Xc.mean_{S'} Xc.mean_S 1(S good) 1(S' good) tilt q (fun Y => sectorMass N q (parity σ) * Y.g σ) (S' ++ S) (init σ) / h(init σ).

By `final_le` with `lam = 1`, `U = ∅`, the function is `≤ powParts q 15` on states with the sign of `init σ`; `tilt_mono` needs only those.
Two halves and `RoughRate` give `∑ τ, k₁ k₂ / Π ≤ 1 + δ₁`.

**Total variation.** `k = min(k₁, k₂)`: `k ≤ L`, `k² ≤ k₁k₂`, `k ≥ k₁ + k₂ - L`, so its rows have sum `≥ 1 - 2ξ`. Cauchy–Schwarz with weight `Π`:

    (∑ τ, max (Π - L) 0)² ≤ (∑ τ, |Π - k|)² ≤ ∑ τ, (Π - k)²/Π = 1 - 2 ∑ k + ∑ k²/Π ≤ δ₁ + 4ξ.

Model: `sum_pos_sector_sub_le_of_return` in `MatchingsReturn.lean` (not usable directly, since `k₁`, `k₂` are not stochastic).

**`CoverTV`.** `δ₁ = δ²/2`; `RoughRate` gives `ε` and `N₀`; then `N` so large that `4ξ ≤ δ²/2` (m).

### 3.4 `ListRestriction` (`PairsCoverRestrict.lean`)

First, for all `f` and `T`:

    (randomEdges (unifW n) …T).mean (fun S => if (∀ e ∈ S, ∃ e', mapEdge s e' = e) then f S else 0)
      = (N(N-1)/(n(n-1)))^T * (randomEdges (unifW N) …T).mean (fun S => f (S.map (mapEdge s))).

Induction on `T` with `mean_concat_cons`: `∑ e, unifW n e * (if e ∈ range then F e else 0) = ∑ e', unifW n (mapEdge s e') * F (mapEdge s e')`
(`mapEdge s` is injective), and `1/(n(n-1)) = N(N-1)/(n(n-1)) * 1/(N(N-1))`; `n ≥ N ≥ 2` from the embedding. Then apply it to
`fun S => if untouched S = (univ.map s)ᶜ then f S else 0`. If `untouched S = (univ.map s)ᶜ`, both ends of each edge of `S` are in the range of `s`, so
`S` has only edges `mapEdge s e'`. And `untouched (S'.map (mapEdge s)) = (univ.map s)ᶜ ↔ untouched S' = ∅`.

## 4. Part Final: `RestrictedAdvantage` (`PairsFinalRestrict.lean`)

`embedBlock s` is multiplicative, sends 1 to 1, sends unitaries to unitaries, and is continuous: from `embedBlock_eq_embedRegion s hB` with `B = univ.map s`
(`BlockAsRegion.lean`) and `embedRegion_mul`, `embedRegion_one`, `embedRegion_mem_unitary`, `continuous_embedRegion` (`Averages/Region.lean`). With `embedGate_mapEdge_eq`:
`circuit (fun i => mapEdge s (S i)) g = embedBlock s (circuit S g)`. To pass from `(S.map (mapEdge s)).get` to `mapEdge s ∘ S.get` (other type of the length) use
`integral_congr_length` (private in `Strong/Additive/SecondMoments/Trees/DesignLower.lean`; copy the five lines, do not import a tree file).

**Restricted experiment.** `siteEquiv s : Reg n q ≃ Reg N q × (OutSite s → Fin q)`. Let `ε₀ : Reg n q × α ≃ Reg N q × ((OutSite s → Fin q) × α)`,
`ε₀ = ((siteEquiv s).prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)`, and
`x' : Experiment N q ((OutSite s → Fin q) × α)` with `ρ, V, E` reindexed by `ε₀` (`Matrix.reindex`; positivity `PosSemidef.submatrix`, trace `Matrix.trace_submatrix_equiv`
or `Fintype.sum_equiv`, unitarity `Rqc.reindex_mem_unitary`). `embedBlock s U ⊗ₖ 1` becomes `U ⊗ₖ 1` (from `embedBlock_apply'`), so
`accept fwd fwd x (embedBlock s U) = accept fwd fwd x' U`.
Hence `circAcc x (S.map (mapEdge s)) = circAcc x' S`, `embAcc x s = haarAcc x'`, and the left side of `RestrictedAdvantage` is
`X.advantage fwd fwd x'`. Apply `advantage_same_le_labelKernel` (it needs `[NeZero q]`; `2 ≤ N`). The extra term is 0: `EveryTouched S.get ↔ untouched S = ∅`. The type
`(OutSite s → Fin q) × α` is in `Type`, as needed.

## 5. Part Final: `IdentityHiding` (`PairsFinalHiding.lean`)

`K = (Reg n q × Reg n q) × (Reg n q × Reg n q)` is the index of Choi matrices: `k = (outputs of the two copies, inputs of the two copies)`.
`D = qⁿ`, `r = (q⁻¹)^(n/2)`.

**5.1 The functional.** For `E'` with `0 ≤ E'` let `val x E' : Matrix K K ℂ →ₗ[ℝ] ℝ`,
`J ↦ (E' * outMap (Nfam x.V) x.ρ true (kap fwd fwd) J).trace.re`.
- `J.PosSemidef → 0 ≤ val x E' J` (`outMap_posSemidef`, `Rqc.re_trace_mul_nonneg`), and `val x x.E J ≤ val x 1 J` (`E_le_one`).
- `val x 1 1 ≤ q^(2n)`: `1 = mp Xchoi (fun _ τ => q^(2n) piWeight τ)` (`sum_Qop` twice, `Qop_trace`, `qCoeff_Xchoi`), and `kernelVal_one_le_cols` with
  `F = q^(2n)` (`∑ σ, piWeight σ = 1`). `mpL` is private; `mpL Xchoi w` is `mp Xchoi w` by `rfl`.
- **Cauchy–Schwarz**: `J` Hermitian: `(val x x.E J)² ≤ q^(2n) val x 1 (J * J)`. For real `s`, `(J - s)²` is positive semidefinite, so
  `0 ≤ val x x.E (J*J) - 2 s val x x.E J + s² val x x.E 1`. With `v₁ = val x x.E 1 ≤ q^(2n)`: `discrim_le_zero`, or `s = val x x.E J / q^(2n)` after replacing `v₁` by its bound.
- For continuous `Ψ : G → Matrix`, `μ` a probability measure: `∫ g, accept fwd fwd x (Ψ g) ∂μ = val x x.E (choi2 fun F => ∫ g, F (Ψ g) ∂μ)`: `avg_output`, then the
  integral commutes with the finite sum of the trace. Model: the proof of `kernelVal_haar`.

**5.2 Extension by the identity.** `s : Fin N ↪ Fin n`. `res : K_n → K_N` restricts all four configurations to `s`; `idOff s k = 1` if output equals input at every
`o : OutSite s` in both copies, else 0. `ext s J = Matrix.of fun k l => J (res k) (res l) * idOff s k * idOff s l`. It is linear in `J`, and positive semidefinite if `J` is: it is
`Δ * J.submatrix res res * Δᴴ`, `Δ = diagonal (idOff s)`. By `embedBlock_apply'`:
`choi2 (fun F => ∫ U, F (embedBlock s U) ∂haar) = ext s (choi2 (fun F => ∫ U, F U ∂haar))`.

**5.3 The explicit matrix.** On `N ≥ 2` sites let `w₀ σ τ = if parity σ = parity τ then 2 piWeight τ else 0`.
- By `SLab.sectorMass_eq` (`sectorMass = (1 + parity q⁻ᴺ)/2`), `w₀ = (1 + parity σ q⁻ᴺ) sectorKernel`. So `(1 + q⁻ᴺ) sectorKernel - w₀ ≥ 0` and
  `w₀ - (1 - q⁻ᴺ) sectorKernel ≥ 0` entrywise, and by `posSemidef_measurePrepare` the corresponding combinations of `mp Xchoi _` are positive semidefinite.
- The Haar Choi matrix is `mp Xchoi sectorKernel` (`haarMoment_Xchoi`, `haarMoment_eq`).
- `2 · 1(parity σ = parity τ) = 1 + parity σ parity τ`, `sum_Qop` and `sum_parity_Qop` give
  `mp Xchoi w₀ k l = q^(-2N) (1(k = l) + 1(k = swap l))`, `swap` exchanging the two copies in the outputs and in the inputs.

For `Z : Finset (Fin n)` define on `n` sites, with `N = n - |Z|`,

    offMat Z k l = q^(-2N) ( ∏ v, a Z v (k at v) (l at v) + ∏ v, b Z v (k at v) (l at v) ),

where a site value is `t = ((o₁,o₂),(i₁,i₂))`, `ω t = 1(o₁ = i₁ ∧ o₂ = i₂)`, and `a Z v = b Z v = ω(t) ω(t')` for `v ∈ Z`; `a Z v = 1(t = t')`,
`b Z v = 1(t = swap t')` for `v ∉ Z`. For `s` with range `Zᶜ`: `offMat Z = ext s (mp Xchoi w₀)`. For `Z = ∅` take `s = Function.Embedding.refl`, or
`siteOf ∅` together with `offAcc x ∅ = haarAcc x` (then nothing has to be done twice; that equality is `haarMoment` on relabelled sites; the first choice is simpler,
since `embedBlock (refl) U = U`).

Consequences, for `|Z| ≤ n - 2`:
- (i) `|offAcc x Z - val x x.E (offMat Z)| ≤ q⁻ᴺ`, since `0 ≤ offAcc ≤ 1`; and `|haarAcc x - val x x.E (offMat ∅)| ≤ q⁻ⁿ`.
- (ii) `|val x 1 (offMat Z) - 1| ≤ q⁻ᴺ` (the same with the effect 1, for which the acceptance probability is 1).

**5.4 Products.** `offMat Z * offMat Z' = q^(-2n) * 2 * q^(4|Z ∩ Z'|) * offMat (Z ∪ Z')`, and `offMat Z` is real and symmetric.
Site by site, with `j = ω ωᵀ`, `S` = the matrix of `swap`: `j j = q² j` (`∑ t, ω t = q²`), `j S = S j = j`, `S S = 1`. So the four products of `∏ a`, `∏ b` are
`q^(2|Z∩Z'|)` times `∏ a (Z∪Z')`, `∏ b`, `∏ b`, `∏ a`. The sum over the middle index is a product of sums over sites: `K ≃ (Fin n → site value)`, then
`Finset.prod_univ_sum` and `Fintype.piFinset_univ` (model: `prodOp_mul`). Exponent:
`-2(n-|Z|) - 2(n-|Z'|) + 2(n-|Z∪Z'|) + 2|Z∩Z'| = -2n + 4|Z∩Z'|`.

**5.5 The second moment.** `J = ∑ i, p i • (offMat (Z i) - offMat ∅)`. By 5.1 and 5.4, with `x_ij = q^(4|Zᵢ∩Zⱼ|)`:

    (val x x.E J)² ≤ q^(2n) val x 1 (J²)
      = ∑ i j, pᵢpⱼ [ 2 x_ij val₁(offMat (Zᵢ∪Zⱼ)) - 2 val₁(offMat Zᵢ) - 2 val₁(offMat Zⱼ) + 2 val₁(offMat ∅) ].

All sets have at most `n/2` elements, so each `val₁` is in `[1-r, 1+r]` by (ii) (`n ≥ 4` gives `n - n/2 ≥ 2`). The bracket is
`≤ 2x(1+r) - 4(1-r) + 2(1+r) = 2(x-1) + (2(x-1) + 8) r`. As `∑ pᵢ ≤ 1` and the sum of `pᵢpⱼ(x_ij - 1)` is `≤ V`: `(val x x.E J)² ≤ 2V + (2V+8) r`.
By (i) the left side of `IdentityHiding` is `≤ |val x x.E J| + 2r`.

## 6. Assembly (`PairsFinal.lean`)

Given `q, η, ε`. `δ = ε/2`; `N₀` from `coverTV roughRate` for `(q, η, δ)`. Let `n` be large, `T ≥ pairCount q η n` (the hypothesis of the statement; `pairCount` is
the same expression up to brackets), `X₀ = randomEdges (unifW n) h0 h1 T`, `x` an experiment. By `ApproxDesign.isWeakDesign_scheduleLaw_iff` and
`wordErrLe_two_of_advantage (fun _ => Query.fwd)` (end of `weakDesignMatchingsSharp`) it is enough that `X₀.advantage fwd fwd x ≤ ε`; the advantage is
`|X₀.mean (circAcc x) - haarAcc x|`. Call `Z` small if `4|Z| ≤ n`. Split

    X₀.mean (circAcc x S - haarAcc x) = X₀.mean 1(untouched S not small) (circAcc x S - haarAcc x)
       + ∑ Z small, X₀.mean 1(untouched S = Z) (circAcc x S - offAcc x Z)
       + X₀.mean 1(untouched S small) (offAcc x (untouched S) - haarAcc x).

1. All values are in `[0,1]`. By Markov and `untouchedMoments` the first term is `≤ 4 exp(-2T/n)`.
2. Fix a small `Z`, `N = |Zᶜ| ≥ 3n/4`, `s = siteOf Z`, `(univ.map s)ᶜ = Z` (`exists_siteOf`). `listRestriction` with `f = circAcc x · - offAcc x Z`, and with `f = 1`.
   Put `Y = randomEdges (unifW N) … T`, `c = (N(N-1)/(n(n-1)))^T`. If `coverMass Y = 0`, the term is 0 (values in `[-1,1]`). Otherwise by `mean_condCover` the term is
   `c coverMass(Y) ((condCover Y).mean (circAcc x (·.map (mapEdge s))) - embAcc x s)`, of absolute value `≤ c coverMass(Y) δ = P(untouched S = Z) δ` by
   `restrictedAdvantage` and `coverTV`. Hypotheses: `N ≥ N₀`; `pairCount q η N ≤ pairCount q η n ≤ T`; `h0`, `h1` for `N` from `unifW_nonneg'` and `sum_unifW`; the
   probability of an untouched site under `condCover` is 0 (`mean_condCover`). Sum over `Z`: `≤ δ`.
3. `identityHiding` with `ι = X₀.Ω`, `p ω = X₀.prob ω * 1(untouched small)`, `Z ω = untouched (X₀.sched ω)` if small, else `∅`. (Then `4|Z ω| ≤ n` always.)
   By `untouchedMoments` with `Q = q⁴`: `V = exp((q⁴-1) n exp(-4T/n)) - 1`; the summands `q^(4|·|) - 1` are `≥ 0`, so dropping large sets only lowers the sum.
4. From `T ≥ pairCount`: `4T/n ≥ (1+η) log n` (since `(q²+1)/(q²-1) ≥ 1`), so `n exp(-4T/n) ≤ n^(-η)` and `exp(-2T/n) ≤ n^(-1/2)`.

Total: `advantage ≤ 4 n^(-1/2) + ε/2 + 2r + √(2V + (2V+8)r)`, `V ≤ exp((q⁴-1) n^(-η)) - 1`, `r = q^(-⌊n/2⌋)`. Everything except `ε/2` tends to 0 as `n → ∞`
with `q, η, ε` fixed, uniformly in `T`. Take the limit of the explicit function of `n` with `Filter.Tendsto` and extract `n₀`.

## 7. Estimated size and risks

Rate about 630 lines, Cover about 730, Final about 660. These are estimates.
- The case split for `gain_nonpos` (2.1) is the longest computation of Part Rate.
- 3.2 (i), (j): finite sums over `u` and `j` with truncation at `J`.
- 3.3: many private lemmas of `JointBlocks.lean`; the kernel conventions (first gate is the head of the list for `tilt`; reversed in `kernel_eq`).
- 5.4: the reindexing of `K` as a product over sites.
