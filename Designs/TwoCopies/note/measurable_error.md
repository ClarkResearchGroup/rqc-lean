# Strong 2-designs in measurable error (2026-12-01)

Question: do the strong additive-error results of this project (`strong_additive.md`, `random_edges.md`,
`unified.md`, `theorem_v.md`, the wall and block-free notes) extend to the *measurable error* of
Parella-Dilme, Barbera-Rodriguez, Oliviero, Mele, "Strong unitary designs in optimal depth and space"
(arXiv:2608.13491v1, 13 Aug 2026), which takes the notion from Schuster, Ma, Lombardi, Brandão, Huang?

Answer: yes, and with nothing lost. In the project the quantity "eps_str" is already the measurable error for `k = 2`.
The only gap was the class of experiments: Lean's `Experiment` allowed only a unitary between the queries and a
two-outcome measurement. Section 3 closes that gap, and `Designs/TwoCopies/MeasurableError/Statement.lean` states the result.

## 1. Error notions in arXiv:2608.13491

Mixed-moment channels: `Phi^(p,q)_E(X) = E_{U~E} (U^{(x)p} (x) Ubar^{(x)q}) X (...)^dag`, `p + q = k`.

* Strong additive error (Sec. II.1): `eps_a = max_{p+q=k} || Phi_E^(p,q) - Phi_H^(p,q) ||_diamond`. Weak: `q = 0`.
  It controls only experiments that make all `k` queries in one parallel call, with the input entangled with a
  reference.
* Strong relative error (Eq. 2): `(1 - eps) Phi_H^(p,q) <=_cp Phi_E^(p,q) <=_cp (1 + eps) Phi_H^(p,q)` for all
  `p + q = k`.
* Measurable error (Eq. 4): `Err_k^full(E) = sup_{s, W} || E_E rho^U_{W,s} - E_H rho^U_{W,s} ||_1`. Here `s` ranges
  over words in `{U, U^dag, U^T, U^*}^k` and `W` over adaptive `k`-slot combs with finite memory. The half-norm
  version is `Err_k = Err_k^full / 2`.

Ordering: a parallel experiment is a special comb, so `eps_a <= Err_k^full`. Relative error `eps` gives full-norm
measurable error at most `2 eps` on same-sign words (their Lemma 6 of Schuster et al.). Relative error cannot hold in
log depth for local Haar circuits (Prop. 3 of Schuster et al.: depth `Omega(n)`). Measurable error is the strongest
notion that log depth allows (Prop. 2: depth `Omega(log n + log k)`).

The paper has no theorem that converts additive error into measurable error or back. What it has for `k = 2`:

* **Prop. 1** (from Schuster et al., Prop. 2): for an ensemble that is invariant under the symmetries used there,
  the mixed-sign half-norm measurable error is `Err_2 = max_{P != I} TV(p_E(.|P), p_H(.|P))`, where
  `p_E(Q|P) = d^{-2} E |tr(Q U P U^dag)|^2` is the Pauli transition kernel.
* **Lemma 3** (composition): mixed-sign security `eps_1` together with a weak relative-error 2-design `eps_2` gives a
  strong 2-design with measurable error `max(eps_1, 2 eps_2)`.
* **Theorem 1**: for the perfect-matching ensemble, `max_P TV(K^T(P,.), pi) <= eta` once
  `T >= C log(n/eta)`. **Theorem 2** composes this with a weak relative design.
* **Theorem 3** gives strong `k`-designs. It glues strong 2-designs (used as the `C`, `D` of Lemma 1) to small
  `k`-designs.

## 2. The project's notion is measurable error

`strong_additive.md` Section 1 defines `eps_str(S)` as the supremum, over two-query experiments, of
`(1/2) || E_S sigma_U - E_H sigma_U ||_1`. Such an experiment has an ancilla `A`, a state `rho` on `S (x) A`, a unitary `V`
between the queries, and query types `Q_1, Q_2 in {U, U^T, U^dag, U^*}`. The note covers general channels and
measurements by dilation. This is exactly `Err_2` (half norm) of the paper for `k = 2`. The project's "strong
additive" is therefore the paper's "measurable error". It is not the paper's "strong additive" (diamond norm of the
moment channels), which is weaker. The two pieces also line up:

* our Theorem 1 (mixed) is their Prop. 1, with equality: `eps_mix = max(tau(S), tau(S^rev))`, where `K_S` is their
  `p_E`;
* our Theorem 1 (same) plus `BlockEquilibration.designCorollary` gives the same-sign sector from relative error,
  as their Lemma 3 and Lemma 6 of Schuster et al. do. We need no convolution with a separate weak design, because the
  windows of the circuit itself have relative error `eps` (`SameTypeWindows`). Our bound is `eps` on the advantage,
  which is the half norm; their bound is `2 eps` in the full norm.

So every "every two-query experiment has advantage `<= eps`" theorem is a bound `Err_2 <= eps` (`Err_2^full <= 2 eps`) in
the paper's sense, **provided** the Lean `Experiment` covers every comb. Lean's `Experiment` has a unitary `V` and a
two-outcome effect `E`. A general comb has a CPTP map between the queries and a POVM with any finite number of
outcomes. The dilation remark of the note had not been formalized. Section 3 formalizes it.

## 3. Reduction of a general comb to an `Experiment` (proof sketch)

A comb `c` (`Comb n q alpha kappa Omega`) has:

* a state `rho` on `Reg (x) alpha`;
* Kraus operators `K_j` (`j in kappa`) with `sum_j K_j^dag K_j = 1`;
* a POVM `{M_o}` (`o in Omega`).

Its outcome law is `P_U(o) = sum_j tr(M_o Y_j rho Y_j^dag)` with `Y_j = (Q_2 U (x) 1) K_j (Q_1 U (x) 1)`. Then
`measErr = TV(E_S P_U, E_H P_U)`. Taking the supremum over POVMs gives half the trace norm. Processing before the
first query is part of `rho`. Processing after the second query is part of `M`. Intermediate measurements with
feed-forward are channels that write the classical record into the ancilla.

**Step 1 (subset sums).** For real numbers `d_o`, `(1/2) sum_o |d_o| <= max(|sum_{o in B+} d_o|, |sum_{o in B-} d_o|)`,
where `B+ = {d_o >= 0}` and `B-` is its complement. So it suffices to bound `|sum_{o in B} d_o|` for every set `B`,
with `d_o = E_S P_U(o) - E_H P_U(o)`. Linearity of expectation needs integrability. It holds because `P_U(o)` is
itself the acceptance probability of an experiment (Step 2 with `B = {o}`), which is continuous on a compact group.

**Step 2 (unitary dilation, `RqcLean/Channel/Dilation.lean`).** Let `W = sum_j K_j (x) |j>`, an isometry from
`Reg (x) alpha` to `Reg (x) alpha (x) kappa` (`W^dag W = sum_j K_j^dag K_j = 1`). On `H (+) K`, with `H = Reg (x) alpha` and
`K = Reg (x) alpha (x) kappa`, the matrix `D = [[0, W^dag], [W, 1 - W W^dag]]` is self-adjoint. Also `D^2 = 1`, because
`W^dag (1 - W W^dag) = 0` and `W W^dag + (1 - W W^dag)^2 = 1`. So `D` is unitary. The sum `H (+) K` is
`Reg (x) (alpha (+) alpha x kappa)`, so `D` is a unitary on the register with ancilla `alpha (+) alpha x kappa`, and every query
`A (x) 1` is block diagonal there.

Take the following experiment:

* input `rho' = rho (+) 0`;
* unitary `D`;
* effect `E' = 0 (+) (M_B (x) 1_kappa)`, with `M_B = sum_{o in B} M_o`.

The effect satisfies `0 <= E' <= 1`, since `1 - E' = 1 (+) ((1 - M_B) (x) 1)` and `1 - M_B = sum_{o not in B} M_o`.

The output is `Y' rho' Y'^dag`, with `Y' = (A_2 (x) 1) D (A_1 (x) 1)`. It equals `0 (+) Z rho Z^dag`, where
`Z = (A_2 (x) 1) W (A_1 (x) 1) = sum_j Y_j (x) |j>`. Hence

`tr(E' Y' rho' Y'^dag) = sum_j tr(M_B Y_j rho Y_j^dag) = sum_{o in B} P_U(o)`

for **every** matrix `U`. So `sum_{o in B} d_o` is the signed advantage of this experiment, and
`|sum_{o in B} d_o| <= sup advantage`.

**Step 3 (converse).** An `Experiment` is a comb with one Kraus operator `V` and the POVM `{E, 1 - E}`. Its
measurable error is `(1/2)(|Delta(E)| + |Delta(1 - E)|) = |Delta(E)|`, which is its advantage (both ensembles are
unitary, so `Delta(1) = 0`).

**Result** (`MeasurableEquivalence`). For every schedule and query pair,
`sup_Experiment advantage = sup_Comb measErr`. For the i.i.d.-edge ensemble of `random_edges.md`, the bound
transfers in the direction needed (`AnnMeasurableReduction`).

Corollaries (`*Meas`; `StrongDesignUniversalMeas` and `StrongDesignBoundedDegreeMeas` are in `Designs/TwoCopies/MeasurableError/Statement.lean`, the others in `Misc/`). Under their stated hypotheses, the theorems below give measurable
error `<= eps` for every two-query comb of any query types, that is `Err_2 <= eps` and `Err_2^full <= 2 eps`:

* `StrongDesignTheorem`;
* `StrongDesignUniversal`;
* `StrongDesignGrid`;
* `StrongDesignBoundedDegree`;
* `StrongDesignWall`;
* `StrongDesignBlockFree`;
* `StrongDesignExpansion`;
* `StrongDesignHypercube`;
* `StrongDesignRandomEdge`.

## 4. What does not follow

* `k > 2`: the paper's Theorem 3 gets strong `k`-designs in measurable error by gluing strong 2-designs (`C`, `D` in
  its Lemma 1) onto small `k`-designs. Our 2-design theorems supply the `C`, `D` of that construction in the
  required error notion. This strong gluing lemma (Lemma 8 of their Ref. [32], Lemma 1 of Schuster et
  al.) is not formalized; only the ordinary gluing of two overlapping Haar twirls is
  (`RqcLean/Haar/Weingarten/{Gluing, GluingLower}.lean`). The repository has strong `k`-designs for every `k >= 2` by
  another route: `SweepSharpDesign`, which turns a strong 2-design count for sweeps of a graph into a `k`-design count,
  and `PeriodicDesign` for a repeated sweep (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`), and
  `MatchingDesign` for random matchings (`Results/Strong/Additive/HigherMoments/Matchings.lean`). They are stated with
  `IsStrongDesign` (`Results/Definitions/Designs.lean`), which allows adaptive experiments with a memory, channels
  between the queries, any final measurement and all four query types.
* Their Theorem 1, for the perfect-matching ensemble at depth `C log(n/eta)`, is a separate result. Compare
  `RandomMatchings` (`theorem_v.md`), which bounds the voter quantity `alpha` for uniformly random perfect-matching
  layers, and `TwoDesignMatchings` (`Results/Strong/Additive/SecondMoments/Matchings.lean`): `136 log(2n/eps)` layers of
  random maximum matchings form a strong 2-design.
