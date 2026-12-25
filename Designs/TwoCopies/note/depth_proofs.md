# Strong additive 2-designs: detailed proofs for formalization (Theorems 3a, 3b, 4)

Companion to strong_additive.md. Every step is a finite computation, a statement about finite graphs, or an
induction over the gate list. Contents:
- Section 1: the model as a finite product space. Section 2: the independence step (Lemma I).
- Section 3: Theorem 3a. Proof A needs no independence step. For R >= 3.9 n its bound is better than the one
  stated in strong_additive.md, alpha <= exp(-R/23) for R >= (10/3) n. That one comes from a Hoeffding bound for the
  conflict-indexed walk, which is not in this file ("Proof B" in `Notes/second_moments_collected_proofs.md`).
- Section 4: Lemma 3 and Theorem 3b with all the arithmetic, and an elementary variant 3b' with rational constants that
  needs neither Hoeffding's inequality nor exp/log.
- Section 5: Theorem 4 by a single Lyapunov function on subsets (no epochs, stopping times, Ville's inequality or
  moment generating functions). The statement has one constant instead of two.
- Section 6: what kind of statement each lemma is.
Status: Theorems 3a, 3b, 3b' and 4 are proved in Lean, in `Misc/Designs/StrongDesign/` (statements in
`DepthStatement.lean`, proofs in `Theorem3a.lean`, `Theorem3b.lean`, `Theorem4.lean`); the Lean statement of Theorem 4
leaves its constant c(q, Delta, mult) unspecified. They are superseded: the core criteria replace Theorems 3a, 3b and
3b', and Theorem W of unified.md replaces Theorem 4.
Notation: Sites: x, y, z; root: o. Times: t; windows: k; conflict indices: m; radii: r; generic indices: i, h.
Coin values: beta. drift = 2p - 1; tol = target probability; mult = multiplicity bound; Ly = Lyapunov function.

## 1. Model
Parameters: an integer n >= 2; sites [n]; a real number q >= 2 (only p matters).
    p := q^2/(q^2+1),   1 - p = 1/(q^2+1),   p/(1-p) = q^2,
    drift := 2p - 1 = (q^2-1)/(q^2+1), so 3/5 <= drift < 1,
    eta := 2q/(q^2+1), so 0 < eta <= 4/5.
A gate is a 2-element subset of [n]. A gate list is a finite sequence B = (e_1, ..., e_len).

step. For V a subset of [n], a gate e and beta in {0,1}:
    step(V, e, beta) := V            if |V cap e| != 1,
                        V union e    if |V cap e| = 1 and beta = 1   ("won"),
                        V minus e    if |V cap e| = 1 and beta = 0   ("lost").
e is a conflict at V if |V cap e| = 1. V is absorbed if V is empty or V = [n]. An absorbed set has no conflicts.

Paths. A B-path from V is a sequence (v_0, ..., v_len) with v_0 = V and v_t = step(v_{t-1}, e_t, beta) for some beta.
Its conflict times are the t at which e_t is a conflict at v_{t-1}. A site changes membership between v_{t-1} and v_t
only if t is a conflict time and the site belongs to e_t. If v_{t-1} is absorbed then v_t = v_{t-1}.

Runs. For omega in {0,1}^len: V_0 := V, V_t := step(V_{t-1}, e_t, omega_t). run(B, V, omega) := V_len.
wt(omega) := prod_t p^{omega_t} (1-p)^{1-omega_t}; Pr[A] := sum of wt over A; E[F] := sum_omega wt(omega) F(omega).
For one coin, E_beta[F(beta)] := p F(1) + (1-p) F(0).

(Comp) If B = B' B'' and omega = (omega', omega''), then run(B, V, omega) = run(B'', run(B', V, omega'), omega'') and
wt(omega) = wt(omega') wt(omega''). Hence E[F(run(B, V, .))] = E[ Phi(run(B', V, .)) ], Phi(V') := E[F(run(B'', V', .))].

alpha(B, V) := Pr[ run(B, V, omega) is not absorbed ];  alpha_y(S) := alpha(S, {y}). (Same as the voter of §3 of
strong_additive.md.)
    (A1) alpha(B B', V) <= alpha(B, V);   (A2) alpha(B' B, V) <= max over V' of alpha(B, V').

Windows. A window is a gate list whose graph ([n], {gates occurring}) is connected. A window decomposition of S with R
windows: gate lists W_0, ..., W_R (possibly empty) and windows B_1, ..., B_R with S = W_0 B_1 W_1 B_2 ... B_R W_R.
(X) If B is a window and V is not absorbed, some gate of B is a conflict at V.

## 2. The independence step (Lemma I)
Conflict-indexed run. Let N >= len(B) and xi in {0,1}^N. V'_0 := V, cc_0 := 0 and, for t = 1..len:
    if e_t is a conflict at V'_{t-1}:  cc_t := cc_{t-1} + 1,  V'_t := step(V'_{t-1}, e_t, xi_{cc_t});
    otherwise:                         cc_t := cc_{t-1},      V'_t := V'_{t-1}.
Use the product measure wt on {0,1}^N.

Lemma I. For every B, V, N >= len(B) and sequence v = (v_0, ..., v_len):
    Pr_{omega in {0,1}^len}[ (V_0, ..., V_len) = v ] = Pr_{xi in {0,1}^N}[ (V'_0, ..., V'_len) = v ].
Proof. If v is not a B-path both sides are 0. Otherwise let t_1 < ... < t_C be its conflict times and beta_i := 1 if
v_{t_i} = v_{t_i - 1} union e_{t_i}, 0 otherwise. In the gate-indexed model {path = v} = {omega_{t_i} = beta_i, i=1..C}; in the
conflict-indexed model it is {xi_i = beta_i, i = 1..C}. Both are cylinders with probability prod_i p^{beta_i}(1-p)^{1-beta_i}. []
Consequence. x_m := 2 xi_m - 1, Sum(m', m) := x_{m'+1} + ... + x_m. The x_m are independent, Pr[x_m = +1] = p, and
    |V'_t| = |V| + Sum(0, cc_t).                                                                      (2.1)

## 3. Theorem 3a
Theorem 3a. If S contains R windows, then for every non-absorbed V_0: alpha(S, V_0) <= q^{n-1-|V_0|} eta^R; in
particular alpha_y(S) <= q^{n-2} eta^R.
Corollary 3a. For 0 < tol <= 1: alpha_y(S) <= tol whenever R >= ((n-2) log q + log(1/tol))/log(1/eta), which holds
whenever R >= 3.11 (n-2) + 4.49 log(1/tol).

Proof A. g(V) := q^{-|V|} if V is not absorbed, 0 if absorbed.
Lemma 3a.1. E_beta[g(step(V, e, beta))] <= g(V); if e is a conflict at V: <= eta g(V). (|V| = s in [1, n-1]:
p q^{-(s+1)} + (1-p) q^{-(s-1)} = q^{-s}(p/q + (1-p) q) = eta q^{-s}.)
Lemma 3a.2. E[g(run(B, V, .))] <= g(V). (Induction with (Comp).)
Lemma 3a.3. If some gate of B is a conflict at V, E[g(run(B, V, .))] <= eta g(V). (Induction: B = (e) B''; if e is a
conflict use 3a.1 and 3a.2; otherwise step(V, e, beta) = V and the conflicting gate is in B''.)
Lemma 3a.4. For every window B and every V: E[g(run(B, V, .))] <= eta g(V). ((X) and 3a.3; absorbed: both 0.)
Conclusion. By (Comp): E[g(run(S, V_0, .))] <= eta^R q^{-|V_0|}; non-absorbed sets have g >= q^{-(n-1)}, so
alpha(S, V_0) <= q^{n-1} E[g(run(S, V_0, .))]. []

## 4. Lemma 3 and Theorem 3b
Lemma 3 (pathwise). Let B be a gate list, V a set, Mt a set of gates such that every gate of Mt occurs in B, every gate
of Mt is a conflict at V, and the gates of Mt are pairwise disjoint. Then every B-path from V has >= |Mt|/2 conflict times.
Proof. For e in Mt let s(e) be its first position in B. phi(e) := s(e) if s(e) is a conflict time; otherwise the endpoints
of e have equal membership in v_{s(e)-1} and different membership in v_0, so there is a conflict time t < s(e) with e_t cap e
nonempty; phi(e) := least such t. phi(e) is a conflict time whose gate meets e; each conflict time is phi(e) for at most
two e (a gate has two endpoints, each site lies in at most one gate of Mt). []

nu_B(V) := the largest |Mt| as in Lemma 3. For a window B and non-absorbed V, nu_B(V) >= 1 by (X).

Setting for 3b. f: {1, ..., floor(n/2)} -> [1, infinity) nondecreasing; Sigma_f := sum_{s=1}^{floor(n/2)} 1/f(s). S has a
window decomposition with windows B_1, ..., B_R such that nu_{B_k}(A) >= f(min(|A|, n-|A|)) for all k and all
non-absorbed A. For an integer b >= 1, H(b) := #{h >= 1 : 2^{h-1} b <= floor(n/2)}; H(b) <= log_2 n.

(H) Hoeffding: independent x_i in {+1,-1}, Pr[x_i = +1] = p, t >= 0: Pr[x_1 + ... + x_k <= drift k - t] <= exp(-t^2/(2k)).

Theorem 3b. For every integer b >= 1 and every V_0: R >= 54 Sigma_f + 14 b + 2 H(b) + 3 implies
alpha(S, V_0) <= 191 n e^{-0.15 b}.
Corollary 3b. For 0 < tol <= 1: R >= 54 Sigma_f + 97 log(n/tol) + 510 implies alpha(S, V_0) <= tol.

Proof. Mmax := ceil(2(n+b)/drift), N := max(len(S), Mmax); conflict-indexed model on {0,1}^N. j(s) := min(s, n-s),
psi(s) := ceil(f(j(s))/2) for 1 <= s <= n-1; psi >= 1 and psi(s) >= f(j(s))/2.
Step 0. On every S-path: if the set at the start of window B_k is not absorbed and has size s, the part of the path inside
B_k has at least psi(s) conflict times (Lemma 3).
Step 1. Good := { Sum(m', m) >= (drift/2)(m - m') - b for all 0 <= m' < m <= Mmax }. For fixed m', k = m - m' >= 1, (H) with
t := (drift/2) k + b gives Pr[Sum(m', m) < (drift/2) k - b] <= exp(-t^2/(2k)), and t^2/(2k) >= drift^2 k/8 + drift b/2.
Union bound: Pr[not Good] <= Mmax e^{-drift b/2}/(e^{drift^2/8} - 1) <= (8 Mmax/drift^2) e^{-drift b/2}.
Numbers (drift >= 3/5, n >= 2, b >= 1): 8/drift^2 <= 200/9; Mmax <= (10/3)(n+b) + 1 <= (11/3)(n+b); e^{-drift b/2} <= e^{-0.3b}.
So Pr[not Good] <= 81.5 (n+b) e^{-0.3 b}. Since b e^{-0.15 b} <= 2.46 and n >= 2: (n+b) e^{-0.3 b} <= 2.23 n e^{-0.15 b}. Hence
    Pr[not Good] <= 191 n e^{-0.15 b}.                                                  (4.1)
Step 2. On Good the path has fewer than Mmax conflict times (else size >= 1 + (drift/2) Mmax - b > n).
Step 3 (band count). C_k := cc at the start of B_k, s_k := size of the set then. For integers lo < hi let I be the set of k
with the set at the start of B_k not absorbed and lo <= s_k < hi; psi_min := min psi(s_k) over I. On Good
    |I| <= 1 + (hi - lo - 1 + b)/((drift/2) psi_min).
(For k_1 < ... < k_w in I, w >= 2: C_{k_w} - C_{k_1} >= (w-1) psi_min; (hi-1) - lo >= s_{k_w} - s_{k_1} = Sum(C_{k_1}, C_{k_w})
>= (drift/2)(w-1) psi_min - b.)
Step 4 (bands). Levels 1 <= s <= n-1. First kind: [1, b) and [n-b+1, n): at most 1 + 4b/drift window starts each. Second
kind, for h >= 1 with U_h := 2^{h-1} b <= floor(n/2): [U_h, min(2U_h, floor(n/2)+1)) and its mirror under s -> n-s: at most
1 + 8 U_h/(drift f(U_h)) each. Every level is covered. U_h/f(U_h) <= 2 sum_{U_h/2 < s <= U_h} 1/f(s), disjoint ranges, so
sum_h U_h/f(U_h) <= 2 Sigma_f. N_alive <= 2[1 + 4b/drift + H(b) + (16/drift) Sigma_f] <= 54 Sigma_f + 14 b + 2 H(b) + 2.
Step 5. If R >= 54 Sigma_f + 14 b + 2 H(b) + 3, on Good some window starts absorbed. alpha <= Pr[not Good]. []
Corollary 3b: b := ceil((20/3) log(191 n/tol)); log 191 <= 5.2523; 2 log_2 n <= 2.886 log(n/tol).

Theorem 3b' (elementary). Same setting, b >= 1: R >= 112 Sigma_f + 28 b + 2 H(b) + 3 implies alpha(S, V_0) <= 49 (n+b) q^{-b}.
Proof. Slope 1/7 in place of drift/2. Tail bound: Pr[Sum(m', m'+k) <= a] <= q^a eta^k (Markov for q^{-Sum}; E q^{-x} = eta).
Good' := { Sum(m', m) >= (m-m')/7 - b for all 0 <= m' < m <= Mmax' }, Mmax' := 7(n+b), N := max(len(S), Mmax').
Step 1'. k = 7i + r, 1 <= r <= 7: Sum < k/7 - b iff Sum <= i - b: probability <= q^{-b} (q eta^7)^i eta^r; q eta^7 < 0.42 for
q >= 2 and eta + ... + eta^7 <= 4, so sum_k <= 7 q^{-b} and Pr[not Good'] <= 7 Mmax' q^{-b} = 49 (n+b) q^{-b}.
Step 2'. On Good' fewer than Mmax' conflict times. Step 3'. |I| <= 1 + 7 (hi - lo - 1 + b)/psi_min.
Step 4'. First kind <= 1 + 14 b each; second kind <= 1 + 28 U_h/f(U_h) each; N_alive <= 112 Sigma_f + 28 b + 2 H(b) + 2. []

## 5. Theorem 4
Setting. G connected graph on [n], maximum degree Delta >= 2, Delta - 1 < q^2. mult >= 1. A G-window is a gate list of
edges of G in which every edge of G occurs at least once and at most mult times. dist, diam, B(o, r) := {z : dist(o,z) <= r}.
Constants:
    lambda := (Delta - 1 + q^2)/2  (Delta - 1 < lambda < q^2, lambda >= 5/2);  mu := (Delta - 1)/lambda;
    gamma := (q^2 - lambda)/(q^2 + 1);  kappa := (1 - mu)/Delta;  rho := gamma kappa/(2 lambda);
    d(j) := Delta mu^j/(lambda - Delta + 1);  j_1 := any integer >= 1 with d(j_1) <= 1/2;  d_1 := d(j_1);
    ballmax := 1 + Delta sum_{i=0}^{j_1 - 1} (Delta - 1)^i;  N_1 := mult Delta ballmax;  pi_1 := p^{N_1};
    c := min( rho, pi_1^{j_1}/(2 j_1) );  Lam := lambda^{diam}.
Theorem 4. Let S = B_1 ... B_R be a concatenation of R G-windows. For every V_0: alpha(S, V_0) <= 2 lambda^{diam} (1 - c)^R.
Corollary 4. alpha <= tol whenever R >= (diam log lambda + log(2/tol))/c.

5.1 Graph lemmas. Fix a root o. (G0) every z != o has a neighbour par(z) with depth one less (least index). depth := dist(o,.).
(G1) |depth(x) - depth(y)| <= 1 on edges. w_z := lambda^{-depth(z)}; w_x <= lambda w_y on edges.
desc_i(x) := {z : depth(z) = depth(x) + i, par^i(z) = x}.
(G2) x != o has <= Delta - 1 children; root <= Delta. |desc_i(x)| <= (Delta-1)^i; #depth i <= Delta (Delta-1)^{i-1};
|B(o, r)| <= 1 + Delta sum_{i<r} (Delta-1)^i.
(G3) For x != o: sum_i sum_{z in desc_i(x)} w_z <= w_x/(1 - mu).
(G4) D_o(V) := sum_{z not in V} w_z. D_o([n]) = 0; D_o(V) >= 1 if o not in V; D_o(V) >= lambda^{-diam} if V != [n];
B(o, j) in V implies D_o(V) <= d(j).
Lemma 5.1. o in V, V != [n]. Tops(V) := {x not in V : par(x) in V}. (a) every z not in V is in desc_i(x) for some top x.
(b) D_o(V) <= (1/(1-mu)) sum_{tops} w_x. (c) Mt(V) := one top per parent (least index): sum_{Mt} w_x >= (1/Delta) sum_{tops} w_x
>= kappa D_o(V). (d) edges {x, par(x)}, x in Mt(V), pairwise disjoint conflicts at V with min weight w_x.
Lemma 5.2 (drift). e = {x,y} edge. Not a conflict: D_o unchanged. Conflict: E_beta[D_o(step)] <= D_o(V) - gamma min(w_x, w_y).
(x in V, y not: E = D_o - p w_y + (1-p) w_x; case w_x <= w_y: <= -(2p-1) w_x <= -gamma w_x; case w_y < w_x <= lambda w_y:
<= -(p - (1-p) lambda) w_y = -gamma w_y.)
5.3. Acc(B, v) := sum over conflict times t of min(w_x, w_y), e_t = {x,y}.
Lemma 5.3. E[D_o(run(B, V, .)) + gamma Acc(B, V, .)] <= D_o(V). (Induction.)
Lemma 5.4. o in V, V != [n], every edge {x, par(x)}, x in Mt(V), occurs in B: every B-path has
Acc >= (1/(2 lambda)) sum_{Mt} w_x >= (kappa/(2 lambda)) D_o(V). (As Lemma 3 with weights; wmin_{phi(x)} >= w_x/lambda.)
Lemma 5.5. o in V, B a G-window: E[D_o(run(B, V, .))] <= (1 - rho) D_o(V).
Lemma 5.6 (ignition). 0 <= r <= j_1 - 1, B(o, r) in V, B a G-window. T_ball := positions whose gate has an endpoint in
B(o, r+1). |T_ball| <= N_1, and omega = 1 on T_ball implies B(o, r+1) in run(B, V, omega). So Pr >= pi_1.
5.4 Lyapunov. theta_r := c sum_{i=1}^r pi_1^{-i}, val_r := 2 Lam d_1 (1 - theta_r), 0 <= r <= j_1.
Ly(V) := 0 if V absorbed, else min( min{Lam D_o(V) : o in V}, min{val_r : 0 <= r <= j_1 - 1, B(o, r) in V for some o} ).
(F0) pi_1 theta_{r+1} = c + theta_r; 0 <= theta_r <= theta_{j_1} <= c j_1 pi_1^{-j_1} <= 1/2.
(F1) Lam d_1 <= val_{j_1} <= ... <= val_0 = 2 Lam d_1 <= Lam.
(F2) Ly(V) <= Lam D_o(V) for every o, V. (F3) B(o, r) in V, r <= j_1 => Ly(V) <= val_r. (F4) Ly <= val_0.
(F5) V not absorbed => Ly(V) >= min(1, Lam d_1) > 0.
Lemma 5.7. For every G-window B and V: E[Ly(run(B, V, .))] <= (1 - c) Ly(V).
Case 1: Ly = Lam D_o(V), o in V: (F2) + Lemma 5.5. Case 2: Ly = val_r, B(o,r) in V: with Ev := {omega = 1 on T_ball},
E[Ly(run)] <= val_0 - pi_1 (val_0 - val_{r+1}) = 2 Lam d_1 (1 - c - theta_r) <= (1 - c) val_r.
Proof of Theorem 4. E[Ly(run(S, V_0, .))] <= (1-c)^R 2 Lam d_1; Markov with (F5): alpha <= 2 Lam (1-c)^R. []
Remarks. Any N_1 bounding |T_ball| works (e.g. mult |Edges(G)|); the choice above does not depend on n.

## 6. Kinds of statements
Theorems 3a, 3b', 4 need no exp/log. Theorem 3a and 4 use Section 1 only; 3b, 3b' use Sections 1, 2 and Lemma 3.
In Lean 3b is proved without a general Hoeffding inequality: `Misc/Designs/StrongDesign/Theorem3bTail.lean` proves the
exponential-moment bound for the coins directly.
