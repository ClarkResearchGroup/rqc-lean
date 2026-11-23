# Strong additive-error 2-designs: exact reduction and depth bounds (2026-11-22)

Status: all sections proved by hand, checked numerically (Section 8), and refereed by an independent agent with its own code (no error or gap found; its minor corrections are incorporated). Theorem 4's constants are useless numerically. Supersedes Sections 4-5 of strong_additive_shape.md: the reduction ("Theorem 1" there) is now a theorem with an exact formula, and Conjecture S is false as stated (Section 6).

## 0. Results in one place

Setting: n >= 2 qudits of dimension q >= 2, d = q^n, schedule S = (e_1, ..., e_L) of Haar two-qudit gates, U = U_L ... U_1, every site touched by some gate. "Window" = block of consecutive gates whose graph is connected and spans [n].

1. (Theorem 1, exact reduction.) For two-query experiments that use one query from {U, U^T} and one from {U^dag, U^*}, in any order, adaptively, with any ancilla, the best distinguishing advantage against Haar is EXACTLY eps_mix(S) = max( tau(S), tau(S^rev) ), tau(S) = max_{P != I} TV( K_S(P, .), uniform on non-identity Paulis ), where K_S is the Pauli-string Markov chain of the circuit. Experiments with both queries from {U, U^T} (or both from {U^dag, U^*}) are bounded by the relative error eps_rel(S) of the weak theorem. So eps_str <= max(eps_rel, eps_mix).
2. (Theorem 2.) alpha(S)/(2n) - q^{-2n} <= tau(S) <= sum_y alpha_y(S) <= n alpha(S), where alpha_y(S) is the probability that the biased voter model started from {y} is neither extinct nor fixed at the end of the circuit.
3. (Theorem 3.) For R windows: alpha <= exp(-R/23) once R >= (10/3) n, for every architecture. More generally, if every window graph has boundary matching number nu(A) >= f(min(|A|, n-|A|)) with f >= 1 nondecreasing, then alpha <= eta once R >= 54 sum_{s <= n/2} 1/f(s) + 97 log(n/eta) + 510. This gives O(n^{1/D} + log(n/eps)) windows on D-dimensional grids (tight) and O(log(n/eps)) on expanders, e.g. unions of random matchings (tight).
4. (Theorem 4.) If all windows fire every edge of one connected graph G of maximum degree Delta <= q^2 (each edge between 1 and P times per window), then alpha <= eta once R >= C_1 diam(G) + C_2 log(1/eta), with C_1, C_2 depending only on (q, Delta, P). Covers binary trees and all graphs of degree <= 4 at q = 2. More generally it is enough that spheres of G grow like C mu^j with mu < q^2, which includes every bounded-degree graph of subexponential growth (grids of any dimension) for every q. Tight up to constants (lightcone).
5. (Section 6.) Conjecture S is false without a degree bound: a star whose leaves fire in the same order every window has D_slow = 2 but needs about n/3.75 windows.

With the weak theorem (theorem_logdepth.md: eps_rel <= eps after O(log(n/eps)) windows), items 1-4 give strong eps-approximate 2-designs in the stated numbers of windows (Section 7).

## 1. Definitions

Paulis: the d^2 Weyl operators P on (C^q)^{(x) n} (tensor products of X^a Z^b), tr(P^dag Q) = d delta_{PQ}. Gate kernel K_e(P, P'): if P is the identity on e then P' = P; otherwise P' = P off e and P'|e is uniform over the q^4 - 1 non-identity two-site Paulis. K_e is symmetric. K_S := K_{e_L} K_{e_{L-1}} ... K_{e_1} (the chain processes the LAST gate first; this is P -> U^dag P U), K_{S^rev} = K_{e_1} ... K_{e_L} = K_S^T (this is P -> U P U^dag). K_H(P, P') = 1 if P = P' = I, 1/(d^2 - 1) if both are non-identity, 0 otherwise. tau(S) := max_{P != I} TV(K_S(P,.), K_H(P,.)).

Two-query experiment: ancilla A, state rho on S (x) A (plus an untouched reference), unitary V on S (x) A, query types Q_1, Q_2 in {U, U^T, U^dag, U^*}; output sigma_U = (Q_2 (x) I) V (Q_1 (x) I) rho (...)^dag. General channels and measurements are covered by dilation; parallel queries are the case V = SWAP(S, ancilla copy). eps_str(S) := sup over experiments of (1/2) || E_S sigma_U - E_Haar sigma_U ||_1, eps_mix(S) := the same sup over the 8 "mixed" type pairs (one of U, U^T and one of U^dag, U^*), eps_same(S) := the same sup over the 8 "same" type pairs.

## 2. Theorem 1 (exact reduction)

Theorem 1. eps_mix(S) = max(tau(S), tau(S^rev)) and eps_same(S) <= eps_rel(S), where eps_rel is the relative error ((1-eps) Phi_H <= Phi_S <= (1+eps) Phi_H in cp order, Phi(rho) = E U^{(x)2} rho U^{dag (x)2}).

Lemma 1 (one gate). For u Haar on C^q (x) C^q and two-site Paulis P, Q: E[(u^dag P u) (x) (u^dag Q u)^dag] = delta_{PQ} sum_R K_e(P, R) R (x) R^dag. Proof. The left side commutes with all v (x) v, so it equals a I + b F (F = swap of the two copies). Taking traces against I and F: tr(P) tr(Q^dag) = a q^4 + b q^2 and tr(P Q^dag) = a q^2 + b q^4. If P != Q both left sides vanish; if P = Q = I then a = 1, b = 0; if P = Q != I then b = q^2/(q^4-1), a = -b/q^2, and F = q^{-2} sum_R R (x) R^dag gives a I + b F = (q^4-1)^{-1} sum_{R != I} R (x) R^dag. []

Lemma 2 (circuit). E_S[(U^dag P U) (x) (U^dag Q U)^dag] = delta_{PQ} sum_{P'} K_S(P, P') P' (x) P'^dag, and the same with U P U^dag and K_{S^rev}. Proof. U^dag P U = U_1^dag ... U_L^dag P U_L ... U_1; average over U_L, then U_{L-1}, ..., using Lemma 1 on the gate's two sites. If P != Q they differ at some site x; at the first processed gate touching x the two restrictions differ and the term vanishes. []

Proof of Theorem 1, type (U, U^dag). Expand V = sum_P P (x) V_P with V_P = (1/d) tr_S[(P^dag (x) I) V]. Then (U^dag (x) I) V (U (x) I) = sum_P (U^dag P U) (x) V_P, and by Lemma 2 E_S sigma_U = sum_{P, P'} K_S(P, P') (P' (x) V_P) rho (P' (x) V_P)^dag. (2.1) Each term has trace p_P := tr[rho (I (x) V_P^dag V_P)], independent of P', and sum_P p_P = 1 because sum_P V_P^dag V_P = (1/d) tr_S(V^dag V) = I_A. The Haar case is (2.1) with K_H, and K_S(I,.) = K_H(I,.). So (1/2) || E_S sigma - E_H sigma ||_1 <= sum_{P != I} p_P TV(K_S(P,.), K_H(P,.)) <= tau(S). Equality: A = copy of S, rho = maximally entangled, V = P (x) I, measure in the Bell basis {(P' (x) I)|Phi>}. The outcome P' has probability E |tr(P'^dag U^dag P U)/d|^2 = K_S(P, P') by Lemma 2, so the advantage is TV(K_S(P,.), K_H(P,.)).

Type (U, U^*). With U (x) Ubar = (1/d) sum_P |U P U^dag>><<P| (|X>> = sum X_{ij} |i>|j>) one gets (Ubar (x) I) V (U (x) I) = (1/d) sum_P ((U P U^dag)^T (x) I) V^Gamma (P^dag (x) I), V^Gamma = partial transpose of V on S, hence E_S sigma_U = sum_{P,P'} K_{S^rev}(P, P') L_{P,P'} rho L_{P,P'}^dag with L_{P,P'} = (1/d)(P'^T (x) I) V^Gamma (P^dag (x) I). Again tr[L rho L^dag] =: p_P does not depend on P' (P'^T is unitary) and sum_P p_P = (1/d) tr[(I (x) rho_A) V^{Gamma dag} V^Gamma] = 1 since tr_S(V^{Gamma dag} V^Gamma) = tr_S(V^dag V) = d I_A. So the advantage is <= tau(S^rev), with equality for the parallel query U (x) Ubar applied to (P (x) I)|Phi> followed by a Bell measurement.

Other mixed types. The ensemble is invariant under U -> Ubar, and U^T is distributed as the circuit S^rev. These two symmetries map the remaining six mixed type pairs onto (U, U^dag) or (U, U^*) for S or S^rev.

Same types. For queries from {U, U^T} the output is G (|U>><<U|)^{(x)2} G^dag for an operator G depending on (rho, V) (a U^T query uses the same Choi vector with its legs swapped), so E sigma is a completely positive image of the Choi operator of Phi. Relative error then gives (1-eps) E_H sigma <= E_S sigma <= (1+eps) E_H sigma, hence trace distance <= eps (in fact (1/2)||.||_1 <= eps/2). Queries from {U^dag, U^*} are the complex conjugate. []

Remarks. (a) (U, U^dag) with V a channel is the "approximate twirl" notion of 2-design; K_S is the Pauli-string chain of Harrow-Low type analyses. The point here is that for Haar gates the reduction is exact for every schedule and every ancilla, so no distinguisher beats Bell sampling of one evolved Pauli. (b) The worry in strong_additive_shape.md (weights exponential in the number of sites) does not arise: in the Pauli basis the averaged experiment is a classical mixture with weights p_P that sum to one.

## 3. Theorem 2 (support chain, duality, voter sandwich)

a := (q^2-1)/(q^2+1), b := 1/(q^2+1), p := a + b = q^2/(q^2+1), delta := 2p - 1 = a >= 3/5.

Support chain X (subsets T of [n]): at a gate {i,j}, if T misses both sites nothing happens; otherwise T restricted to {i,j} becomes {i,j} w.p. a, {i} w.p. b, {j} w.p. b. Because every site is touched, K_S(P, P') = k_S(supp P, supp P') (q^2-1)^{-|supp P'|}, with k_S the support chain processing gates in reverse firing order. Hence tau(S) = max_{T nonempty} TV(k_S(T, .), pihat), pihat(T) = (q^2-1)^{|T|}/(q^{2n}-1).

Biased voter D: at a gate with exactly one endpoint in D, both endpoints join D w.p. p and both leave w.p. 1-p. Run in firing order. q^{-2|D|} is a martingale; {empty, [n]} are absorbing. alpha_y(S) := Pr[D_end not in {empty, [n]} | D_0 = {y}], alpha(S) := max_y alpha_y(S).

Graphical representation: give each gate {i,j} a mark: "or" w.p. a, "keep i" w.p. b, "keep j" w.p. b. For X, with s = (i in T or j in T): "or" -> (s, s), "keep i" -> (s, 0), "keep j" -> (0, s). These maps are additive, so X_end(T) = union over x in T of X_end({x}) under the common marks. For D read the marks in the opposite order: "or" -> both get (zeta_i or zeta_j); "keep i" -> both get zeta_i; "keep j" -> both get zeta_j (this is the voter above). A one-gate check gives the duality X_end(T) meets B <=> T meets D_end(B) (same marks; X in reverse firing order, D in firing order). (3.1)

Theorem 2. alpha(S)/(2n) - q^{-2n} <= tau(S) <= sum_y alpha_y(S) <= n alpha(S). Proof, upper bound. Let E = {some D_end({y}) is neither empty nor [n]}, Pr[E] <= sum_y alpha_y. Off E, by (3.1), y in X_end({x}) iff D_end({y}) = [n], for every x; so X_end(T) is the same set for all nonempty T. Hence TV(k_S(T,.), k_S(T_1,.)) <= Pr[E] for all nonempty T, T_1, and pihat is a mixture of the k_S(T_1, .). Lower bound. By (3.1), Pr[y not in X_end({x})] = Pr[x not in D_end({y})]. Averaging over x and using the martingale (E q^{-2|D_end|} = q^{-2}): (1/n) sum_x Pr[y not in X_end({x})] - q^{-2} = E[g(|D_end|); D_end not in {empty,[n]}] - q^{-2n} Pr[D_end = [n]], with g(k) = 1 - k/n - q^{-2k}, concave, g(1) >= 1/4 and g(n-1) >= 1/(2n), so g >= 1/(2n) on [1, n-1]. Since pihat(y not in T) <= q^{-2}, some x has Pr[y not in X_end({x})] - pihat(y not in T) >= alpha_y/(2n) - q^{-2n}. []

So OTOC-type tests (one evolved single-site Pauli, one output site) are within a factor 2n^2 of optimal, and the strong problem is the fixation-or-extinction time of the biased voter model, in both orientations (the reverse of a window is a window with the same graph, so every bound below holds for S and S^rev alike).

(Sections 4-9 of the note -- Theorems 3, 4, the star counterexample, numerics, open problems -- are not formalized yet and are omitted from this copy.)
