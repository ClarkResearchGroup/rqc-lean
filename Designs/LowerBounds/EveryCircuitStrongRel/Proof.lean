import Designs.LowerBounds.EveryCircuitStrongRel.SiteMatrix
import Designs.LowerBounds.RelativeDepth.MeanGates
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Operational.Relative
import Designs.TwoCopies.SupportCoupling.Coupling
import Results.LowerBounds.EveryCircuit
import RqcLean.Analysis.Sums

/-!
# Strong relative error: sharp lower bounds for every circuit and for every law of random edges

The statements are in `Results/LowerBounds/EveryCircuit.lean`.

## Proof

The test: `Uᴴ P U` for a Pauli operator `P` on one site `x`, and the event that the result acts on the site `y` only.
Its probability is `suppKernel q S {x} {y}`, a sum of squared moduli of linear functions of `U ⊗ Ū`, so the upper half
of the relative error bounds the mean over the schedule by `1 + ε` times the Haar value `(q² - 1)/(q^(2n) - 1)`
(`mean_suppKernel_le`). A gate that meets the one active site leaves exactly one of its two sites active with
probability `1/(q² + 1)` for each of the two. Hence `suppKernel q S {x} {y}` is at least the entry `(x, y)` of the
product `siteProd (1/(q² + 1)) S` of the matrices of `SiteMatrix.lean` (`siteProd_le_suppKernel`). Sum over all `x`
and `y`: the sum of the entries is at most `n² (1 + ε) (q² - 1)/(q^(2n) - 1)`, and it is at least

* `n (2/(q² + 1))^(2m/n)` for a circuit with `m` gates on average (`SiteMatrix.le_mean_sum_siteProd`);
* `n (1 - 2γ/n)^T`, `γ = (q² - 1)/(q² + 1)`, for `T` independent random edges (`SiteMatrix.le_sum_pow_avgGate`).

A circuit of `T` layers of disjoint gates has at most `n T/2` gates.

## Main results

* **`strongRelGatesLowerSharp`**, **`strongRelDepthLowerSharp`**, **`randomEdgeStrongRelLowerSharp`**.
-/

noncomputable section

open StrongDesign StrongDesign.MixedLower

namespace StrongKDesign

open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

namespace EveryCircuitStrongRel

open RelativeMixed SiteMatrix

variable {n q : ℕ}

/-! ## The support chain of a list of gates -/

theorem suppKernel_get_eq_prod (q : ℕ) (S : List (Edge n)) :
    suppKernel q S.get = (S.map (suppGate q)).reverse.prod := by
  have h : suppKernel q S.get = ((List.ofFn S.get).map (suppGate q)).reverse.prod := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.ofFn_get]

theorem suppKernel_get_nil (q : ℕ) : suppKernel q ([] : List (Edge n)).get = 1 :=
  (suppKernel_get_eq_prod q ([] : List (Edge n))).trans rfl

theorem suppKernel_get_cons (q : ℕ) (e : Edge n) (S : List (Edge n)) :
    suppKernel q (e :: S).get = suppKernel q S.get * suppGate q e :=
  Graphical.suppKernel_succ q (L := S.length) (e :: S).get

theorem suppKernel_get_nonneg (hq : 1 ≤ q) (S : List (Edge n)) (A B : Finset (Fin n)) :
    0 ≤ suppKernel q S.get A B := by
  have h : ∀ m : Fin S.length → Graphical.Mark,
      (0 : ℝ) ≤ if Graphical.suppMap S.get m A = B then 1 else 0 := fun m => by
    split_ifs
    exacts [zero_le_one, le_rfl]
  rw [Graphical.suppKernel_apply]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Graphical.wtSeq_nonneg hq m) (h m)

theorem suppGate_nonneg (hq : 1 ≤ q) (e : Edge n) (A B : Finset (Fin n)) : 0 ≤ suppGate q e A B := by
  unfold suppGate
  split_ifs
  exacts [zero_le_one, le_rfl, Graphical.coefA_nonneg hq, Graphical.coefB_nonneg q, Graphical.coefB_nonneg q, le_rfl]

/-! ## One gate on one active site -/

theorem insert_erase_singleton {a b z : Fin n} (hz : z = a ∨ z = b) :
    insert a (({z} : Finset (Fin n)).erase b) = {a} := by
  ext i
  rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · rcases hz with hz | hz
      · exact h2.trans hz
      · exact absurd (h2.trans hz) h1
  · exact fun h => Or.inl h

/-- A gate that meets the one active site `z` leaves only `y` active with probability `1/(q² + 1)`, for each of its two
sites `y`. -/
theorem suppGate_of_mem_of_mem (q : ℕ) {e : Edge n} {y z : Fin n} (hz : z = e.1.1 ∨ z = e.1.2)
    (hy : y = e.1.1 ∨ y = e.1.2) : suppGate q e {z} {y} = coefB q := by
  have h1 : ¬(e.1.1 ∉ ({z} : Finset (Fin n)) ∧ e.1.2 ∉ ({z} : Finset (Fin n))) := fun h' =>
    hz.elim (fun a => h'.1 (Finset.mem_singleton.2 a.symm)) fun b => h'.2 (Finset.mem_singleton.2 b.symm)
  have h2 : ¬(({y} : Finset (Fin n)) = insert e.1.1 (insert e.1.2 {z})) := by
    intro h'
    have ha : e.1.1 ∈ ({y} : Finset (Fin n)) := by
      rw [h']
      exact Finset.mem_insert_self _ _
    have hb : e.1.2 ∈ ({y} : Finset (Fin n)) := by
      rw [h']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact e.2 ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)
  have h3 : insert e.1.1 (({z} : Finset (Fin n)).erase e.1.2) = {e.1.1} := insert_erase_singleton hz
  have h4 : insert e.1.2 (({z} : Finset (Fin n)).erase e.1.1) = {e.1.2} := insert_erase_singleton hz.symm
  unfold suppGate
  refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ?_)
  rcases hy with hy | hy
  · have h5 : ({y} : Finset (Fin n)) = insert e.1.1 (({z} : Finset (Fin n)).erase e.1.2) := by rw [h3, hy]
    exact ite_eq_left h5
  · have h5 : ({y} : Finset (Fin n)) = insert e.1.2 (({z} : Finset (Fin n)).erase e.1.1) := by rw [h4, hy]
    have h6 : ¬(({y} : Finset (Fin n)) = insert e.1.1 (({z} : Finset (Fin n)).erase e.1.2)) := by
      intro h'
      rw [h3, hy] at h'
      exact e.2 (Finset.singleton_injective h').symm
    exact (ite_eq_right h6).trans (ite_eq_left h5)

/-- The matrix of a gate on the sites is at most the support chain restricted to sets of one site. -/
theorem siteGate_le_suppGate (hq : 1 ≤ q) (e : Edge n) (z y : Fin n) :
    siteGate (coefB q) e z y ≤ suppGate q e {z} {y} := by
  by_cases hz : z = e.1.1 ∨ z = e.1.2
  · by_cases hy : y = e.1.1 ∨ y = e.1.2
    · exact le_of_eq ((siteGate_of_mem_of_mem (coefB q) hz hy).trans (suppGate_of_mem_of_mem q hz hy).symm)
    · rw [siteGate_of_mem_of_not_mem (coefB q) hz hy]
      exact suppGate_nonneg hq e {z} {y}
  · have h1 : e.1.1 ∉ ({z} : Finset (Fin n)) ∧ e.1.2 ∉ ({z} : Finset (Fin n)) :=
      ⟨fun h => hz (Or.inl (Finset.mem_singleton.1 h).symm), fun h => hz (Or.inr (Finset.mem_singleton.1 h).symm)⟩
    rw [siteGate_of_not_mem (coefB q) hz y]
    by_cases h : z = y
    · have h2 : ({y} : Finset (Fin n)) = {z} := by rw [h]
      have h3 : suppGate q e {z} {y} = 1 := by
        unfold suppGate
        exact (ite_eq_left h1).trans (ite_eq_left h2)
      exact le_of_eq ((ite_eq_left h).trans h3.symm)
    · rw [ite_eq_right h]
      exact suppGate_nonneg hq e {z} {y}

/-- **One list of gates**: the product of the matrices of the gates is a lower bound for the probability that a Pauli
operator on `x` ends on the site `y` only. -/
theorem siteProd_le_suppKernel (hq : 1 ≤ q) (S : List (Edge n)) (x y : Fin n) :
    siteProd (coefB q) S x y ≤ suppKernel q S.get {x} {y} := by
  induction S generalizing y with
  | nil =>
    rw [siteProd_nil, suppKernel_get_nil]
    by_cases h : x = y
    · exact le_of_eq (by rw [h, Matrix.one_apply_eq, Matrix.one_apply_eq])
    · have h' : ({x} : Finset (Fin n)) ≠ {y} := fun h2 => h (Finset.singleton_injective h2)
      exact le_of_eq (by rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h'])
  | cons e S ih =>
    rw [siteProd_cons, suppKernel_get_cons, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ z, siteProd (coefB q) S x z * siteGate (coefB q) e z y
        ≤ ∑ z : Fin n, suppKernel q S.get {x} {z} * suppGate q e {z} {y} :=
          Finset.sum_le_sum fun z _ => mul_le_mul (ih z) (siteGate_le_suppGate hq e z y)
            (siteGate_nonneg (Graphical.coefB_nonneg q) e z y) (suppKernel_get_nonneg hq S {x} {z})
      _ ≤ ∑ U : Finset (Fin n), suppKernel q S.get {x} U * suppGate q e U {y} :=
          sum_comp_le_of_injective (φ := fun z : Fin n => ({z} : Finset (Fin n))) Finset.singleton_injective
            (g := fun U : Finset (Fin n) => suppKernel q S.get {x} U * suppGate q e U {y})
            fun U => mul_nonneg (suppKernel_get_nonneg hq S {x} U) (suppGate_nonneg hq e U {y})

/-! ## The experiment -/

/-- A string is in `inside q {y}` if and only if its support is `{y}`. -/
theorem mem_inside_singleton [NeZero q] {y : Fin n} (a : PString n q) : a ∈ inside q {y} ↔ supp a = {y} := by
  rw [mem_inside_iff_supp]
  constructor
  · rintro ⟨a1, a2⟩
    have hsub : supp a ⊆ {y} := by
      intro i hi
      by_contra hne
      exact Finset.disjoint_left.1 a2 hi (Finset.mem_compl.2 hne)
    exact (Finset.subset_singleton_iff.1 hsub).resolve_left a1.ne_empty
  · intro a1
    rw [a1]
    exact ⟨Finset.singleton_nonempty y, Finset.disjoint_left.2 fun i hi hic => Finset.mem_compl.1 hic hi⟩

theorem sum_inside_singleton [NeZero q] (hq : 2 ≤ q) (S : List (Edge n)) (s : PString n q) (y : Fin n) :
    ∑ a ∈ inside q {y}, circuitKernel S.get s a = suppKernel q S.get (supp s) {y} := by
  have h1 : ∀ a : PString n q, circuitKernel S.get s a * (if supp a = {y} then 1 else 0) =
      if a ∈ inside q {y} then circuitKernel S.get s a else 0 := by
    intro a
    by_cases ha : supp a = {y}
    · rw [ite_eq_left ha, ite_eq_left ((mem_inside_singleton a).2 ha), mul_one]
    · have ha' : a ∉ inside q {y} := fun h => ha ((mem_inside_singleton a).1 h)
      rw [ite_eq_right ha, ite_eq_right ha', mul_zero]
  have h2 : ∀ T : Finset (Fin n), suppKernel q S.get (supp s) T * (if T = {y} then 1 else 0) =
      if T = {y} then suppKernel q S.get (supp s) T else 0 := by
    intro T
    rw [mul_ite, mul_one, mul_zero]
  have h3 := sum_circuitKernel_supp hq S.get s fun T => if T = {y} then 1 else 0
  simp only [h1, h2] at h3
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq' Finset.univ ({y} : Finset (Fin n)),
    ite_eq_left (Finset.mem_univ ({y} : Finset (Fin n)))] at h3
  exact h3

/-- **The test at the start site `x`.** If the channel of `U ⊗ Ū` is at most `C` times the Haar one, a Pauli operator on
`x` ends on the site `y` only with probability at most `C (q² - 1)/(q^(2n) - 1)`, on average over the schedule. -/
theorem mean_suppKernel_le [NeZero q] (hq : 2 ≤ q) {X : RandomSchedule n} {C : ℝ}
    (hrel : SecRelUpper (randLaw q X) 1 1 C) (x y : Fin n) :
    X.mean (fun S => suppKernel q S.get {x} {y}) ≤
      C * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1)) := by
  have hn : 1 ≤ n := by
    have := x.2
    omega
  obtain ⟨s, hsx⟩ := exists_supp_eq hq ({x} : Finset (Fin n))
  have hs : s ≠ 0 := fun h0 =>
    (Finset.singleton_nonempty x).ne_empty (hsx.symm.trans ((supp_eq_empty_iff s).2 h0))
  have hsum := Finset.sum_le_sum (s := inside q {y}) fun a _ => mean_le_haar hrel (pcCoeff (pauli s) a)
  simp only [sum_pcCoeff] at hsum
  rw [← Finset.mul_sum, sum_haar hq hn {y} hs, ← X.mean_sum] at hsum
  simp only [integral_pc_sq hq] at hsum
  have hv : (((q : ℝ) ^ 2) ^ ({y} : Finset (Fin n)).card - 1) / (((q : ℝ) ^ 2) ^ n - 1) =
      ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1) := by
    rw [Finset.card_singleton, pow_one, ← pow_mul]
  rw [hv] at hsum
  refine le_trans (le_of_eq ?_) hsum
  refine congrArg X.mean (funext fun S => ?_)
  rw [sum_inside_singleton hq S s y, hsx]

/-- The sum over all start and end sites. -/
theorem mean_sum_siteProd_le (hq : 2 ≤ q) {X : RandomSchedule n} {C : ℝ}
    (hrel : SecRelUpper (randLaw q X) 1 1 C) :
    X.mean (fun S => ∑ x, ∑ y, siteProd (coefB q) S x y) ≤
      n * (n * (C * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1)))) := by
  have : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega
  calc X.mean (fun S => ∑ x, ∑ y, siteProd (coefB q) S x y)
      ≤ X.mean (fun S => ∑ x : Fin n, ∑ y : Fin n, suppKernel q S.get {x} {y}) :=
        X.mean_mono fun S => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => siteProd_le_suppKernel hq1 S x y
    _ = ∑ x : Fin n, X.mean (fun S => ∑ y : Fin n, suppKernel q S.get {x} {y}) :=
        X.mean_sum Finset.univ fun (x : Fin n) S => ∑ y : Fin n, suppKernel q S.get {x} {y}
    _ = ∑ x : Fin n, ∑ y : Fin n, X.mean (fun S => suppKernel q S.get {x} {y}) :=
        Finset.sum_congr rfl fun x _ =>
          X.mean_sum Finset.univ fun (y : Fin n) S => suppKernel q S.get {x} {y}
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, C * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mean_suppKernel_le hq hrel x y
    _ = n * (n * (C * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For a strong relative design, a lower bound `n R` for the sum of the entries gives an upper bound for `R`. -/
theorem le_of_isStrongRelativeDesign (hq : 2 ≤ q) (hn : 1 ≤ n) {k : ℕ} (hk : 2 ≤ k) {X : RandomSchedule n} {ε R : ℝ}
    (h : IsStrongRelativeDesign (scheduleLaw q X) k ε)
    (hR : (n : ℝ) * R ≤ X.mean fun S => ∑ x, ∑ y, siteProd (coefB q) S x y) :
    R ≤ (1 + ε) * (n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrel : SecRelUpper (randLaw q X) 1 1 (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) X k ε).1 h 1 1 (by omega)).2
  have h1 := le_of_mul_le_mul_left (hR.trans (mean_sum_siteProd_le hq hrel)) hn'
  exact h1.trans (le_of_eq (by rw [mul_div_assoc, mul_left_comm]))

theorem two_mul_coefB (q : ℕ) : 2 * coefB q = 2 / ((q : ℝ) ^ 2 + 1) := by
  rw [coefB, mul_one_div]

theorem coefB_pos (q : ℕ) : 0 < coefB q := by
  unfold coefB
  positivity

/-- `(q² - 1)/(q^(2n) - 1) ≤ q^(-2(n-1))`, for `n = m + 1`. -/
theorem haarValue_le (hq : 2 ≤ q) (m : ℕ) :
    ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * (m + 1)) - 1) ≤ (((q : ℝ) ^ 2) ^ m)⁻¹ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have h2 : 1 ≤ ((q : ℝ) ^ 2) ^ m := one_le_pow₀ (by linarith only [hQ4])
  have h3 : (q : ℝ) ^ (2 * (m + 1)) = ((q : ℝ) ^ 2) ^ m * (q : ℝ) ^ 2 := by rw [pow_mul, pow_succ ((q : ℝ) ^ 2) m]
  rw [h3]
  generalize ((q : ℝ) ^ 2) ^ m = P at h2 ⊢
  generalize (q : ℝ) ^ 2 = Q at hQ4 ⊢
  have h4 : 4 ≤ P * Q := by nlinarith only [h2, hQ4]
  have h5 : 0 < P * Q - 1 := by linarith only [h4]
  have h6 : 0 < P := by linarith only [h2]
  rw [inv_eq_one_div, div_le_div_iff₀ h5 h6]
  linarith only [h2]

end EveryCircuitStrongRel

open EveryCircuitStrongRel SiteMatrix

/-! ## The three bounds -/

/-- **Every circuit, strong relative error, number of gates.** -/
theorem strongRelGatesLowerSharp : StrongRelGatesLowerSharp := by
  intro n q k X ε hq hn hk _ h
  refine le_of_isStrongRelativeDesign hq hn hk h ?_
  have h1 := le_mean_sum_siteProd (coefB_pos q) hn X
  have hu : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have e : (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * X.mean (fun S => (S.length : ℝ)) / n) =
      Real.exp (2 * X.mean (fun S => (S.length : ℝ)) * Real.log (2 * coefB q) / n) := by
    rw [two_mul_coefB, Real.rpow_def_of_pos hu]
    congr 1
    ring
  rw [e]
  exact h1

/-- **Every circuit, strong relative error, depth.** -/
theorem strongRelDepthLowerSharp : StrongRelDepthLowerSharp := by
  intro n q k T X ε hq hn hk hε hT h
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have h1 := strongRelGatesLowerSharp n q k X ε hq hn hk hε h
  -- `T` layers have at most `n T / 2` gates
  have hlen : X.mean (fun S => (S.length : ℝ)) ≤ (T : ℝ) * n / 2 := by
    refine mean_le_of_prob_ne_zero X fun ω h0 => ?_
    have h2 : 2 * (X.sched ω).length ≤ T * n := by
      rw [← RelativeMixed.sum_siteGates]
      calc ∑ v, siteGates v (X.sched ω) ≤ ∑ _v : Fin n, T :=
            Finset.sum_le_sum fun v _ => siteGates_le_of_isLayered v (hT ω h0)
        _ = T * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have h3 : 2 * ((X.sched ω).length : ℝ) ≤ (T : ℝ) * n := by exact_mod_cast h2
    change ((X.sched ω).length : ℝ) ≤ (T : ℝ) * n / 2
    linarith only [h3]
  have hm : 2 * X.mean (fun S => (S.length : ℝ)) / n ≤ (T : ℝ) := by
    rw [div_le_iff₀ hn']
    linarith only [hlen]
  have hu0 : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hu1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hQ4]
  have h3 := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hm
  have hv : (2 / ((q : ℝ) ^ 2 + 1)) ^ (T : ℝ) = ((((q : ℝ) ^ 2 + 1) / 2) ^ T)⁻¹ := by
    rw [Real.rpow_natCast, ← inv_pow, inv_div]
  rw [hv] at h3
  -- the Haar value
  obtain ⟨m, hnm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hB : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1) ≤ (((q : ℝ) ^ 2) ^ m)⁻¹ := by
    rw [hnm]
    exact haarValue_le hq m
  have hc : 0 < (1 + ε) * n := mul_pos (by linarith only [hε]) hn'
  have h4 : ((((q : ℝ) ^ 2 + 1) / 2) ^ T)⁻¹ ≤ (1 + ε) * n * (((q : ℝ) ^ 2) ^ m)⁻¹ := by
    refine (h3.trans h1).trans ?_
    rw [mul_div_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hc.le
  -- take logarithms
  have hb : 1 < ((q : ℝ) ^ 2 + 1) / 2 := by
    rw [lt_div_iff₀ two_pos]
    linarith only [hQ4]
  have hQm : 0 < ((q : ℝ) ^ 2) ^ m := pow_pos (by linarith only [hQ4]) m
  have hbT : 0 < (((q : ℝ) ^ 2 + 1) / 2) ^ T := pow_pos (by linarith only [hb]) T
  have hlog := Real.log_le_log (inv_pos.2 hbT) h4
  have hlQ : Real.log (((q : ℝ) ^ 2) ^ m) = m * (2 * Real.log q) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_mul hc.ne' (inv_pos.2 hQm).ne', Real.log_inv, Real.log_inv, hlQ, Real.log_pow] at hlog
  have hm' : (n : ℝ) - 1 = m := by
    rw [hnm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [div_le_iff₀ (Real.log_pos hb), hm']
  linarith only [hlog]

/-- **Random edges, strong relative error**, for all probabilities of the pairs. -/
theorem randomEdgeStrongRelLowerSharp : RandomEdgeStrongRelLowerSharp := by
  intro n q k T ε w h0 h1 hq hn hk _ h
  refine le_of_isStrongRelativeDesign hq (by omega) hk h ?_
  have hQ : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 := le_sum_pow_avgGate (coefB_pos q) hn h0 h1 T
  have e1 : 1 - 2 * coefB q = ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) := by
    rw [two_mul_coefB, eq_div_iff hQ, sub_mul, div_mul_cancel₀ _ hQ]
    ring
  have e2 : 2 * (1 - 2 * coefB q) / (n : ℝ) = 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) := by
    rw [e1, ← mul_div_assoc, div_div]
  rw [e2] at h2
  rw [mean_sum_siteProd_randomEdges]
  exact h2

end StrongKDesign

end
