import Designs.CutBounds.CollisionTest
import Designs.LowerBounds.WeakDepth.Chain
import Designs.LowerBounds.WeakDepth.Statement
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Operational.Strong
import Results.LowerBounds.GateCount

/-!
# Depth lower bound for weak `k`-designs: proofs

Statements in `Designs/LowerBounds/WeakDepth/Statement.lean`. Paper: "Weak unitary designs on bounded-degree graphs"
(4 Dec 2026), Theorem 8.1.

## Proof

Write `P_μ(x, y) = E_μ |U_{x0}|² |U_{y0}|²` for the law of the two measured strings and `Cᵢ = [xᵢ = yᵢ]`. By
`sum_collision_eq`, `E_{P_μ} ∏_{i ∈ T} Cᵢ = ∑_b w_T(b) E_μ |⟨0|U† Z^b U|0⟩|²`.

* Circuit (`lawAvg_zsq`): `E_S |⟨0|U† Z^b U|0⟩|² = dmass c (Z^b)` for the chain list `c = (List.ofFn S).reverse`
  (Pauli twirl of `Designs/Model/TwoQueries/CircuitTwirl.lean`). On a set `P` of sites with pairwise disjoint lightcones
  the chain factorizes (`dmass_eq_prod_single`), so `E ∏_{i ∈ T} Cᵢ = ∏_{i ∈ T} cᵢ` for `T ⊆ P`, with
  `cᵢ ≥ 1/q + γ` by one-site survival, `γ = ((q − 1)/q) κ ρ^t`.
* Haar (`haarLaw_zsq`): `E_H |⟨0|U† Z^b U|0⟩|² = 1/(N + 1)` for `b ≠ 0`, `N = q^n`, so
  `E ∏_{i ∈ T} Cᵢ = N/(N + 1) · q^{−|T|} + 1/(N + 1)`.

The moments determine the law of `(Cᵢ)_{i ∈ P}` (`Rqc.sum_mul_eq_of_moments`): a product of Bernoulli laws for the
circuit, a mixture of i.i.d. Bernoulli(`1/q`) (weight `N/(N + 1)`) and all ones (weight `1/(N + 1)`) for Haar. The
test accepts if `∑_{i ∈ P} Cᵢ ≥ m (1/q + γ/2)`, `m = |P| ≥ n/4^t`; Hoeffding (`Rqc.bernW_lower_tail`,
`Rqc.bernW_upper_tail`) bounds the two error probabilities by `exp(−m γ²/2) ≤ exp(−weakLowerExp n q t)`.

## Main results

`weakDepthLower`, `weakDepthLowerErr`, `weakDepthLowerQubit`, `weakDepthNecessary`. The versions with the error against
parallel queries are `not_weakErrLe_of_isLayered`, `not_weakErrLe_of_isLayered_two`, `depthNecessary_of_weakErrLe`.
-/

open Matrix MeasureTheory Finset Real
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.WeakLower

open StrongDesign

variable {n q : ℕ} [NeZero q]

/-! ## Pauli second moments of the two ensembles -/

/-- `|0⟩⟨0|` on the register. -/
def ket0 : Matrix (Reg n q) (Reg n q) ℂ := diagonal fun x => if x = 0 then 1 else 0

theorem sandwich_ket0 (A : Matrix (Reg n q) (Reg n q) ℂ) :
    (A * ket0 * Aᴴ : Matrix (Reg n q) (Reg n q) ℂ) 0 0 = ((Complex.normSq (A 0 0) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [ket0, Matrix.mul_diagonal, conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Complex.star_def, Complex.mul_conj]

theorem normSq_pauli_zero (s : PString n q) :
    Complex.normSq (pauli s 0 0) = if IsDiagStr s then 1 else 0 := by
  have h : pauli s 0 0 = if IsDiagStr s then 1 else 0 := by
    unfold pauli weyl
    simp only [Matrix.of_apply, Pi.zero_apply]
    by_cases hs : IsDiagStr s
    · simp only [hs, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ => by simp [hs i]
    · simp only [hs, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, (s i).1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hs h
      exact Finset.prod_eq_zero (mem_univ i) (by simp [Ne.symm hi])
  rw [h]
  split_ifs <;> simp

/-- **Circuit Pauli moments.** `E_S |⟨0|U† Z^b U|0⟩|² = dmass c (Z^b)`, `c = (List.ofFn S).reverse`. -/
theorem lawAvg_zsq (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (b : Reg n q) :
    lawAvg (q := q) S (zsq b) = dmass (List.ofFn S).reverse (zstr b) := by
  have h := circ_twirl_conj hq L S (zstr b) (zstr b) ket0
  rw [sum_diag (K := pairKernel (q := q) S) (zstr b) (fun p => pairKernelL_diag _ (zstr b) p) ket0] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [circAvgMat, Matrix.of_apply, sandwich_ket0, integral_complex_ofReal, Matrix.sum_apply,
    Matrix.smul_apply, normSq_pauli_zero, smul_eq_mul] at h00
  have h00' := congrArg Complex.re h00
  rw [Complex.ofReal_re, Complex.re_sum] at h00'
  rw [dmass_eq_prod]
  unfold lawAvg zsq
  rw [h00']
  refine Finset.sum_congr rfl fun s' _ => ?_
  split_ifs <;> simp

/-- The diagonal strings are the strings `Z^b`, so there are `q^n` of them. -/
theorem card_diag : ((univ : Finset (PString n q)).filter IsDiagStr).card = q ^ n := by
  have : (univ : Finset (PString n q)).filter IsDiagStr = univ.image (zstr (n := n) (q := q)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hs
      exact ⟨fun i => (s i).2, funext fun i => Prod.ext (hs i).symm rfl⟩
    · rintro ⟨b, rfl⟩ i
      rfl
  rw [this, card_image_of_injective _ (fun b b' h => funext fun i => by
    simpa [zstr] using congrFun h i), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem zstr_eq_zero_iff (b : Reg n q) : zstr b = 0 ↔ b = 0 := by
  constructor
  · intro h; funext i; simpa [zstr] using congrFun h i
  · rintro rfl; funext i; rfl

/-- **Haar Pauli moments.** `E_H |⟨0|U† Z^b U|0⟩|² = 1/(q^n + 1)` for `b ≠ 0`. -/
theorem haarLaw_zsq (hq : 2 ≤ q) (hn : 1 ≤ n) (b : Reg n q) :
    haarLaw (n := n) (q := q) (zsq b) = if b = 0 then 1 else 1 / ((q : ℝ) ^ n + 1) := by
  have h := haarPauliTwirl n q hq hn (zstr b) (zstr b) ket0
  simp only [ite_true] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [haarAvgMat, Matrix.of_apply, sandwich_ket0, integral_complex_ofReal, Matrix.sum_apply,
    Matrix.smul_apply, normSq_pauli_zero, smul_eq_mul] at h00
  have h00' := congrArg Complex.re h00
  rw [Complex.ofReal_re, Complex.re_sum] at h00'
  unfold haarLaw zsq
  rw [h00']
  have hre : ∀ s' : PString n q,
      (((haarKernel (n := n) (q := q) (zstr b) s' : ℝ) : ℂ) * (((if IsDiagStr s' then 1 else 0 : ℝ)) : ℂ)).re =
        haarKernel (n := n) (q := q) (zstr b) s' * (if IsDiagStr s' then 1 else 0) := fun s' => by
    split_ifs <;> simp
  simp_rw [hre]
  by_cases hb : b = 0
  · have hz : zstr b = 0 := (zstr_eq_zero_iff b).mpr hb
    rw [ite_eq_left hb]
    simp only [haarKernel, hz, ite_true]
    rw [Finset.sum_eq_single 0]
    · simp [IsDiagStr]
    · intro s' _ hs'; simp [hs']
    · simp
  · have hz : zstr b ≠ 0 := fun h => hb ((zstr_eq_zero_iff b).mp h)
    rw [ite_eq_right hb]
    simp only [haarKernel, hz, ite_false]
    set c : ℝ := 1 / ((q : ℝ) ^ (2 * n) - 1)
    have hterm : ∀ s' : PString n q, (if s' = 0 then (0 : ℝ) else c) * (if IsDiagStr s' then 1 else 0) =
        c * (if IsDiagStr s' then 1 else 0) - (if s' = 0 then c else 0) := by
      intro s'
      by_cases h0 : s' = 0
      · subst h0; simp [IsDiagStr]
      · simp [h0]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (mem_univ _), Finset.sum_boole,
      card_diag]
    have hq1 : (1 : ℝ) < (q : ℝ) ^ n := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc (1 : ℝ) < 2 := by norm_num
        _ ≤ (q : ℝ) := this
        _ = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
    have h2n : (q : ℝ) ^ (2 * n) - 1 = ((q : ℝ) ^ n - 1) * ((q : ℝ) ^ n + 1) := by rw [pow_mul']; ring
    simp only [c]
    push_cast
    rw [h2n]
    have hne : (q : ℝ) ^ n - 1 ≠ 0 := by linarith
    have hne' : (q : ℝ) ^ n + 1 ≠ 0 := by linarith
    field_simp

/-! ## Moments of the collision law -/

/-- The law of the two measured strings: `P_μ(x, y) = E_μ |U_{x0}|² |U_{y0}|²`. -/
def pLaw (μ : Avg n q) (ω : Reg n q × Reg n q) : ℝ := μ fun U => nsq U ω.1 * nsq U ω.2

theorem continuous_nsq_mul (ω : Reg n q × Reg n q) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => nsq U ω.1 * nsq U ω.2 :=
  (continuous_nsq _).mul (continuous_nsq _)

omit [NeZero q] in
theorem avg_congr (μ : Avg n q) {f g : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (h : ∀ U, f U = g U) : μ f = μ g := by
  rw [funext h]

/-- Outcome probabilities of the collision test in terms of `P_μ`. -/
theorem avg_parProb_collTest {μ : Avg n q} (hμ : IsLinAvg μ) (acc : Reg n q × Reg n q → Bool) (o : Bool) :
    μ (fun U => parProb (collTest acc) U o) = ∑ ω, pLaw μ ω * (if acc ω = o then 1 else 0) := by
  rw [avg_congr μ fun U => (parProb_collTest acc U o).trans (Fintype.sum_prod_type' _).symm]
  rw [hμ.1 (Reg n q × Reg n q) _ _ continuous_nsq_mul]
  exact Finset.sum_congr rfl fun ω _ => by rw [pLaw, mul_comm]

/-- Collision moments of `P_μ` in terms of the Pauli moments of `μ`. -/
theorem moment_pLaw {μ : Avg n q} (hμ : IsLinAvg μ) (T : Finset (Fin n)) :
    ∑ ω, pLaw μ ω * ∏ i ∈ T, (if ω.1 i = ω.2 i then (1 : ℝ) else 0) = ∑ b, wT T b * μ (zsq b) := by
  have h1 : ∑ ω, pLaw μ ω * ∏ i ∈ T, (if ω.1 i = ω.2 i then (1 : ℝ) else 0) =
      μ (fun U => ∑ ω : Reg n q × Reg n q, (∏ i ∈ T, if ω.1 i = ω.2 i then (1 : ℝ) else 0) *
        (nsq U ω.1 * nsq U ω.2)) := by
    rw [hμ.1 (Reg n q × Reg n q) _ _ continuous_nsq_mul]
    exact Finset.sum_congr rfl fun ω _ => by rw [pLaw, mul_comm]
  rw [h1, avg_congr μ fun U => ?_, hμ.1 (Reg n q) _ _ continuous_zsq]
  rw [← sum_collision_eq T U, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun ω _ => by ring

/-! ## Assembly -/

/-- The statistics: `[xᵢ = yᵢ]` on `P`, constant `true` off `P`. -/
def collStat (P : Finset (Fin n)) (ω : Reg n q × Reg n q) (i : Fin n) : Bool := decide (i ∉ P ∨ ω.1 i = ω.2 i)

omit [NeZero q] in
theorem prod_ind_collStat (P T : Finset (Fin n)) (ω : Reg n q × Reg n q) :
    ∏ i ∈ T, Rqc.ind01 (collStat P ω i) =
      ∏ i ∈ T.filter (· ∈ P), (if ω.1 i = ω.2 i then (1 : ℝ) else 0) := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ P <;> simp [collStat, Rqc.ind01, hi]

/-- `∑_b w_T(b) = 1`. -/
theorem sum_wT (T : Finset (Fin n)) : ∑ b : Reg n q, wT T b = 1 := by
  have h := (Fintype.prod_sum (fun (i : Fin n) (β : Fin q) =>
    if i ∈ T then 1 / (q : ℝ) else if β = 0 then 1 else 0)).symm
  rw [show ∑ b : Reg n q, wT T b = ∑ b : Reg n q, ∏ i, (if i ∈ T then 1 / (q : ℝ) else if b i = 0 then 1 else 0)
    from rfl, h]
  refine Finset.prod_eq_one fun i _ => ?_
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp [hi]

theorem wT_zero (T : Finset (Fin n)) : wT T (0 : Reg n q) = (1 / (q : ℝ)) ^ T.card := by
  unfold wT
  simp only [Pi.zero_apply, ite_true]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `wT T b ≠ 0` forces `b = 0` off `T`. -/
theorem eq_zero_of_wT_ne_zero {T : Finset (Fin n)} {b : Reg n q} (h : wT T b ≠ 0) : ∀ i, i ∉ T → b i = 0 := by
  intro i hi
  by_contra hb
  apply h
  exact Finset.prod_eq_zero (mem_univ i) (by simp [hi, hb])

/-- **Circuit collision moments** on sites with disjoint cones. -/
theorem circuit_moment (hq : 2 ≤ q) (c : List (Edge n)) (P : Finset (Fin n))
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (cone c {u}) (cone c {v})) {T : Finset (Fin n)} (hT : T ⊆ P) :
    ∑ b : Reg n q, wT T b * dmass c (zstr b) =
      ∏ i ∈ T, (1 / (q : ℝ)) * ∑ β : Fin q, dmass c (Pi.single i ((0 : Fin q), β) : PString n q) := by
  set h : Fin n → Fin q → ℝ := fun i β => if i ∈ T then dmass c (Pi.single i ((0 : Fin q), β) : PString n q) else 1
  have hb : ∀ b : Reg n q, wT T b * dmass c (zstr b) = wT T b * ∏ i, h i (b i) := by
    intro b
    by_cases hw : wT T b = 0
    · rw [hw, zero_mul, zero_mul]
    · congr 1
      have hs : SuppIn (zstr b) T := fun i hi => by
        simp [zstr, eq_zero_of_wT_ne_zero hw i hi]
      rw [dmass_eq_prod_single hq c P hP T hT (zstr b) hs]
      simp only [h]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      rfl
  simp_rw [hb]
  set F : Fin n → Fin q → ℝ := fun i β => (if i ∈ T then 1 / (q : ℝ) else if β = 0 then 1 else 0) * h i β
    with hF
  have hprod : ∀ b : Reg n q, wT T b * ∏ i, h i (b i) = ∏ i, F i (b i) := by
    intro b
    rw [wT, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun b _ => hprod b, ← Fintype.prod_sum F]
  rw [show (∏ i ∈ T, (1 / (q : ℝ)) * ∑ β : Fin q, dmass c (Pi.single i ((0 : Fin q), β) : PString n q)) =
      ∏ i, if i ∈ T then (1 / (q : ℝ)) * ∑ β : Fin q, dmass c (Pi.single i ((0 : Fin q), β) : PString n q)
        else 1 by rw [Finset.prod_ite_mem, Finset.univ_inter]]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · simp only [hF, h, hi, ite_true]
    rw [Finset.mul_sum]
  · simp only [hF, h, hi, ite_false, mul_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro β _ hβ; simp [hβ]
    · simp

/-! ## Constants -/

/-- `γ = ((q − 1)/q) κ ρ^t`: the gap between the circuit and Haar collision probabilities of one site. -/
def gam (q t : ℕ) : ℝ := ((q : ℝ) - 1) / q * (kappa q * rho q ^ t)

omit [NeZero q] in
theorem gam_nonneg (hq : 2 ≤ q) (t : ℕ) : 0 ≤ gam q t := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold gam kappa rho
  have : 0 ≤ (q : ℝ) - 1 := by linarith
  positivity

omit [NeZero q] in
/-- `m γ²/2 ≥ weakLowerExp n q t` when `n ≤ 4^t m`. -/
theorem weakLowerExp_le (hq : 2 ≤ q) {n t m : ℕ} (hm : n ≤ 4 ^ t * m) :
    weakLowerExp n q t ≤ 2 * m * (gam q t / 2) ^ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set A : ℝ := ((q : ℝ) ^ 2 + 1) ^ t with hA
  have hA0 : 0 < A := by positivity
  set K : ℝ := ((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 * A ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : weakLowerExp n q t = (n : ℝ) * K := by
    rw [weakLowerExp, hK, hA, ← pow_mul, mul_comm t 2]
    ring
  have h2 : 2 * (m : ℝ) * (gam q t / 2) ^ 2 = ((4 : ℝ) ^ t * m) * K := by
    have hr : rho q ^ t = (2 : ℝ) ^ t / A := by rw [rho, div_pow]
    rw [gam, kappa, hr, hK]
    have h4 : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hK0

/-! ## Theorem 8.1 -/

omit [NeZero q] in
theorem parErr_nonneg {μ : Avg n q} {p p' : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (t : ParTest n q p p' α Ω) : 0 ≤ parErr μ t := by
  unfold parErr tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end StrongKDesign.WeakLower

namespace StrongKDesign

open StrongDesign WeakLower

/-- **Theorem 8.1** (half norm, general `q`). -/
theorem weakDepthLower : WeakDepthLower := by
  intro n q L t S hq hS
  have : NeZero q := ⟨by omega⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨collTest fun _ => true, le_trans ?_ (parErr_nonneg _)⟩
    unfold weakLowerBound weakLowerExp
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, pow_zero]
    norm_num
  -- the packing and the chain list
  obtain ⟨P, hPcard, hPdisj⟩ := exists_packing S hS
  set c : List (Edge n) := (List.ofFn S).reverse with hcdef
  have hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (cone c {u}) (cone c {v}) := by
    intro u hu v hv huv
    rw [hcdef, cone_reverse, cone_reverse]
    exact hPdisj u hu v hv huv
  obtain ⟨ls, hlen, hlay, hfl⟩ := hS
  have hc : c = ((ls.map List.reverse).reverse).flatten := by
    rw [hcdef, hfl, List.reverse_flatten]
  have hlay' : ∀ M ∈ (ls.map List.reverse).reverse, M.Pairwise GateDisjoint := by
    intro M hM
    simp only [List.mem_reverse, List.mem_map] at hM
    obtain ⟨M', hM', rfl⟩ := hM
    rw [List.pairwise_reverse]
    exact (hlay M' hM').imp fun h => gateDisjoint_symm h
  have hlen' : ((ls.map List.reverse).reverse).length = t := by simp [hlen]
  have hsurv : ∀ u : Fin n, ∀ a : Fin q × Fin q, a ≠ 0 → a.1 = 0 →
      kappa q * rho q ^ t ≤ dmass c (Pi.single u a : PString n q) := by
    intro u a ha ha1
    have := (dmass_single_lower hq _ hlay' u).1 a ha ha1
    rwa [hlen', ← hc] at this
  -- one-site collision probabilities of the circuit
  set cv : Fin n → ℝ := fun i => 1 / (q : ℝ) * ∑ β : Fin q, dmass c (Pi.single i ((0 : Fin q), β) : PString n q)
    with hcv
  have hcv_lo : ∀ i, 1 / (q : ℝ) + gam q t ≤ cv i := by
    intro i
    simp only [hcv]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin q))]
    have h0 : (Pi.single i ((0 : Fin q), (0 : Fin q)) : PString n q) = 0 := by
      rw [show ((0 : Fin q), (0 : Fin q)) = (0 : Fin q × Fin q) from rfl, Pi.single_zero]
    rw [h0, dmass_zero]
    have hsum : ((q : ℝ) - 1) * (kappa q * rho q ^ t) ≤
        ∑ β ∈ (univ : Finset (Fin q)).erase 0, dmass c (Pi.single i ((0 : Fin q), β) : PString n q) := by
      rw [← card_erase_zero, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun β hβ => hsurv i _ (fun h => (mem_erase.mp hβ).1
        (congrArg Prod.snd h)) rfl
    have hq0 : (0 : ℝ) < q := by linarith
    unfold gam
    rw [mul_add, mul_one]
    have : (q : ℝ) - 1 = (q : ℝ) * (((q : ℝ) - 1) / q) := by field_simp
    calc 1 / (q : ℝ) + ((q : ℝ) - 1) / q * (kappa q * rho q ^ t)
        = 1 / q + 1 / q * (((q : ℝ) - 1) * (kappa q * rho q ^ t)) := by ring
      _ ≤ _ := by gcongr
  -- circuit moments
  have hmomC : ∀ T ⊆ P, ∑ ω, pLaw (lawAvg (q := q) S) ω *
      ∏ i ∈ T, (if ω.1 i = ω.2 i then (1 : ℝ) else 0) = ∏ i ∈ T, cv i := by
    intro T hT
    rw [moment_pLaw (isLinAvg_lawAvg S) T]
    simp_rw [lawAvg_zsq hq S]
    exact circuit_moment hq c P hP hT
  have hpC0 : ∀ ω, 0 ≤ pLaw (lawAvg (q := q) S) ω := fun ω =>
    (isLinAvg_lawAvg S).2 _ (continuous_nsq_mul ω) fun U => mul_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)
  have hcv_hi : ∀ i ∈ P, cv i ≤ 1 := by
    intro i hi
    have h1 := hmomC {i} (by simpa using hi)
    have h0 := hmomC ∅ (empty_subset _)
    simp only [prod_singleton, prod_empty, mul_one] at h1 h0
    calc cv i = _ := h1.symm
      _ ≤ ∑ ω, pLaw (lawAvg (q := q) S) ω :=
          Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hpC0 ω) (by split_ifs <;> norm_num)
      _ = 1 := h0
  -- Haar moments
  set N : ℝ := (q : ℝ) ^ n with hN
  have hN0 : 0 ≤ N := by positivity
  have hN1 : N + 1 ≠ 0 := by positivity
  have hmomH : ∀ T : Finset (Fin n), ∑ ω, pLaw (haarLaw (n := n) (q := q)) ω *
      ∏ i ∈ T, (if ω.1 i = ω.2 i then (1 : ℝ) else 0) = N / (N + 1) * (1 / (q : ℝ)) ^ T.card + 1 / (N + 1) := by
    intro T
    rw [moment_pLaw isLinAvg_haarLaw T]
    simp_rw [haarLaw_zsq hq hn, ← hN]
    have hsplit : ∀ b : Reg n q, wT T b * (if b = 0 then 1 else 1 / (N + 1)) =
        wT T b * (1 / (N + 1)) + (if b = 0 then wT T b * (N / (N + 1)) else 0) := by
      intro b
      split_ifs
      · rw [← mul_add, ← add_div, add_comm 1 N, div_self hN1]
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_wT, Finset.sum_ite_eq', ite_eq_left (mem_univ _), wT_zero]
    ring
  -- the statistics as Booleans
  set B := collStat (q := q) P with hB
  set c1 : Fin n → ℝ := fun i => if i ∈ P then cv i else 1 with hc1
  set c2 : Fin n → ℝ := fun i => if i ∈ P then 1 / (q : ℝ) else 1 with hc2
  have hBC : ∀ T : Finset (Fin n), ∑ ω, pLaw (lawAvg (q := q) S) ω * ∏ i ∈ T, Rqc.ind01 (B ω i) =
      1 * ∏ i ∈ T, c1 i + 0 := by
    intro T
    simp_rw [hB, prod_ind_collStat]
    rw [hmomC _ (fun x hx => (mem_filter.mp hx).2), Finset.prod_filter, one_mul, add_zero]
  have hBH : ∀ T : Finset (Fin n), ∑ ω, pLaw (haarLaw (n := n) (q := q)) ω * ∏ i ∈ T, Rqc.ind01 (B ω i) =
      N / (N + 1) * ∏ i ∈ T, c2 i + 1 / (N + 1) := by
    intro T
    simp_rw [hB, prod_ind_collStat]
    rw [hmomH, hc2, ← Finset.prod_filter, Finset.prod_const]
  -- the test
  set m : ℝ := (P.card : ℝ) with hm
  set θ : ℝ := m * (1 / (q : ℝ) + gam q t / 2) with hθ
  set f : (Fin n → Bool) → ℝ := fun β => if θ ≤ ∑ i ∈ P, Rqc.ind01 (β i) then 1 else 0 with hf
  set acc : Reg n q × Reg n q → Bool := fun ω => decide (θ ≤ ∑ i ∈ P, Rqc.ind01 (B ω i)) with hacc
  have hacc_t : ∀ ω, (if acc ω = true then (1 : ℝ) else 0) = f (B ω) := by
    intro ω; by_cases h : θ ≤ ∑ i ∈ P, Rqc.ind01 (B ω i) <;> simp [hacc, hf, h]
  have hacc_f : ∀ ω, (if acc ω = false then (1 : ℝ) else 0) = 1 - f (B ω) := by
    intro ω; by_cases h : θ ≤ ∑ i ∈ P, Rqc.ind01 (B ω i) <;> simp [hacc, hf, h]
  set pc : ℝ := ∑ β, f β * Rqc.bernW c1 β with hpc
  set ph : ℝ := N / (N + 1) * ∑ β, f β * Rqc.bernW c2 β + 1 / (N + 1) * f (fun _ => true) with hph
  have hCt : lawAvg (q := q) S (fun U => parProb (collTest acc) U true) = pc := by
    rw [avg_parProb_collTest (isLinAvg_lawAvg S), Finset.sum_congr rfl fun ω _ => by rw [hacc_t],
      Rqc.sum_mul_eq_of_moments _ B c1 1 0 hBC f]
    ring
  have hCf : lawAvg (q := q) S (fun U => parProb (collTest acc) U false) = 1 - pc := by
    rw [avg_parProb_collTest (isLinAvg_lawAvg S), Finset.sum_congr rfl fun ω _ => by rw [hacc_f],
      Rqc.sum_mul_eq_of_moments _ B c1 1 0 hBC (fun β => 1 - f β)]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Rqc.sum_bernW]
    ring
  have hHt : haarLaw (n := n) (q := q) (fun U => parProb (collTest acc) U true) = ph := by
    rw [avg_parProb_collTest isLinAvg_haarLaw, Finset.sum_congr rfl fun ω _ => by rw [hacc_t],
      Rqc.sum_mul_eq_of_moments _ B c2 _ _ hBH f]
  have hHf : haarLaw (n := n) (q := q) (fun U => parProb (collTest acc) U false) = 1 - ph := by
    rw [avg_parProb_collTest isLinAvg_haarLaw, Finset.sum_congr rfl fun ω _ => by rw [hacc_f],
      Rqc.sum_mul_eq_of_moments _ B c2 _ _ hBH (fun β => 1 - f β)]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Rqc.sum_bernW]
    rw [hph]
    field_simp
    ring
  -- the error of the test
  have herr : parErr (lawAvg (q := q) S) (collTest acc) = |pc - ph| := by
    unfold parErr tv
    rw [Fintype.sum_bool]
    dsimp only
    rw [hCt, hCf, hHt, hHf]
    rw [show 1 - pc - (1 - ph) = -(pc - ph) by ring, abs_neg]
    ring
  refine ⟨collTest acc, ?_⟩
  rw [herr]
  -- Hoeffding
  have hPne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hPcard
    omega
  obtain ⟨i0, hi0⟩ := hPne
  have hγ0 := gam_nonneg hq t
  have hqinv : 0 ≤ 1 / (q : ℝ) ∧ 1 / (q : ℝ) ≤ 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; linarith⟩
  have hc1b : ∀ i, 0 ≤ c1 i ∧ c1 i ≤ 1 := by
    intro i
    by_cases hi : i ∈ P
    · simp only [hc1, hi, ite_true]
      exact ⟨le_trans (by linarith [hqinv.1]) (hcv_lo i), hcv_hi i hi⟩
    · simp [hc1, hi]
  have hc2b : ∀ i, 0 ≤ c2 i ∧ c2 i ≤ 1 := by
    intro i
    by_cases hi : i ∈ P
    · simp only [hc2, hi, ite_true]; exact hqinv
    · simp [hc2, hi]
  set E : ℝ := Real.exp (-(2 * (P.card : ℝ) * (gam q t / 2) ^ 2)) with hE
  have hlow : 1 - E ≤ pc := by
    have h := Rqc.bernW_lower_tail hc1b P (p := 1 / (q : ℝ) + gam q t) (δ := gam q t / 2)
      (by linarith [hqinv.1]) (le_trans (hcv_lo i0) (hcv_hi i0 hi0))
      (fun i hi => by simp only [hc1, hi, ite_true]; exact hcv_lo i) (by linarith)
    have hθ' : (P.card : ℝ) * (1 / (q : ℝ) + gam q t - gam q t / 2) = θ := by rw [hθ, hm]; ring
    rw [hθ'] at h
    have hsplit : pc = 1 - ∑ β, Rqc.bernW c1 β *
        (if ∑ i ∈ P, Rqc.ind01 (β i) < θ then 1 else 0) := by
      rw [hpc]
      have : ∀ β : Fin n → Bool, f β * Rqc.bernW c1 β =
          Rqc.bernW c1 β - Rqc.bernW c1 β * (if ∑ i ∈ P, Rqc.ind01 (β i) < θ then 1 else 0) := by
        intro β
        by_cases hβ : θ ≤ ∑ i ∈ P, Rqc.ind01 (β i)
        · simp [hf, hβ, not_lt.mpr hβ]
        · simp [hf, hβ, lt_of_not_ge hβ]
      rw [Finset.sum_congr rfl fun β _ => this β, Finset.sum_sub_distrib, Rqc.sum_bernW]
    rw [hsplit]
    linarith
  have hupX : ∑ β, f β * Rqc.bernW c2 β ≤ E := by
    have h := Rqc.bernW_upper_tail hc2b P (p := 1 / (q : ℝ)) (δ := gam q t / 2) hqinv.1 hqinv.2
      (fun i hi => by simp [hc2, hi]) (by linarith)
    have hθ' : (P.card : ℝ) * (1 / (q : ℝ) + gam q t / 2) = θ := by rw [hθ, hm]
    rw [hθ'] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun β _ => ?_)) h
    rw [hf, mul_comm]
  have hX0 : 0 ≤ ∑ β, f β * Rqc.bernW c2 β := Finset.sum_nonneg fun β _ =>
    mul_nonneg (by simp only [hf]; split_ifs <;> norm_num) (Rqc.bernW_nonneg hc2b β)
  have hup : ph ≤ E + 1 / (N + 1) := by
    have hf1 : f (fun _ => true) ≤ 1 := by simp only [hf]; split_ifs <;> norm_num
    have hNN : N / (N + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpos : 0 < 1 / (N + 1) := by positivity
    rw [hph]
    nlinarith
  have hEle : E ≤ Real.exp (-weakLowerExp n q t) := by
    rw [hE, Real.exp_le_exp, neg_le_neg_iff]
    exact weakLowerExp_le hq hPcard
  unfold weakLowerBound
  rw [← hN]
  have := le_abs_self (pc - ph)
  linarith

/-- **Theorem 8.1 for the error against parallel queries.** For `k ≥ 2` and `ε < weakLowerBound n q t`, the weak
`k`-error `WeakErrLe` of a schedule of depth `t` is not at most `ε`. -/
theorem not_weakErrLe_of_isLayered (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hS : IsLayered S t) (hε : ε < weakLowerBound n q t) : ¬ WeakErrLe (lawAvg (q := q) S) k ε := by
  intro hW
  obtain ⟨test, hb⟩ := weakDepthLower n q L t S hq hS
  have := hW 2 hk Unit Bool test
  linarith

/-- **Theorem 8.1 for weak designs.** -/
theorem weakDepthLowerErr : WeakDepthLowerErr := fun n q L t k S ε hq hk hS hε hW =>
  not_weakErrLe_of_isLayered n q L t k S ε hq hk hS hε (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

/-- The exponent at `q = 2`. -/
theorem weakLowerExp_two (n t : ℕ) : weakLowerExp n 2 t = (n : ℝ) / (72 * 25 ^ t) := by
  unfold weakLowerExp
  rw [pow_mul]
  norm_num

/-- **Theorem 8.1, qubits, for the error against parallel queries.** -/
theorem not_weakErrLe_of_isLayered_two (n L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hk : 2 ≤ k) (hS : IsLayered S t)
    (hε : ε < 1 - 2 * Real.exp (-((n : ℝ) / (72 * 25 ^ t))) - 1 / (2 ^ n + 1)) :
    ¬ WeakErrLe (lawAvg (q := 2) S) k ε := by
  apply not_weakErrLe_of_isLayered n 2 L t k S ε le_rfl hk hS
  unfold weakLowerBound
  rw [weakLowerExp_two]
  push_cast
  exact hε

/-- **Theorem 8.1, qubits.** -/
theorem weakDepthLowerQubit : WeakDepthLowerQubit := fun n L t k S ε hk hS hε hW =>
  not_weakErrLe_of_isLayered_two n L t k S ε hk hS hε (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

/-- **Depth needed**, from the error against parallel queries. -/
theorem depthNecessary_of_weakErrLe (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hS : IsLayered S t) (hε1 : ε < 1) (hN : 2 / (1 - ε) ≤ (q : ℝ) ^ n + 1) (hW : WeakErrLe (lawAvg (q := q) S) k ε) :
    Real.log n - Real.log (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 * Real.log (4 / (1 - ε))) ≤
      2 * t * Real.log ((q : ℝ) ^ 2 + 1) := by
  obtain ⟨test, hb⟩ := weakDepthLower n q L t S hq hS
  have hle := hW 2 hk Unit Bool test
  have h0 := WeakLower.parErr_nonneg (μ := lawAvg (q := q) S) test
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set γ : ℝ := 1 - ε with hγ
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  have hNpos : 0 < (q : ℝ) ^ n + 1 := by positivity
  have hinv : 1 / ((q : ℝ) ^ n + 1) ≤ γ / 2 := by
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hγ0] at hN
    nlinarith
  set X := weakLowerExp n q t with hX
  have hexp : γ / 4 ≤ Real.exp (-X) := by
    unfold weakLowerBound at hb
    rw [← hX] at hb
    linarith
  have hlog4 : 0 < Real.log (4 / γ) := Real.log_pos (by rw [lt_div_iff₀ hγ0]; linarith)
  have hXle : X ≤ Real.log (4 / γ) := by
    have := Real.log_le_log (by positivity) hexp
    rw [Real.log_exp] at this
    rw [show (4 : ℝ) / γ = (γ / 4)⁻¹ by field_simp, Real.log_inv]
    linarith
  set A : ℝ := ((q : ℝ) ^ 2 + 1) ^ (2 * t) with hA
  have hA0 : 0 < A := by positivity
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  set C : ℝ := 2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hn' : (n : ℝ) ≤ C * Real.log (4 / γ) * A := by
    rw [hX, weakLowerExp, div_le_iff₀ (by positivity)] at hXle
    rw [hC, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hXle]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log hnpos hn'
  rw [Real.log_mul (by positivity) (by positivity), hA, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Depth needed.** -/
theorem weakDepthNecessary : WeakDepthNecessary := fun n q L t k S ε hq hk hn hS hε1 hN hW =>
  depthNecessary_of_weakErrLe n q L t k S ε hq hk hn hS hε1 hN
    (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hW)

end StrongKDesign
