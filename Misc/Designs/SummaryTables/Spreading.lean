import Designs.CutBounds.LightCone
import Designs.Graphs.Staircase
import Designs.LowerBounds.ChainDepth.Additive
import Designs.LowerBounds.StarSweeps.Proof
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Designs.TwoCopies.WeightFunction.WindowDesigns
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Misc.Designs.Sharpenings.GridStrongAdd.Proof

/-!
# Operator spreading and the 2-design time

An operator on one site has spread when its influence (`RandomSchedule.influence`) on every other site is at least `1/4`;
the value for a Haar random unitary is at least `3/4`. The theorems compare the time after which this holds with the time
after which the circuit is a strong 2-design, and with the time after which the light cones are full.

## Main results

* `periodicSpreading : PeriodicSpreading`: for independent copies of any random block, `T_spread ≤ T_2(ε)` and
  `T_2(ε) ≤ 146 log(n/ε) T_spread`, for `ε ≤ 1/2`.
* `periodicCircuitSpreading : PeriodicCircuitSpreading`: the same for every fixed periodic circuit with a connected period.
  Then both times are finite.
* `gridSpreading : GridSpreading`: on the `D`-dimensional grid of side `L = n^(1/D)` both times are at least `D (L − 1)`
  layers, and for brickwork they are at most a constant times `D³ L`.
* `influenceNeedsLightCone : InfluenceNeedsLightCone`: the influence is `0` outside the light cone, so an operator never
  spreads before the light cones are full.
* `starSpreadingSlow : StarSpreadingSlow`: on the star the light cones are full after two sweeps, but an operator spreads
  to all sites only after at least `(n − 1)/(4 q²)` sweeps.
* `lineFrontSpeed : LineFrontSpeed`: in one-dimensional brickwork the support of an operator spreads at the speed
  `(q² − 1)/(q² + 1)` per layer, that is `3/5` for qubits, with inverse `5/3`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign scheduleLaw circuitLaw)

variable {n q : ℕ}

/-! ## Statements -/

/-- `τ` independent copies of the random block `B`, one after the other. If `B` is one fixed list of gates, this is the
periodic circuit of `τ` periods. -/
abbrev periods (B : RandomSchedule n) (τ : ℕ) : RandomSchedule n := RandomSchedule.concat (List.replicate τ B)

/-- The first number of periods after which the operator `a`, placed at any site, has influence at least `1/4` on every
other site. It is `0` if there is no such number. -/
def spreadTime (B : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ) : ℕ :=
  sInf {τ | (periods B τ).Influences (1 / 4) a}

/-- The first number of periods after which the circuit is a strong 2-design with additive error `ε`. It is `0` if there is
no such number. -/
def twoDesignTime (q : ℕ) (B : RandomSchedule n) (ε : ℝ) : ℕ :=
  sInf {T | IsStrongDesign (scheduleLaw q (periods B T)) 2 ε}

/-- **The 2-design time is the spreading time, up to a logarithm.** Let `B` be any random block, `a` any one-site operator
that is not a scalar, and `ε ≤ 1/2`.
* If `τ` periods are a strong `k`-design with error `ε`, `k ≥ 2`, then `a` has spread after `τ` periods.
* If `a` has spread after `τ` periods, then every number `T ≥ 145 log(n/ε) τ` of periods gives a strong 2-design with
  error `ε`.
* So if `a` spreads at all, then `T_spread ≤ T_2(ε) ≤ 146 log(n/ε) T_spread`. -/
def PeriodicSpreading : Prop :=
  ∀ (n q : ℕ) [NeZero q] (B : RandomSchedule n) (a : Matrix (Fin q) (Fin q) ℂ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → NotScalar a → 0 < ε → ε ≤ 1 / 2 →
    (∀ k τ : ℕ, 2 ≤ k → IsStrongDesign (scheduleLaw q (periods B τ)) k ε → (periods B τ).Influences (1 / 4) a) ∧
    (∀ τ T : ℕ, (periods B τ).Influences (1 / 4) a → 145 * Real.log (n / ε) * τ ≤ T →
      IsStrongDesign (scheduleLaw q (periods B T)) 2 ε) ∧
    ((∃ τ, (periods B τ).Influences (1 / 4) a) →
      spreadTime B a ≤ twoDesignTime q B ε ∧
      (twoDesignTime q B ε : ℝ) ≤ 146 * Real.log (n / ε) * spreadTime B a)

/-- **Every periodic circuit.** Let the gates of one period `B₀` connect all sites. Then every one-site operator that is not
a scalar spreads after finitely many periods, and `T_spread ≤ T_2(ε) ≤ 146 log(n/ε) T_spread` for `ε ≤ 1/2`. Here `T_2(ε)`
is the first `T` for which the circuit `B₀ B₀ ⋯ B₀` with `T` periods is a strong 2-design with error `ε`. -/
def PeriodicCircuitSpreading : Prop :=
  ∀ (n q : ℕ) [NeZero q] (B₀ : List (Edge n)) (a : Matrix (Fin q) (Fin q) ℂ) (ε : ℝ),
    2 ≤ n → 2 ≤ q → IsWindow B₀ → NotScalar a → 0 < ε → ε ≤ 1 / 2 →
    (∀ T, scheduleLaw q (periods (RandomSchedule.fixed B₀) T) = circuitLaw q (List.replicate T B₀).flatten.get) ∧
    (∃ τ, (periods (RandomSchedule.fixed B₀) τ).Influences (1 / 4) a) ∧
    spreadTime (RandomSchedule.fixed B₀) a ≤ twoDesignTime q (RandomSchedule.fixed B₀) ε ∧
    (twoDesignTime q (RandomSchedule.fixed B₀) ε : ℝ) ≤
      146 * Real.log (n / ε) * spreadTime (RandomSchedule.fixed B₀) a

/-- **Spreading and 2-designs on the `D`-dimensional grid of side `L`**, with `n = L^D` sites, so `L = n^(1/D)`.
* For any circuit of `R` layers of disjoint gates on grid edges, fixed or random, an operator can have positive influence
  on every other site only if `R ≥ D (L − 1)`.
* For brickwork with the `2 D` types of layers in any periodic order: every depth `T ≥ 140 D³ L` spreads every one-site
  operator; a strong `k`-design with error at most `1/2`, `k ≥ 2`, needs depth `T ≥ D (L − 1)`; and every depth
  `T ≥ 120 D³ L + 52 D log(1/ε)` gives a strong 2-design with error `ε`. -/
def GridSpreading : Prop :=
  (∀ (L D q R : ℕ) [NeZero q] (X : RandomSchedule (L ^ D)) (a : Matrix (Fin q) (Fin q) ℂ) (c : ℝ),
    2 ≤ q → NotScalar a → 0 < c →
    (∀ ω, IsLayered (X.sched ω).get R ∧ ∀ e ∈ X.sched ω, gridDAdj L D e.1.1 e.1.2) →
    X.Influences c a → D * (L - 1) ≤ R) ∧
  ∀ (L D q T : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (a : Matrix (Fin q) (Fin q) ℂ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → IsBrickOrder D σ → NotScalar a →
    (140 * (D : ℝ) ^ 3 * L ≤ T → (RandomSchedule.fixed (brickwork L D T σ)).Influences (1 / 4) a) ∧
    (∀ (k : ℕ) (ε : ℝ), 2 ≤ k → ε ≤ 1 / 2 →
      IsStrongDesign (circuitLaw q (brickwork L D T σ).get) k ε → D * (L - 1) ≤ T) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → 120 * (D : ℝ) ^ 3 * L + 52 * D * Real.log (1 / ε) ≤ T →
      IsStrongDesign (circuitLaw q (brickwork L D T σ).get) 2 ε)

/-- **An operator does not spread faster than the light cone.** For a fixed circuit `S` and a one-site operator `a` that is
not a scalar: the influence of the site `x` on a site outside the light cone of `x` is `0`. So if `a` has positive
influence on every other site from every site, then the light cones of all sites are full, for `S` and for the reversed
circuit. -/
def InfluenceNeedsLightCone : Prop :=
  ∀ (n q : ℕ) [NeZero q] (S : List (Edge n)) (a : Matrix (Fin q) (Fin q) ℂ), 2 ≤ q → NotScalar a →
    (∀ x y : Fin n, y ∉ lightcone S.get {x} → (RandomSchedule.fixed S).influence a x y = 0) ∧
    ∀ c : ℝ, 0 < c → (RandomSchedule.fixed S).Influences c a →
      ∀ x : Fin n, lightcone S.get {x} = Finset.univ ∧ lightcone (rev S.get) {x} = Finset.univ

/-- **On the star operators spread much more slowly than the light cone.** Let `B₀` have every edge of the star with centre
`c` once, in any order, and repeat it `R` times.
* For `R ≥ 2` the light cone of every site is full, for the circuit and for the reversed circuit.
* A one-site operator that is not a scalar has influence at least `1/4` on every other site, from every site, only if
  `R ≥ (n − 1)/(4 q²)`.
* The circuit is a strong `k`-design with additive error `ε`, `k ≥ 2`, only if `R ≥ (1 − 1/q² − ε)(n − 1)/q²`.

A sweep of the star has `n − 1` gates and also depth `n − 1`, because all of its gates act on the centre. -/
def StarSpreadingSlow : Prop :=
  ∀ (n q χ : ℕ) [NeZero q] (c : Fin n) (B₀ : List (Edge n)) (a : Matrix (Fin q) (Fin q) ℂ) (R : ℕ),
    2 ≤ n → 2 ≤ q → LayeredSweep (starGraph c) χ B₀ → NotScalar a →
    (2 ≤ R → ∀ x : Fin n, lightcone (List.replicate R B₀).flatten.get {x} = Finset.univ ∧
      lightcone (rev (List.replicate R B₀).flatten.get) {x} = Finset.univ) ∧
    ((RandomSchedule.fixed (List.replicate R B₀).flatten).Influences (1 / 4) a →
      ((n : ℝ) - 1) / (4 * (q : ℝ) ^ 2) ≤ R) ∧
    (∀ (k : ℕ) (ε : ℝ), 2 ≤ k → IsStrongDesign (circuitLaw q (List.replicate R B₀).flatten.get) k ε →
      (1 - 1 / (q : ℝ) ^ 2 - ε) * ((n : ℝ) - 1) / (q : ℝ) ^ 2 ≤ R)

/-- **The speed of an operator in one-dimensional brickwork.** For every `q ≥ 2` and either type of first layer, the mean
distance to the right that the support of a one-site operator has reached after `T` layers, divided by `T`, tends to
`(q² − 1)/(q² + 1)`. This holds for conjugation by the circuit and by its inverse. For qubits the inverse of this speed is
`5/3`, the constant in the depth of the strong 2-design (`GridStrongAddSharp` with `D = 1`). -/
def LineFrontSpeed : Prop :=
  (∀ (q : ℕ) (σ : ℕ → Fin 1 × Fin 2), 2 ≤ q → IsBrickOrder 1 σ →
    IsFrontSpeed q 1 (fun T => brickwork (2 * T + 1) 1 T σ) (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1)) ∧
    IsFrontSpeed q 1 (fun T => (brickwork (2 * T + 1) 1 T σ).reverse) (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1))) ∧
  1 / (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 + 1)) = 5 / 3

/-! ## The influence outside the light cone -/

theorem subset_foldr_lcStep : ∀ (l : List (Edge n)) (T : Finset (Fin n)), T ⊆ l.foldr lcStep T
  | [], _ => fun _ hx => hx
  | e :: l, T => fun x hx => by
    rw [List.foldr_cons, mem_lcStep]
    exact Or.inl (subset_foldr_lcStep l T hx)

theorem foldl_lcStep_mono : ∀ (l : List (Edge n)) (V W : Finset (Fin n)), V ⊆ W →
    l.foldl (fun T e => lcStep e T) V ⊆ l.foldl (fun T e => lcStep e T) W
  | [], _, _, h => h
  | e :: l, V, W, h => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_lcStep_mono l _ _ (lcStep_mono e h)

/-- Folding the reversed list from the left is folding the list from the right. -/
theorem foldl_reverse_lcStep : ∀ (l : List (Edge n)) (T : Finset (Fin n)),
    l.reverse.foldl (fun T e => lcStep e T) T = l.foldr lcStep T
  | [], _ => rfl
  | e :: l, T => by
    rw [List.reverse_cons, List.foldl_append, foldl_reverse_lcStep l T, List.foldl_cons, List.foldl_nil, List.foldr_cons]

/-- The voter model never reaches a site outside the light cone. -/
theorem hit_eq_zero (q : ℕ) (x : Fin n) : ∀ (l : List (Edge n)) (V : Finset (Fin n)),
    x ∉ l.foldl (fun T e => lcStep e T) V → Coins.ex q l V (fun D => if x ∈ D then (1 : ℝ) else 0) = 0
  | [], V, h => by
    have h' : x ∉ V := h
    rw [Coins.ex_nil]
    exact ite_eq_right h'
  | e :: l, V, h => by
    rw [List.foldl_cons] at h
    have h1 : ∀ β : Bool, Coins.ex q l (Coins.step V e β) (fun D => if x ∈ D then (1 : ℝ) else 0) = 0 := fun β =>
      hit_eq_zero q x l _ fun hx => h (foldl_lcStep_mono l _ _ (ConeLower.step_subset_lcStep V e β) hx)
    rw [Coins.ex_cons, h1 true, h1 false, mul_zero, mul_zero, add_zero]

section Influence

variable [NeZero q] {a : Matrix (Fin q) (Fin q) ℂ}

private theorem influence_eq_zero_of_ex (hq : 2 ≤ q) (X : RandomSchedule n) (ha : NotScalar a) {x y : Fin n}
    (h : ∀ ω, Coins.ex q (X.sched ω) {y} (fun D => if x ∈ D then (1 : ℝ) else 0) = 0) : X.influence a x y = 0 := by
  rw [X.influence_eq_voterInfluence hq ha x y]
  unfold RandomSchedule.voterInfluence RandomSchedule.mean
  exact Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (h ω)

/-- The influence of `x` on a site outside the backward light cone of `x` is `0`. -/
theorem influence_eq_zero_of_cone (hq : 2 ≤ q) (X : RandomSchedule n) (ha : NotScalar a) {x y : Fin n}
    (h : ∀ ω, y ∉ (X.sched ω).foldr lcStep {x}) : X.influence a x y = 0 := by
  refine influence_eq_zero_of_ex hq X ha fun ω => ?_
  rw [ex_mem_reverse hq (X.sched ω) x y]
  refine hit_eq_zero q y (X.sched ω).reverse {x} ?_
  rw [foldl_reverse_lcStep]
  exact h ω

/-- The influence on `y` of a site outside the forward light cone of `y` is `0`. -/
theorem influence_eq_zero_of_cone_rev (hq : 2 ≤ q) (X : RandomSchedule n) (ha : NotScalar a) {x y : Fin n}
    (h : ∀ ω, x ∉ (X.sched ω).reverse.foldr lcStep {y}) : X.influence a x y = 0 := by
  refine influence_eq_zero_of_ex hq X ha fun ω => hit_eq_zero q x (X.sched ω) {y} ?_
  have h1 := foldl_reverse_lcStep (X.sched ω).reverse {y}
  rw [List.reverse_reverse] at h1
  rw [h1]
  exact h ω

end Influence

theorem lightcone_get (S : List (Edge n)) (T : Finset (Fin n)) : lightcone S.get T = S.foldr lcStep T := by
  unfold lightcone
  rw [List.ofFn_get]

theorem lightcone_rev_get (S : List (Edge n)) (T : Finset (Fin n)) :
    lightcone (rev S.get) T = S.reverse.foldr lcStep T := by
  unfold lightcone
  rw [StrongDesign.ofFn_rev, List.ofFn_get]

/-- **The influence is `0` outside the light cone** (`InfluenceNeedsLightCone`). -/
theorem influenceNeedsLightCone : InfluenceNeedsLightCone := by
  intro n q _ S a hq ha
  refine ⟨fun x y hy => ?_, fun c hc h x => ⟨?_, ?_⟩⟩
  · rw [lightcone_get] at hy
    exact influence_eq_zero_of_cone hq (RandomSchedule.fixed S) ha fun _ => hy
  · rw [lightcone_get]
    refine Finset.eq_univ_iff_forall.2 fun y => ?_
    by_contra hy
    have hne : x ≠ y := fun hxy => hy (subset_foldr_lcStep S {x} (Finset.mem_singleton.2 hxy.symm))
    have h1 := h x y hne
    have h2 : (RandomSchedule.fixed S).influence a x y = 0 :=
      influence_eq_zero_of_cone hq (RandomSchedule.fixed S) ha fun _ => hy
    linarith only [h1, h2, hc]
  · rw [lightcone_rev_get]
    refine Finset.eq_univ_iff_forall.2 fun y => ?_
    by_contra hy
    have hne : y ≠ x := fun hxy => hy (subset_foldr_lcStep S.reverse {x} (Finset.mem_singleton.2 hxy))
    have h1 := h y x hne
    have h2 : (RandomSchedule.fixed S).influence a y x = 0 :=
      influence_eq_zero_of_cone_rev hq (RandomSchedule.fixed S) ha fun _ => hy
    linarith only [h1, h2, hc]

/-! ## Periodic circuits -/

section Periodic

variable [NeZero q] {a : Matrix (Fin q) (Fin q) ℂ}

/-- In a strong design with error at most `1/2` every one-site operator has spread. -/
theorem influences_of_isStrongDesign (hn : 2 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {k : ℕ} {ε : ℝ} (hk : 2 ≤ k)
    (hε : ε ≤ 1 / 2) (ha : NotScalar a) (hdes : IsStrongDesign (scheduleLaw q X) k ε) : X.Influences (1 / 4) a := by
  intro x y _
  have hS : SErrLe (randLaw q X) k ε := (ApproxDesign.isStrongDesign_scheduleLaw_iff X k ε).1 hdes
  have hS2 : SErrLe (randLaw q X) 2 ε := fun r hr w => hS r (hr.trans hk) w
  obtain ⟨e, he⟩ := influenceLower n q hq hn X a ha Query.fwd Query.adj (by decide) x y
  have h1 := he.trans (sErrLe_randLaw_two_iff.1 hS2 Query.fwd Query.adj _ e)
  have h2 := haar_ge hq hn
  linarith only [h1, h2, hε]

/-- Without gates an operator does not spread. -/
theorem one_le_of_influences (hn : 2 ≤ n) (hq : 2 ≤ q) (ha : NotScalar a) {B : RandomSchedule n} {τ : ℕ}
    (h : (periods B τ).Influences (1 / 4) a) : 1 ≤ τ := by
  by_contra h0
  have h1 : τ = 0 := by omega
  rw [h1] at h
  obtain ⟨x, hx⟩ : ∃ x : Fin n, x.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hne : x ≠ y := fun hxy => by
    rw [hxy] at hx
    omega
  have h2 := h x y hne
  have h0' : periods B 0 = RandomSchedule.fixed [] := rfl
  have h3 : (periods B 0).influence a x y = 0 := by
    rw [h0']
    refine influence_eq_zero_of_cone hq (RandomSchedule.fixed []) ha fun _ => ?_
    show y ∉ ({x} : Finset (Fin n))
    exact fun hy' => hne (Finset.mem_singleton.1 hy').symm
  linarith only [h2, h3]

/-- `log(n/ε) ≥ 1` for `n ≥ 2` and `ε ≤ 1/2`, and `log(n²/ε) ≤ 2 log(n/ε)`. -/
private theorem log_bounds (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    1 ≤ Real.log (n / ε) ∧ Real.log ((n : ℝ) ^ 2 / ε) ≤ 2 * Real.log (n / ε) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  constructor
  · rw [Real.le_log_iff_exp_le (div_pos hn0 hε), le_div_iff₀ hε]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 1 * ε ≤ 4 * (1 / 2) :=
      mul_le_mul (by linarith only [h1]) hε2 hε.le (by norm_num)
    linarith only [h2, hn']
  · have h1 : Real.log ε ≤ 0 := Real.log_nonpos hε.le (by linarith only [hε2])
    rw [Real.log_div (pow_ne_zero 2 hn0.ne') hε.ne', Real.log_div hn0.ne' hε.ne', Real.log_pow, Nat.cast_ofNat]
    linarith only [h1]

/-- After `145 log(n/ε)` spreading times the circuit is a strong 2-design. -/
theorem isStrongDesign_of_influences (hn : 2 ≤ n) (hq : 2 ≤ q) (ha : NotScalar a) {B : RandomSchedule n} {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {τ T : ℕ} (h : (periods B τ).Influences (1 / 4) a)
    (hT : 145 * Real.log (n / ε) * τ ≤ T) : IsStrongDesign (scheduleLaw q (periods B T)) 2 ε := by
  have hτ := one_le_of_influences hn hq ha h
  obtain ⟨l1, l2⟩ := log_bounds hn hε hε2
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have h1 : 72 * Real.log ((n : ℝ) ^ 2 / ε) + 1 ≤ 145 * Real.log (n / ε) := by linarith only [l1, l2]
  have h2 : (τ : ℝ) * (72 * Real.log ((n : ℝ) ^ 2 / ε) + 1) ≤ T := by
    refine (mul_le_mul_of_nonneg_left h1 hτ0).trans ?_
    rw [mul_comm (τ : ℝ)]
    exact hT
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (periods B T) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  exact (influenceTime n q hq hn B a τ ha hτ).2 h ε T hε (by linarith only [hε2]) h2 Q₁ Q₂ α x

end Periodic

/-- **The 2-design time is the spreading time, up to a logarithm** (`PeriodicSpreading`). -/
theorem periodicSpreading : PeriodicSpreading := by
  intro n q _ B a ε hn hq ha hε hε2
  refine ⟨fun k τ hk h => influences_of_isStrongDesign hn hq hk hε2 ha h,
    fun τ T h hT => isStrongDesign_of_influences hn hq ha hε hε2 h hT, fun hne => ?_⟩
  have hs : (periods B (spreadTime B a)).Influences (1 / 4) a :=
    Nat.sInf_mem (s := {τ | (periods B τ).Influences (1 / 4) a}) hne
  have hs1 : (1 : ℝ) ≤ (spreadTime B a : ℝ) := Nat.one_le_cast.2 (one_le_of_influences hn hq ha hs)
  obtain ⟨l1, -⟩ := log_bounds hn hε hε2
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈145 * Real.log (n / ε) * (spreadTime B a : ℝ)⌉₊ := ⟨_, rfl⟩
  have hN1 : 145 * Real.log (n / ε) * (spreadTime B a : ℝ) ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have h0 : 0 ≤ 145 * Real.log (n / ε) * (spreadTime B a : ℝ) :=
    mul_nonneg (by linarith only [l1]) (by linarith only [hs1])
  have hN2 : (N : ℝ) < 145 * Real.log (n / ε) * (spreadTime B a : ℝ) + 1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one h0
  have hdes : IsStrongDesign (scheduleLaw q (periods B N)) 2 ε := isStrongDesign_of_influences hn hq ha hε hε2 hs hN1
  have hT : IsStrongDesign (scheduleLaw q (periods B (twoDesignTime q B ε))) 2 ε :=
    Nat.sInf_mem (s := {T | IsStrongDesign (scheduleLaw q (periods B T)) 2 ε}) ⟨N, hdes⟩
  have hle : twoDesignTime q B ε ≤ N :=
    Nat.sInf_le (s := {T | IsStrongDesign (scheduleLaw q (periods B T)) 2 ε}) hdes
  refine ⟨Nat.sInf_le (s := {τ | (periods B τ).Influences (1 / 4) a})
    (influences_of_isStrongDesign hn hq le_rfl hε2 ha hT), ?_⟩
  have h1 : (twoDesignTime q B ε : ℝ) ≤ N := Nat.cast_le.2 hle
  have h2 : (1 : ℝ) ≤ Real.log (n / ε) * (spreadTime B a : ℝ) := by
    have h := mul_le_mul l1 hs1 zero_le_one (by linarith only [l1])
    rwa [one_mul] at h
  linarith only [h1, h2, hN2]

private theorem mean_periods_fixed (B₀ : List (Edge n)) (T : ℕ) (f : List (Edge n) → ℝ) :
    (periods (RandomSchedule.fixed B₀) T).mean f = f (List.replicate T B₀).flatten := by
  induction T generalizing f with
  | zero => exact RandomSchedule.mean_concat_nil f
  | succ T ih =>
    unfold periods at ih ⊢
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, ih, List.replicate_succ,
      List.flatten_cons]

/-- The law of `T` periods of a fixed circuit. -/
theorem scheduleLaw_periods_fixed (B₀ : List (Edge n)) (T : ℕ) :
    scheduleLaw q (periods (RandomSchedule.fixed B₀) T) = circuitLaw q (List.replicate T B₀).flatten.get := by
  rw [← ApproxDesign.scheduleLaw_fixed_list]
  refine scheduleLaw_congr fun f => ?_
  rw [mean_periods_fixed, RandomSchedule.mean_fixed]

/-- **Every periodic circuit** (`PeriodicCircuitSpreading`). -/
theorem periodicCircuitSpreading : PeriodicCircuitSpreading := by
  intro n q _ B₀ a ε hn hq hB ha hε hε2
  have hex : ∃ τ, (periods (RandomSchedule.fixed B₀) τ).Influences (1 / 4) a := by
    have l0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨R, hR⟩ := exists_nat_ge
      ((16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / (1 / 2))) / Real.log 2)
    have hR' : 16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / (1 / 2)) ≤ Real.log 2 * R := by
      rw [div_le_iff₀ l0] at hR
      rw [mul_comm (Real.log 2)]
      exact hR
    have hW : HasWindows (List.replicate R B₀).flatten.get R IsWindow :=
      (hasWindows_get_iff _ _ _).2 (hasWindowsL_replicate hB R)
    have hdes : IsStrongDesign (circuitLaw q (List.replicate R B₀).flatten.get) 2 (1 / 2) := by
      refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ 2 (1 / 2)).2 ?_
      refine sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
      exact strongDesignUniversal n q _ R (List.replicate R B₀).flatten.get (1 / 2) hn hq (by norm_num) (by norm_num)
        hW hR' Q₁ Q₂ α x
    rw [← scheduleLaw_periods_fixed] at hdes
    exact ⟨R, influences_of_isStrongDesign hn hq le_rfl le_rfl ha hdes⟩
  obtain ⟨h1, h2⟩ := (periodicSpreading n q (RandomSchedule.fixed B₀) a ε hn hq ha hε hε2).2.2 hex
  exact ⟨fun T => scheduleLaw_periods_fixed B₀ T, hex, h1, h2⟩

/-! ## The grid -/

/-- A potential that changes by at most one along every gate, and exceeds `φ y + R` at `x`: after `R` layers `x` is outside
the light cone of `y`. -/
theorem notMem_foldr_of_potential {R : ℕ} {l : List (Edge n)} (hS : IsLayered l.get R) (φ : Fin n → ℕ)
    (hφ : ∀ e ∈ l, φ e.1.1 ≤ φ e.1.2 + 1 ∧ φ e.1.2 ≤ φ e.1.1 + 1) {y x : Fin n} (hxy : φ y + R < φ x) :
    x ∉ l.foldr lcStep {y} := by
  obtain ⟨ls, hlen, hP, hSl⟩ := hS
  rw [List.ofFn_get] at hSl
  intro hx
  rw [hSl, List.foldr_flatten] at hx
  have hL : ∀ M ∈ ls, ∀ e ∈ M, φ e.1.1 ≤ φ e.1.2 + 1 ∧ φ e.1.2 ≤ φ e.1.1 + 1 := fun M hM e he =>
    hφ e (by rw [hSl]; exact List.mem_flatten.2 ⟨M, hM, he⟩)
  have h1 := foldr_layers_le φ {y} (φ y) (fun z hz => le_of_eq (congrArg φ (Finset.mem_singleton.1 hz))) ls hP hL x hx
  omega

private theorem grid_depth_of_influences {L D R : ℕ} [NeZero q] {X : RandomSchedule (L ^ D)}
    {a : Matrix (Fin q) (Fin q) ℂ} {c : ℝ} (hq : 2 ≤ q) (ha : NotScalar a) (hc : 0 < c)
    (hX : ∀ ω, IsLayered (X.sched ω).get R ∧ ∀ e ∈ X.sched ω, gridDAdj L D e.1.1 e.1.2) (h : X.Influences c a) :
    D * (L - 1) ≤ R := by
  by_contra hlt
  have hR : R < D * (L - 1) := not_le.1 hlt
  have hL : 0 < L := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hR
    simp at hR
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (L ^ D) → ℕ, ∀ x, φ x = ∑ i, (finFunctionFinEquiv.symm x i).1 :=
    ⟨fun x => ∑ i, (finFunctionFinEquiv.symm x i).1, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (L ^ D), φ y = 0 := by
    refine ⟨finFunctionFinEquiv fun _ : Fin D => (⟨0, hL⟩ : Fin L), ?_⟩
    rw [hφ]
    simp
  obtain ⟨x, hx⟩ : ∃ x : Fin (L ^ D), φ x = D * (L - 1) := by
    refine ⟨finFunctionFinEquiv fun _ : Fin D => (⟨L - 1, by omega⟩ : Fin L), ?_⟩
    rw [hφ]
    simp
  have hne : y ≠ x := fun hyx => by
    rw [hyx, hx] at hy
    rw [hy] at hR
    exact Nat.not_lt_zero _ hR
  have h1 := h y x hne
  have h2 : X.influence a y x = 0 := by
    refine influence_eq_zero_of_cone hq X ha fun ω => ?_
    refine notMem_foldr_of_potential (hX ω).1 φ (fun e he => ?_) (by rw [hy, hx, zero_add]; exact hR)
    rw [hφ, hφ]
    exact GridD.adjF_pot ((GridD.gridDAdj_iff _ _).1 ((hX ω).2 e he))
  linarith only [h1, h2, hc]

private theorem brickwork_layers {L D : ℕ} (T : ℕ) (σ : ℕ → Fin D × Fin 2) :
    IsLayered (brickwork L D T σ).get T ∧ ∀ e ∈ brickwork L D T σ, gridDAdj L D e.1.1 e.1.2 := by
  refine ⟨GridDBrick.brickwork_layered (List.ofFn_get _), fun e he => ?_⟩
  unfold brickwork at he
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 he
  exact GridDBrick.gridDAdj_of_mem_brickLayer ht

/-- The depth of `TwoDesignBrickwork` in the form `120 D³ L + 52 D log(1/ε)`. -/
private theorem brickwork_design {L D T : ℕ} [NeZero q] {σ : ℕ → Fin D × Fin 2} (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q)
    (hσ : IsBrickOrder D σ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : 120 * (D : ℝ) ^ 3 * L + 52 * D * Real.log (1 / ε) ≤ T) :
    IsStrongDesign (circuitLaw q (brickwork L D T σ).get) 2 ε := by
  refine twoDesignBrickwork L D q T _ σ (brickwork L D T σ).get ε hD hL hq hε hε1 hσ (List.ofFn_get _) ?_
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith only [hL2]
  have hLD : (0 : ℝ) < (L : ℝ) ^ D := pow_pos hL0 D
  have e : Real.log (2 * (L : ℝ) ^ D / ε) = Real.log 2 + D * Real.log L + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (mul_pos two_pos hLD).ne' (one_div_pos.2 hε).ne',
      Real.log_mul two_ne_zero hLD.ne', Real.log_pow]
  rw [e]
  have l2 := Real.log_two_lt_d9
  have lL := Real.log_le_sub_one_of_pos hL0
  obtain ⟨A, hA⟩ : ∃ A, A = Real.log 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Real.log (L : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hE] at hT
  rw [← hA] at l2
  rw [← hM] at lL
  rw [← hA, ← hM, ← hE]
  have hA7 : A ≤ 7 / 10 := l2.le.trans (by norm_num)
  have i1 : (D : ℝ) * M ≤ D * (L - 1) := mul_le_mul_of_nonneg_left lL (by linarith only [hD1])
  have i2 : (D : ℝ) * L ≤ (D : ℝ) ^ 2 * L :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hD1 (by norm_num)) hL0.le
  have i3 : 26 * (A + D * M) + 1 ≤ 26 * ((D : ℝ) ^ 2 * L) := by
    have h1 : (D : ℝ) * (L - 1) = D * L - D := by ring
    rw [h1] at i1
    linarith only [i1, i2, hA7, hD1]
  have i4 := mul_le_mul_of_nonneg_left i3 (show (0 : ℝ) ≤ 2 * D by linarith only [hD1])
  have e1 : 2 * (D : ℝ) * (34 * (D : ℝ) ^ 2 * L + 26 * (A + D * M + E) + 1) =
      68 * (D : ℝ) ^ 3 * L + 52 * D * E + 2 * D * (26 * (A + D * M) + 1) := by ring
  have e2 : 2 * (D : ℝ) * (26 * ((D : ℝ) ^ 2 * L)) = 52 * (D : ℝ) ^ 3 * L := by ring
  rw [e2] at i4
  rw [e1]
  linarith only [i4, hT]

/-- **Spreading and 2-designs on the grid** (`GridSpreading`). -/
theorem gridSpreading : GridSpreading := by
  refine ⟨fun L D q R _ X a c hq ha hc hX h => grid_depth_of_influences hq ha hc hX h, ?_⟩
  intro L D q T _ σ a hD hL hq hσ ha
  have hn : 2 ≤ L ^ D := hL.trans (Nat.le_self_pow (by omega) L)
  have hlaw := ApproxDesign.scheduleLaw_fixed_list (q := q) (brickwork L D T σ)
  refine ⟨fun hT => ?_, fun k ε hk hε hdes => ?_, fun ε hε hε1 hT => brickwork_design hD hL hq hσ hε hε1 hT⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have h1 : (D : ℝ) * 2 ≤ (D : ℝ) ^ 3 * L :=
      mul_le_mul (le_self_pow₀ hD1 (by norm_num)) hL2 (by norm_num) (by positivity)
    have h2 : Real.log (1 / (1 / 2)) = Real.log 2 := congrArg Real.log (by norm_num)
    have h3 : (D : ℝ) * Real.log 2 ≤ D * (7 / 10) :=
      mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (by linarith only [hD1])
    have hdes : IsStrongDesign (circuitLaw q (brickwork L D T σ).get) 2 (1 / 2) := by
      refine brickwork_design hD hL hq hσ (by norm_num) (by norm_num) ?_
      rw [h2]
      linarith only [h1, h3, hT, hD1]
    rw [← hlaw] at hdes
    exact influences_of_isStrongDesign hn hq le_rfl le_rfl ha hdes
  · rw [← hlaw] at hdes
    exact grid_depth_of_influences (X := RandomSchedule.fixed (brickwork L D T σ)) (c := 1 / 4) hq ha (by norm_num)
      (fun _ => brickwork_layers T σ)
      (influences_of_isStrongDesign hn hq hk hε ha hdes)

/-! ## The star -/

/-- The gates of the list join the centre `c` to every other site. -/
def CoversStar (c : Fin n) (l : List (Edge n)) : Prop :=
  ∀ v, v ≠ c → ∃ e ∈ l, (e.1.1 = c ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = c)

/-- A gate that meets the set puts both of its sites into the light cone. -/
theorem ends_mem_foldr : ∀ (l : List (Edge n)) (T : Finset (Fin n)) (e : Edge n), e ∈ l →
    (e.1.1 ∈ T ∨ e.1.2 ∈ T) → e.1.1 ∈ l.foldr lcStep T ∧ e.1.2 ∈ l.foldr lcStep T
  | [], _, _, he, _ => by simp at he
  | f :: l, T, e, he, hm => by
    rw [List.foldr_cons, mem_lcStep, mem_lcStep]
    rcases List.mem_cons.1 he with hef | he'
    · have h : f.1.1 ∈ l.foldr lcStep T ∨ f.1.2 ∈ l.foldr lcStep T := by
        rw [← hef]
        exact hm.imp (fun h => subset_foldr_lcStep l T h) (fun h => subset_foldr_lcStep l T h)
      rw [hef]
      exact ⟨Or.inr ⟨h, Or.inl rfl⟩, Or.inr ⟨h, Or.inr rfl⟩⟩
    · have h := ends_mem_foldr l T e he' hm
      exact ⟨Or.inl h.1, Or.inl h.2⟩

private theorem foldr_eq_univ_of_covers {c : Fin n} {l₁ l₂ : List (Edge n)} (h₁ : CoversStar c l₁)
    (h₂ : CoversStar c l₂) (x : Fin n) : (l₁ ++ l₂).foldr lcStep {x} = Finset.univ := by
  rw [List.foldr_append]
  obtain ⟨T, hT⟩ : ∃ T, T = l₂.foldr lcStep {x} := ⟨_, rfl⟩
  have hc : c ∈ T := by
    rw [hT]
    by_cases hx : x = c
    · exact subset_foldr_lcStep l₂ {x} (Finset.mem_singleton.2 hx.symm)
    · obtain ⟨e, he, h⟩ := h₂ x hx
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := (ends_mem_foldr l₂ {x} e he (Or.inr (Finset.mem_singleton.2 h2))).1
        rw [h1] at h3
        exact h3
      · have h3 := (ends_mem_foldr l₂ {x} e he (Or.inl (Finset.mem_singleton.2 h1))).2
        rw [h2] at h3
        exact h3
  rw [← hT]
  refine Finset.eq_univ_iff_forall.2 fun v => ?_
  by_cases hv : v = c
  · rw [hv]
    exact subset_foldr_lcStep l₁ T hc
  · obtain ⟨e, he, h⟩ := h₁ v hv
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := (ends_mem_foldr l₁ T e he (Or.inl (by rw [h1]; exact hc))).2
      rw [h2] at h3
      exact h3
    · have h3 := (ends_mem_foldr l₁ T e he (Or.inr (by rw [h2]; exact hc))).1
      rw [h1] at h3
      exact h3

private theorem coversStar_of_sweep {c : Fin n} {χ : ℕ} {B₀ : List (Edge n)}
    (hB : LayeredSweep (starGraph c) χ B₀) : CoversStar c B₀ := by
  intro v hv
  have h := hB.2.1 c v ((starGraph_adj c c v).2 ⟨fun h => hv h.symm, Or.inl rfl⟩)
  obtain ⟨e, he, hev⟩ := List.mem_map.1 h
  unfold edgeSym at hev
  exact ⟨e, he, Sym2.eq_iff.1 hev⟩

private theorem coversStar_append {c : Fin n} {l : List (Edge n)} (h : CoversStar c l) (l' : List (Edge n)) :
    CoversStar c (l ++ l') := fun v hv => by
  obtain ⟨e, he, h'⟩ := h v hv
  exact ⟨e, List.mem_append_left _ he, h'⟩

private theorem coversStar_reverse {c : Fin n} {l : List (Edge n)} (h : CoversStar c l) :
    CoversStar c l.reverse := fun v hv => by
  obtain ⟨e, he, h'⟩ := h v hv
  exact ⟨e, List.mem_reverse.2 he, h'⟩

/-- For the last leaf `v` of the sweep: after `R` sweeps the voter model started at the centre contains `v` with
probability at most `q² R/(n − 1)`. -/
private theorem star_hit_le {c : Fin n} {χ : ℕ} {B₀ : List (Edge n)} (hn : 2 ≤ n)
    (hB : LayeredSweep (starGraph c) χ B₀) : ∃ v : Fin n, v ≠ c ∧ ∀ R : ℕ,
      ((n : ℝ) - 1) * Coins.ex q (List.replicate R B₀).flatten {c} (fun D => if v ∈ D then (1 : ℝ) else 0) ≤
        (R : ℝ) * (q : ℝ) ^ 2 := by
  obtain ⟨pos, v, hc0, hv, hpl⟩ := StarSweeps.exists_leaf_numbering hn hB
  refine ⟨v, fun h => ?_, fun R => ?_⟩
  · rw [h, hc0] at hv
    omega
  have hT := StarSweeps.ex_repeat_le q hc0 hpl R {c}
  have hc1 : ((({c} : Finset (Fin n)).sup pos : ℕ) : ℝ) = 0 := by
    rw [Finset.sup_singleton, hc0, Nat.cast_zero]
  rw [hc1, zero_add] at hT
  have hpt : Coins.ex q (List.replicate R B₀).flatten {c}
      (fun D => ((n : ℝ) - 1) * (if v ∈ D then (1 : ℝ) else 0)) ≤
      Coins.ex q (List.replicate R B₀).flatten {c} (fun V => ((V.sup pos : ℕ) : ℝ)) := by
    refine Coins.ex_mono q (List.replicate R B₀).flatten {c} fun D => ?_
    show ((n : ℝ) - 1) * (if v ∈ D then (1 : ℝ) else 0) ≤ ((D.sup pos : ℕ) : ℝ)
    by_cases hvD : v ∈ D
    · rw [ite_eq_left hvD, mul_one]
      have h1 : pos v ≤ D.sup pos := Finset.le_sup (f := pos) hvD
      have h2 : n ≤ D.sup pos + 1 := by omega
      have h3 : (n : ℝ) ≤ ((D.sup pos + 1 : ℕ) : ℝ) := Nat.cast_le.2 h2
      rw [Nat.cast_add, Nat.cast_one] at h3
      linarith only [h3]
    · rw [ite_eq_right hvD, mul_zero]
      exact Nat.cast_nonneg _
  have hsm := Coins.ex_smul q (List.replicate R B₀).flatten {c} ((n : ℝ) - 1)
    (fun D => if v ∈ D then (1 : ℝ) else 0)
  exact ((le_of_eq hsm.symm).trans hpt).trans hT

/-- **Slow spreading on the star** (`StarSpreadingSlow`). -/
theorem starSpreadingSlow : StarSpreadingSlow := by
  intro n q χ _ c B₀ a R hn hq hB ha
  refine ⟨fun hR x => ?_, fun h => ?_, fun k ε hk hdes => ?_⟩
  · have hc := coversStar_of_sweep hB
    obtain ⟨r, hr⟩ : ∃ r, R = r + 1 + 1 := ⟨R - 2, by omega⟩
    have e : (List.replicate R B₀).flatten = B₀ ++ (B₀ ++ (List.replicate r B₀).flatten) := by
      rw [hr, List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    rw [lightcone_get, lightcone_rev_get, e]
    refine ⟨foldr_eq_univ_of_covers hc (coversStar_append hc _) x, ?_⟩
    rw [List.reverse_append]
    exact foldr_eq_univ_of_covers (coversStar_reverse (coversStar_append hc _)) (coversStar_reverse hc) x
  · obtain ⟨v, hvc, hv⟩ := star_hit_le (q := q) hn hB
    have h1 := h v c hvc
    rw [RandomSchedule.influence_eq_voterInfluence hq _ ha v c] at h1
    have h2 : (RandomSchedule.fixed (List.replicate R B₀).flatten).voterInfluence q v c =
        Coins.ex q (List.replicate R B₀).flatten {c} (fun D => if v ∈ D then (1 : ℝ) else 0) :=
      RandomSchedule.mean_fixed (List.replicate R B₀).flatten fun T =>
        Coins.ex q T {c} (fun D => if v ∈ D then (1 : ℝ) else 0)
    rw [h2] at h1
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h3 := (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith only [hn'])).trans (hv R)
    have h4 : (0 : ℝ) < 4 * (q : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hq0 2)
    rw [div_le_iff₀ h4]
    linarith only [h3]
  · exact starSweepsLower n q k χ c B₀ ε R _ (List.replicate R B₀).flatten.get hn hq hk hB (List.ofFn_get _) hdes

/-! ## One-dimensional brickwork -/

/-- In one dimension the layers alternate, so the reversed order is the same order. -/
private theorem backOrder_one (σ : ℕ → Fin 1 × Fin 2) : GridFront.backOrder 1 σ = σ := by
  funext t
  show σ ((2 * 1 - 1) * t) = σ t
  exact congrArg σ (by norm_num)

private theorem onChain_brickwork {L : ℕ} (T : ℕ) (σ : ℕ → Fin 1 × Fin 2) : OnChain (brickwork L 1 T σ) := by
  intro e he
  obtain ⟨i, -, h⟩ := (brickwork_layers T σ).2 e he
  have hi : i.1 = 0 := by
    have := i.2
    omega
  have h1 : e.1.1.1 < L := lt_of_lt_of_eq e.1.1.2 (pow_one L)
  have h2 : e.1.2.1 < L := lt_of_lt_of_eq e.1.2.2 (pow_one L)
  rw [hi, pow_zero, Nat.div_one, Nat.div_one, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  exact h

/-- The lower bound `ChainDepthLower` for error `1/2`, for the brickwork of `GridStrongAddSharp` with `D = 1`: the depth is
at least `L / v` up to lower-order terms, where `v = (q² − 1)/(q² + 1)`. -/
private theorem line_depth_lower (hq : 2 ≤ q) (σ : ℕ → Fin 1 × Fin 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L T : ℕ, 2 ≤ L →
    IsStrongDesign (circuitLaw q (brickwork L 1 T σ).get) 2 (1 / 2) →
      ((L : ℝ) - 1) - Real.sqrt (K * ((L : ℝ) - 1)) ≤ wallSpeed q * T := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hw : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) :=
    div_nonneg (by positivity) (by nlinarith only [hq'])
  have hl : 0 ≤ Real.log (1 / (3 / 4 - 1 / 2)) := Real.log_nonneg (by norm_num)
  refine ⟨2 * Real.log (1 / (3 / 4 - 1 / 2)) * (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)),
    mul_nonneg (mul_nonneg (by norm_num) hl) hw, fun L T hL hdes => ?_⟩
  have hlaw := ApproxDesign.scheduleLaw_fixed_list (q := q) (brickwork L 1 T σ)
  rw [← hlaw] at hdes
  have hn : 2 ≤ L ^ 1 := by
    rw [pow_one]
    exact hL
  have h := chainDepthLower (L ^ 1) q 2 T (RandomSchedule.fixed (brickwork L 1 T σ)) (1 / 2) hn hq le_rfl
    (by norm_num) (by norm_num) (fun _ => ⟨(brickwork_layers T σ).1, onChain_brickwork T σ⟩) hdes
  have hcast : ((L ^ 1 : ℕ) : ℝ) = L := by rw [pow_one]
  rw [hcast] at h
  have e : 2 * Real.log (1 / (3 / 4 - 1 / 2)) * (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) * ((L : ℝ) - 1) =
      2 * ((L : ℝ) - 1) * Real.log (1 / (3 / 4 - 1 / 2)) * (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) := by ring
  rw [e]
  exact h

/-- `exp (-x) ≤ 1/2` for `x ≥ 1`. -/
private theorem exp_neg_le_half {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (neg_le_neg hx)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith only [h]
  have h3 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  rw [h3] at h1
  exact h1.trans (one_div_le_one_div_of_le two_pos h2)

/-- The speed of the support in one dimension. It is at least `(q² − 1)/(q² + 1)` by `wallSpeed_div_le`. If it were larger,
brickwork would be a strong 2-design at a depth that `ChainDepthLower` excludes. -/
theorem speed_one_eq (hq : 2 ≤ q) {σ : ℕ → Fin 1 × Fin 2} (hσ : IsBrickOrder 1 σ) :
    GridFront.speed q 1 σ = wallSpeed q := by
  have hlow := GridFront.wallSpeed_div_le hq le_rfl hσ
  rw [backOrder_one, min_self, Nat.cast_one, div_one] at hlow
  refine le_antisymm ?_ hlow
  by_contra hcon
  have hlt := not_le.1 hcon
  have hv : 0 < wallSpeed q := lt_of_lt_of_le (by norm_num) (GridSpeed.three_fifths_le_wallSpeed hq)
  obtain ⟨K, hK0, hK⟩ := line_depth_lower hq σ
  obtain ⟨s, hs⟩ : ∃ s, s = GridFront.speed q 1 σ := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = wallSpeed q := ⟨_, rfl⟩
  rw [← hs, ← hvd] at hlt
  rw [← hvd] at hv hK
  have hs0 : 0 < s := hv.trans hlt
  -- a depth factor `β` between `1 / s` and `1 / v`
  have h1 : 1 / s < 1 / v := one_div_lt_one_div_of_lt hv hlt
  obtain ⟨η, hη⟩ : ∃ η, η = (1 / v - 1 / s) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    linarith only [h1]
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 / s + η := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact add_pos (one_div_pos.2 hs0) hη0
  have hβv : v * β < 1 := by
    have h2 : β < 1 / v := by
      rw [hβ, hη]
      linarith only [h1]
    have h3 := mul_lt_mul_of_pos_left h2 hv
    rwa [mul_one_div_cancel hv.ne'] at h3
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - v * β) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith only [hβv]
  have hmin : 0 < min (GridFront.speed q 1 σ) (GridFront.speed q 1 (GridFront.backOrder 1 σ)) := by
    rw [backOrder_one, min_self, ← hs]
    exact hs0
  obtain ⟨L₀, hL₀⟩ := GridFront.isStrongDesign_of_depth hq le_rfl hσ hmin hη0
  rw [backOrder_one, min_self, ← hs, ← hβ] at hL₀
  -- a large side
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (max (K / δ ^ 2) ((1 + v) / δ))
  obtain ⟨L, hL⟩ : ∃ L, L = max (max L₀ L₁) 2 := ⟨_, rfl⟩
  have hLL₀ : L₀ ≤ L := hL ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hLL₁ : L₁ ≤ L := hL ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hL2 : 2 ≤ L := hL ▸ le_max_right _ _
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL2']
  have hLr : max (K / δ ^ 2) ((1 + v) / δ) < (L : ℝ) := hL₁.trans_le (by exact_mod_cast hLL₁)
  have hKL : K < L * δ ^ 2 := (div_lt_iff₀ (pow_pos hδ0 2)).1 ((le_max_left _ _).trans_lt hLr)
  have hvL : 1 + v < L * δ := (div_lt_iff₀ hδ0).1 ((le_max_right _ _).trans_lt hLr)
  -- the depth
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈β * (L : ℝ)⌉₊ := ⟨_, rfl⟩
  have hT1 : β * (L : ℝ) ≤ T := by
    rw [hT]
    exact Nat.le_ceil _
  have hT2 : (T : ℝ) < β * (L : ℝ) + 1 := by
    rw [hT]
    exact Nat.ceil_lt_add_one (mul_nonneg hβ0.le hL0)
  have hexp : Real.exp (-(L : ℝ) ^ (1 / (((1 : ℕ) : ℝ) + 2))) ≤ 1 / 2 :=
    exp_neg_le_half (Real.one_le_rpow (by linarith only [hL2']) (by positivity))
  have hdes : IsStrongDesign (circuitLaw q (brickwork L 1 T σ).get) 2 (1 / 2) :=
    ApproxDesign.IsStrongDesign.mono (hL₀ L T hLL₀ hT1) hexp
  have h2 := hK L T hL2 hdes
  have h3 : Real.sqrt (K * ((L : ℝ) - 1)) ≤ L * δ := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hL0 hδ0.le, ?_⟩
    have h4 := mul_le_mul_of_nonneg_right hKL.le hL0
    have h5 : ((L : ℝ) * δ) ^ 2 = L * δ ^ 2 * L := by ring
    have h6 : K * ((L : ℝ) - 1) = K * L - K := by ring
    rw [h5, h6]
    linarith only [h4, hK0]
  have h4 : v * (T : ℝ) ≤ v * β * L + v := by
    have h5 := mul_le_mul_of_nonneg_left hT2.le hv.le
    have h6 : v * (β * (L : ℝ) + 1) = v * β * L + v := by ring
    rwa [h6] at h5
  have h5 : (L : ℝ) - v * β * L = 2 * (L * δ) := by
    rw [hδ]
    ring
  linarith only [h2, h3, h4, h5, hvL]

/-- **The speed of an operator in one-dimensional brickwork** (`LineFrontSpeed`). -/
theorem lineFrontSpeed : LineFrontSpeed := by
  refine ⟨fun q σ hq hσ => ?_, by norm_num⟩
  have h1 := GridFront.isFrontSpeed_fwd hq le_rfl hσ
  have h2 := GridFront.isFrontSpeed_back hq le_rfl hσ
  rw [speed_one_eq hq hσ] at h1
  rw [backOrder_one, speed_one_eq hq hσ] at h2
  exact ⟨h1, h2⟩

end StrongKDesign

end
