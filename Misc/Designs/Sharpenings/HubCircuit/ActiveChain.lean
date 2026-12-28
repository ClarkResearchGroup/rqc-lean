import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Misc.Designs.Sharpenings.HubCircuit.Defs
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion

/-!
# The chain of active sets and the support chain

Proofs of the statements `ActiveReduction` and `ActiveScrambler` (`Misc/Designs/Sharpenings/HubCircuit/Defs.lean`).

The chain of active sets of `Defs.lean`, on functions `Fin n → Bool`, is the support chain of the library, on sets of sites. The
only difference is the order: `run` applies the first gate of the list first, `suppEx` the last one.

## Main results

* `act_ch`, `run_ch`: the chain of active sets is the support chain.
* `activeReduction`: two queries in opposite directions, from `RandomSchedule.advantage_opposite_le_osc`.
* `mixes_of_voterPart`: the chain mixes if the voter model from every site is absorbed.
* `activeScrambler`: a number of hypercube layers of order `d²`, in blocks of `d`, suffices for a constant error on `2^d`
  sites.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Active

variable {n q : ℕ}

/-! ## Sets and functions -/

/-- The indicator of a set of sites. -/
def ch (T : Finset (Fin n)) (v : Fin n) : Bool := decide (v ∈ T)

/-- The set of the sites with the value `true`. -/
def onSet (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun v => x v = true

theorem decide_eq_of_iff {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) : decide p = b := by
  cases b
  · exact decide_eq_false fun hp => absurd (h.1 hp) (by decide)
  · exact decide_eq_true (h.2 rfl)

theorem mem_onSet (x : Fin n → Bool) (v : Fin n) : v ∈ onSet x ↔ x v = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))

theorem ch_onSet (x : Fin n → Bool) : ch (onSet x) = x := funext fun v => decide_eq_of_iff (mem_onSet x v)

theorem onSet_ch (T : Finset (Fin n)) : onSet (ch T) = T := by
  ext v
  rw [mem_onSet]
  exact decide_eq_true_iff

theorem onSet_nonempty {x : Fin n → Bool} (h : ∃ v, x v = true) : (onSet x).Nonempty := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, (mem_onSet x v).2 hv⟩

theorem ch_nonempty {T : Finset (Fin n)} (h : T.Nonempty) : ∃ v, ch T v = true := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, decide_eq_true hv⟩

theorem ch_setPair (e : Edge n) (a b : Bool) (T : Finset (Fin n)) :
    ch (Graphical.setPair e a b T) = Function.update (Function.update (ch T) e.1.1 a) e.1.2 b := by
  funext v
  by_cases h2 : v = e.1.2
  · rw [h2, Function.update_self]
    exact decide_eq_of_iff (Graphical.mem_setPair_snd e a b T)
  · rw [Function.update_of_ne h2]
    by_cases h1 : v = e.1.1
    · rw [h1, Function.update_self]
      exact decide_eq_of_iff (Graphical.mem_setPair_fst e a b T)
    · rw [Function.update_of_ne h1]
      exact decide_eq_decide.2 (Graphical.mem_setPair_of_ne e a b T h1 h2)

/-! ## One gate -/

theorem activeK_sum {A B : ℝ} (h : A + B + B = 1) (x y : Bool) (F : Bool → Bool → ℝ) :
    ∑ a, ∑ b, activeK A B x y a b * F a b =
      A * F (x || y) (x || y) + B * F (x || y) false + B * F false (x || y) := by
  cases x <;> cases y <;>
    simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false, Bool.or_true,
      Bool.or_false]
  · linear_combination (-(F false false)) * h
  · ring
  · ring
  · ring

theorem activeChain_K (hq : 2 ≤ q) : (activeChain q hq).K = activeK (coefA q) (coefB q) := by
  have h1 : rh q ^ 2 = coefB q := rh_sq q
  have h2 : rh q ^ 2 * rt q ^ 2 = coefA q := by
    rw [rh_sq, rt_sq hq]
    unfold coefA
    ring
  change activeK (rh q ^ 2 * rt q ^ 2) (rh q ^ 2) = _
  rw [h2, h1]

/-- One gate of the chain of active sets is one gate of the support chain. -/
theorem act_ch (hq : 2 ≤ q) (e : Edge n) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    act (activeChain q hq) e.1 f (ch T) = ∑ mk, Graphical.wt q mk * f (ch (Graphical.gateS e mk T)) := by
  obtain ⟨F, hF⟩ : ∃ F : Bool → Bool → ℝ, ∀ a b, F a b = f (ch (Graphical.setPair e a b T)) :=
    ⟨fun a b => f (ch (Graphical.setPair e a b T)), fun _ _ => rfl⟩
  have g0 : f (ch (Graphical.gateS e 0 T)) = F (ch T e.1.1 || ch T e.1.2) (ch T e.1.1 || ch T e.1.2) := (hF _ _).symm
  have g1 : f (ch (Graphical.gateS e 1 T)) = F (ch T e.1.1 || ch T e.1.2) false := (hF _ _).symm
  have g2 : f (ch (Graphical.gateS e 2 T)) = F false (ch T e.1.1 || ch T e.1.2) := (hF _ _).symm
  have w0 : Graphical.wt q 0 = coefA q := rfl
  have w1 : Graphical.wt q 1 = coefB q := rfl
  have w2 : Graphical.wt q 2 = coefB q := rfl
  have h1 : coefA q * F (ch T e.1.1 || ch T e.1.2) (ch T e.1.1 || ch T e.1.2) +
      coefB q * F (ch T e.1.1 || ch T e.1.2) false + coefB q * F false (ch T e.1.1 || ch T e.1.2) =
      Graphical.wt q 0 * f (ch (Graphical.gateS e 0 T)) + Graphical.wt q 1 * f (ch (Graphical.gateS e 1 T)) +
        Graphical.wt q 2 * f (ch (Graphical.gateS e 2 T)) := by
    rw [g0, g1, g2, w0, w1, w2]
  have h2 : act (activeChain q hq) e.1 f (ch T) =
      ∑ a, ∑ b, activeK (coefA q) (coefB q) (ch T e.1.1) (ch T e.1.2) a b * F a b := by
    unfold act
    rw [activeChain_K hq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hF, ch_setPair]
  exact (h2.trans (activeK_sum (Graphical.coefA_add_two_coefB q) _ _ F)).trans
    (h1.trans (Fin.sum_univ_three fun mk => Graphical.wt q mk * f (ch (Graphical.gateS e mk T))).symm)

/-- **The chain of active sets is the support chain** of the reversed list. -/
theorem run_ch (hq : 2 ≤ q) (S : List (Edge n)) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    run (activeChain q hq) (pairs S) f (ch T) = suppEx q S.reverse fun φ => f (ch (φ T)) := by
  induction S generalizing T with
  | nil => exact (suppEx_nil q fun φ : Finset (Fin n) → Finset (Fin n) => f (ch (φ T))).symm
  | cons e S ih =>
    have h1 : suppEx q [e] (fun φ' : Finset (Fin n) → Finset (Fin n) =>
        suppEx q S.reverse fun φ => f (ch ((φ ∘ φ') T))) =
        ∑ mk, Graphical.wt q mk * suppEx q S.reverse fun φ => f (ch (φ (Graphical.gateS e mk T))) := by
      rw [suppEx_cons]
      refine Finset.sum_congr rfl fun mk _ => congrArg (fun r => Graphical.wt q mk * r) ?_
      exact suppEx_nil q fun φ' : Finset (Fin n) → Finset (Fin n) =>
        suppEx q S.reverse fun φ => f (ch ((φ ∘ (Graphical.gateS e mk ∘ φ')) T))
    have h2 : suppEx q (S.reverse ++ [e]) (fun φ => f (ch (φ T))) =
        suppEx q [e] fun φ' : Finset (Fin n) → Finset (Fin n) =>
          suppEx q S.reverse fun φ => f (ch ((φ ∘ φ') T)) :=
      suppEx_append q S.reverse [e] fun φ => f (ch (φ T))
    calc run (activeChain q hq) (pairs (e :: S)) f (ch T)
        = act (activeChain q hq) e.1 (run (activeChain q hq) (pairs S) f) (ch T) := rfl
      _ = ∑ mk, Graphical.wt q mk * run (activeChain q hq) (pairs S) f (ch (Graphical.gateS e mk T)) :=
          act_ch hq e _ T
      _ = ∑ mk, Graphical.wt q mk * suppEx q S.reverse fun φ => f (ch (φ (Graphical.gateS e mk T))) :=
          Finset.sum_congr rfl fun mk _ => by rw [ih]
      _ = suppEx q (S.reverse ++ [e]) fun φ => f (ch (φ T)) := (h2.trans h1).symm
      _ = suppEx q (e :: S).reverse fun φ => f (ch (φ T)) := by rw [List.reverse_cons]

/-! ## The reduction -/

/-- Mixing of the chain of active sets in the form that the criterion for two queries in opposite directions uses. -/
theorem suppEx_osc (hq : 2 ≤ q) (S : List (Edge n)) {δ : ℝ}
    (h : MixesActive (activeChain q hq) (pairs S.reverse) δ) (g : Finset (Fin n) → ℝ) (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1)
    (V W : Finset (Fin n)) (hV : V.Nonempty) (hW : W.Nonempty) :
    |(suppEx q S fun φ => g (φ V)) - (suppEx q S fun φ => g (φ W))| ≤ δ := by
  have h1 : ∀ U : Finset (Fin n), run (activeChain q hq) (pairs S.reverse) (fun y => g (onSet y)) (ch U) =
      suppEx q S fun φ => g (φ U) := by
    intro U
    have h2 := run_ch hq S.reverse (fun y => g (onSet y)) U
    rw [List.reverse_reverse] at h2
    simp only [onSet_ch] at h2
    exact h2
  have h3 := h (fun y => g (onSet y)) (fun y => hg _) (ch V) (ch W) (ch_nonempty hV) (ch_nonempty hW)
  rw [h1, h1] at h3
  exact h3

end Active

open Active in
/-- **Two queries in opposite directions**: the advantage is at most the distance between two starts of the chain of active
sets, in both orders of the gates. -/
theorem activeReduction (q : ℕ) (hq : 2 ≤ q) : ActiveReduction q hq := by
  intro _ n S δ hn hS h1 h2 Q₁ Q₂ hQ α _ _ x
  have h1' : MixesActive (activeChain q hq) (pairs S.reverse.reverse) δ := by
    rw [List.reverse_reverse]
    exact h1
  have hd : ∀ g : Finset (Fin n) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin n), V.Nonempty → W.Nonempty →
      |((RandomSchedule.fixed S).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) -
        ((RandomSchedule.fixed S).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ δ := by
    intro g hg V W hV hW
    have e1 : ∀ f : List (Edge n) → ℝ, (RandomSchedule.fixed S).rev.mean f = f S.reverse := fun f =>
      (RandomSchedule.mean_rev (RandomSchedule.fixed S) f).trans (RandomSchedule.mean_fixed S fun S => f S.reverse)
    have hf : |(RandomSchedule.fixed S).rev.mean (fun S => suppEx q S fun φ => g (φ V)) -
        (RandomSchedule.fixed S).rev.mean (fun S => suppEx q S fun φ => g (φ W))| ≤ δ := by
      rw [e1, e1]
      exact suppEx_osc hq S.reverse h1' g hg V W hV hW
    have ha : |(RandomSchedule.fixed S).mean (fun S => suppEx q S fun φ => g (φ V)) -
        (RandomSchedule.fixed S).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ δ := by
      rw [RandomSchedule.mean_fixed, RandomSchedule.mean_fixed]
      exact suppEx_osc hq S h2 g hg V W hV hW
    cases Q₂
    · exact hf
    · exact ha
    · exact ha
    · exact hf
  have h := RandomSchedule.advantage_opposite_le_osc hq (by omega : 1 ≤ n) (RandomSchedule.fixed S) (fun _ => hS) hQ hd x
  unfold RandomSchedule.advantage at h
  simp only [RandomSchedule.mean_fixed] at h
  exact h

namespace Active

/-! ## Mixing from the voter model -/

theorem abs_sum_sub_le {β : Type*} [Fintype β] (μ ν h : β → ℝ) (hh : ∀ b, 0 ≤ h b ∧ h b ≤ 1) :
    |∑ b, μ b * h b - ∑ b, ν b * h b| ≤ 2 * tv μ ν := by
  have h1 : 2 * tv μ ν = ∑ b, |μ b - ν b| := by
    unfold tv
    ring
  rw [← Finset.sum_sub_distrib, h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hh b).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh b).2

theorem sum_alphaAt (S : List (Edge n)) : ∑ y, alphaAt q S.get y = voterPart q S := by
  unfold voterPart
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Coins.alphaAt_eq_alphaFrom, Coins.alphaFrom_eq_ex, List.ofFn_get]

/-- The chain of active sets mixes if the voter model from every site is absorbed. -/
theorem mixes_of_voterPart (hq : 2 ≤ q) (hn : 1 ≤ n) (S : List (Edge n)) :
    MixesActive (activeChain q hq) (pairs S.reverse) (4 * voterPart q S) := by
  intro f hf x y hx hy
  have h1 : ∀ x : Fin n → Bool, run (activeChain q hq) (pairs S.reverse) f x =
      ∑ T', suppKernel q S.get (onSet x) T' * f (ch T') := by
    intro x
    have h2 := run_ch hq S.reverse f (onSet x)
    rw [ch_onSet, List.reverse_reverse] at h2
    exact h2.trans (Graphical.suppKernel_sum q S.get (onSet x) fun T' => f (ch T')).symm
  have h3 : ∀ x : Fin n → Bool, (∃ v, x v = true) →
      |run (activeChain q hq) (pairs S.reverse) f x - ∑ T', pihat q n T' * f (ch T')| ≤ 2 * voterPart q S := by
    intro x hx
    rw [h1 x, ← sum_alphaAt]
    refine (abs_sum_sub_le (suppKernel q S.get (onSet x)) (pihat q n) (fun T' => f (ch T')) fun T' => hf _).trans ?_
    exact mul_le_mul_of_nonneg_left (Graphical.tv_suppKernel_pihat_le hq hn S.get (onSet_nonempty hx)) zero_le_two
  have h4 := h3 x hx
  have h5 := h3 y hy
  rw [abs_sub_comm] at h5
  refine (abs_sub_le _ (∑ T', pihat q n T' * f (ch T')) _).trans ?_
  linarith only [h4, h5]

theorem mixes_mono {V : Type} [DecidableEq V] {C : PairChain} {S : List (V × V)} {z z' : ℝ} (h : MixesActive C S z)
    (hz : z ≤ z') : MixesActive C S z' :=
  fun f hf x y hx hy => (h f hf x y hx hy).trans hz

/-! ## Repetitions of one block -/

/-- The truncated charge of the block is at least `β`. -/
def CostGe (g : ℕ → ℝ) (β : ℝ) (X : RandomSchedule n) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ X.mean (fun S => min 1 (minCharge g S A))

theorem mean_replicate_fixed (B : List (Edge n)) (t : ℕ) (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate t (RandomSchedule.fixed B))).mean f = f (List.replicate t B).flatten := by
  induction t generalizing f with
  | zero => exact RandomSchedule.mean_concat_nil f
  | succ t ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, ih, List.replicate_succ,
      List.flatten_cons]

theorem voterPart_replicate_le (hq : 2 ≤ q) (hn : 2 ≤ n) (B : List (Edge n)) {g : ℕ → ℝ} {β L : ℝ} {R : ℕ}
    (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k) (hβ : 0 ≤ β)
    (hch : ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ min 1 (minCharge g B A))
    (h : 8 * ∑ k ∈ Finset.Ico 1 n, 1 / g k + 18 * L ≤ β * R) :
    voterPart q (List.replicate R B).flatten ≤ n * Real.exp (-L) ^ 2 := by
  have h1 : CostGe g β (RandomSchedule.fixed B) := by
    intro A hA
    rw [RandomSchedule.mean_fixed]
    exact hch A hA
  have hR : R ≤ countBlocks (CostGe g β) (List.replicate R (RandomSchedule.fixed B)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using h1)]
  rw [← mean_replicate_fixed B R (voterPart q)]
  exact mean_voterPart_le hq hn hg hβ hR h

/-! ## Hypercube blocks -/

theorem log_half_le {d : ℕ} : Real.log ((2 : ℝ) ^ d / 2) ≤ d * Real.log 2 := by
  have h1 : (0 : ℝ) < 2 ^ d := pow_pos two_pos d
  rw [← Real.log_pow]
  exact Real.log_le_log (div_pos h1 two_pos) (by linarith only [h1])

/-- The number of blocks per dimension, for the error `z`. -/
def blocksPerDim (z : ℝ) : ℝ := (16 + 18 * -Real.log (z / 4)) / Real.log 2 + 34

theorem neg_log_nonneg {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ -Real.log (z / 4) :=
  neg_nonneg.2 (Real.log_nonpos (div_pos hz (by norm_num)).le (by linarith only [hz1]))

theorem blocksPerDim_pos {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : 0 < blocksPerDim z := by
  have h1 := neg_log_nonneg hz hz1
  have h2 : 0 ≤ (16 + 18 * -Real.log (z / 4)) / Real.log 2 :=
    div_nonneg (by linarith only [h1]) (Real.log_pos one_lt_two).le
  unfold blocksPerDim
  linarith only [h2]

/-- The voter part after `R` hypercube blocks, in both orders. -/
theorem cube_voterPart_le (hq : 2 ≤ q) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) {d R : ℕ} (hd : 1 ≤ d)
    (hR : blocksPerDim z * d ≤ R) :
    4 * voterPart q (List.replicate R (hcBlock d 1)).flatten ≤ z ∧
      4 * voterPart q (List.replicate R (hcBlock d 1).reverse).flatten ≤ z := by
  have hn : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have hf : AdmissibleF (2 ^ d) fun s => (s : ℝ) :=
    ⟨fun _ hs _ => Nat.one_le_cast.2 hs, fun _ _ _ hst _ => Nat.cast_le.2 hst⟩
  obtain ⟨g, hg, hsum, hch⟩ := exists_profile (2 ^ d) hn (fun s => (s : ℝ)) hf
  have hB := hch (hcBlock d 1) fun A _ => by
    change ((min A.card (2 ^ d - A.card) : ℕ) : ℝ) ≤ ((wallCost (hcBlock d 1) A : ℕ) : ℝ)
    exact Nat.cast_le.2 (hypercubeWall d 1 A)
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  have hsig := Boundary.sigma_id_le hn
  rw [hcast] at hsig
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf := log_half_le (d := d)
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = -Real.log (z / 4) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact neg_log_nonneg hz hz1
  -- the number of blocks
  have hcond : 8 * ∑ k ∈ Finset.Ico 1 (2 ^ d), 1 / g k + 18 * (d * Real.log 2 + A) ≤ Real.log 2 * R := by
    have h1 : Real.log 2 * (blocksPerDim z * d) ≤ Real.log 2 * R := mul_le_mul_of_nonneg_left hR hl0.le
    have h2 : Real.log 2 * blocksPerDim z = 16 + 18 * A + 34 * Real.log 2 := by
      unfold blocksPerDim
      rw [← hA, mul_add, mul_div_cancel₀ _ hl0.ne']
      ring
    have h3 : Real.log 2 * (blocksPerDim z * d) = (16 + 18 * A + 34 * Real.log 2) * d := by
      rw [← h2]
      ring
    have h4 : A * 1 ≤ A * d := mul_le_mul_of_nonneg_left hd' hA0
    rw [h3] at h1
    linarith only [h1, h4, hsum, hsig, hhalf, hd']
  -- the size of the exponential
  have hexp : 4 * (((2 ^ d : ℕ) : ℝ) * Real.exp (-(d * Real.log 2 + A)) ^ 2) ≤ z := by
    have h1 : Real.exp (d * Real.log 2) = (2 : ℝ) ^ d := by
      rw [← Real.log_pow]
      exact Real.exp_log (pow_pos two_pos d)
    have h2 : Real.exp (-A) = z / 4 := by
      rw [hA, neg_neg]
      exact Real.exp_log (div_pos hz (by norm_num))
    have h3 : (2 : ℝ) ^ d * Real.exp (-(d * Real.log 2 + A)) = z / 4 := by
      rw [← h1, ← Real.exp_add, ← h2]
      congr 1
      ring
    have h4 : Real.exp (-(d * Real.log 2 + A)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (add_nonneg (mul_nonneg ?_ hl0.le) hA0))
      exact Nat.cast_nonneg d
    have h5 : z * Real.exp (-(d * Real.log 2 + A)) ≤ z * 1 := mul_le_mul_of_nonneg_left h4 hz.le
    have h6 : 4 * ((2 : ℝ) ^ d * Real.exp (-(d * Real.log 2 + A)) ^ 2) =
        4 * ((2 : ℝ) ^ d * Real.exp (-(d * Real.log 2 + A))) * Real.exp (-(d * Real.log 2 + A)) := by ring
    have h7 : 4 * (z / 4) = z := by ring
    rw [hcast, h6, h3, h7]
    linarith only [h5]
  constructor
  · have h := voterPart_replicate_le hq hn (hcBlock d 1) hg hl0.le (fun A hA => (hB A hA).1) hcond
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans hexp
  · have h := voterPart_replicate_le hq hn (hcBlock d 1).reverse hg hl0.le (fun A hA => (hB A hA).2) hcond
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans hexp

theorem reverse_cubeSched (d R : ℕ) : (cubeSched d R).reverse = (List.replicate R (hcBlock d 1).reverse).flatten := by
  unfold cubeSched
  rw [List.reverse_flatten, List.map_replicate, List.reverse_replicate]

end Active

open Active in
/-- **The scrambler**: of order `d` repetitions of one layer per direction of the hypercube bring the chain of active sets
close to its stationary law. -/
theorem activeScrambler (q : ℕ) (hq : 2 ≤ q) : ActiveScrambler q hq := by
  intro z hz
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ, z' = min z 1 := ⟨_, rfl⟩
  have h0 : 0 < z' := by
    rw [hz']
    exact lt_min hz one_pos
  have h1 : z' ≤ 1 := by
    rw [hz']
    exact min_le_right _ _
  have h2 : z' ≤ z := by
    rw [hz']
    exact min_le_left _ _
  refine ⟨blocksPerDim z', blocksPerDim_pos h0 h1, fun d R hd hR => ?_⟩
  obtain ⟨a1, a2⟩ := cube_voterPart_le hq h0 h1 hd hR
  have hn : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  constructor
  · have h3 := mixes_of_voterPart hq hn (cubeSched d R).reverse
    rw [List.reverse_reverse] at h3
    refine mixes_mono h3 (le_trans ?_ h2)
    rw [reverse_cubeSched]
    exact a2
  · exact mixes_mono (mixes_of_voterPart hq hn (cubeSched d R)) (a1.trans h2)

end HubCircuit

end StrongDesign

end
