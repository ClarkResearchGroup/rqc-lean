import Misc.Designs.Sharpenings.PairsStrong.OneGate
import Misc.Designs.Sharpenings.PairsStrong.SizeChain

/-!
# Gates on random pairs: the support chain forgets the positions of the starting set

`pairOp (unifW n) q` is the mean after one gate on a uniformly random pair of sites. On functions of the size of the
support it acts as `PairSize.sizeOp`. Exchange a site `x` of the starting set `V` with a site `y` outside: the two
chains differ, up to the same relabelling, only while exactly one of `x`, `y` is occupied, and the potential
`swapPot q w = 1/(w - 1 + 1/q²)` of this event decays by the factor `swapRate n q` per gate.

## Main results

* `pairOp_card_fun`, `pairOp_iterate_card_fun`: functions of the size.
* `iterate_pairOp_relabelMean`: the mean over all relabellings of the sites commutes with the gates.
* `SwapLe.pairOp`: one gate lowers the change under an exchange of two sites by the factor `swapRate n q`.
* `abs_pairOp_iterate_sub_le`: after `t + s` gates, `s ≈ n/8`, the mean of a function with values in `[0, 1]` depends on
  the nonempty starting set by at most `6 q² n r^(t+s) + 16 q n^(3/2) (κ + 1) r'^t`, with `r = swapRate n q` and
  `r' = sizeRate (oneSiteProb q) n κ`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign SharpLower
open BlockEquilibration (Config Gate)

variable {n q : ℕ}

/-! ## Functions of the size -/

theorem sum_unifW_mul (F : Edge n → ℝ) : ∑ e, unifW n e * F e = 1 / ((n : ℝ) * (n - 1)) * ∑ e, F e :=
  (mul_sum univ F (1 / ((n : ℝ) * (n - 1)))).symm

/-- The number of sites inside and outside `V`. -/
theorem card_filter_decide_mem (V : Finset (Fin n)) (b : Bool) :
    ((univ.filter fun i => decide (i ∈ V) = b).card : ℝ) = if b = true then (V.card : ℝ) else (n : ℝ) - V.card := by
  cases b
  · have h : (univ.filter fun i => decide (i ∈ V) = false) = Vᶜ := by
      ext i
      simp
    have h2 : V.card ≤ n := (card_le_univ V).trans_eq (Fintype.card_fin n)
    refine (congrArg (fun A : Finset (Fin n) => (A.card : ℝ)) h).trans ?_
    change ((Vᶜ).card : ℝ) = _
    rw [card_compl, Fintype.card_fin, Nat.cast_sub h2, ite_eq_right (by decide : ¬ false = true)]
  · have h : (univ.filter fun i => decide (i ∈ V) = true) = V := by
      ext i
      simp
    refine (congrArg (fun A : Finset (Fin n) => (A.card : ℝ)) h).trans ?_
    change (V.card : ℝ) = _
    rw [ite_eq_left (rfl : true = true)]

/-- The mean of `h` at the size after a gate on two sites, given which of them are in the set of size `w`. -/
def sizeRow (u : ℝ) (h : ℕ → ℝ) (w : ℕ) (a b : Bool) : ℝ :=
  if a = true then (if b = true then (1 - u) * h w + u * h (w - 1) else (1 - u) * h (w + 1) + u * h w)
  else if b = true then (1 - u) * h (w + 1) + u * h w else h w

theorem gate_sizeRow (h : ℕ → ℝ) (e : Edge n) (V : Finset (Fin n)) :
    ∑ mk, wt q mk * h (gateS e mk V).card =
      sizeRow (oneSiteProb q) h V.card (decide (e.1.1 ∈ V)) (decide (e.1.2 ∈ V)) := by
  refine (gate_sum e V h).trans ?_
  have hV := card_rest e V
  unfold sizeRow
  by_cases ha : e.1.1 ∈ V <;> by_cases hb : e.1.2 ∈ V <;>
    simp only [ha, hb, true_or, or_true, or_self, ↓reduceIte, add_zero, decide_true, decide_false,
      Bool.false_eq_true] at hV ⊢
  · have h1 : V.card - 1 = (rest e V).card + 1 := by omega
    rw [h1, hV]
  · rw [hV]
  · rw [hV]
  · rw [hV]

/-- On functions of the size of the support one gate is one step of the size chain. -/
theorem pairOp_card_fun (hn : 2 ≤ n) (h : ℕ → ℝ) :
    pairOp (unifW n) q (fun A => h A.card) = fun A => PairSize.sizeOp (oneSiteProb q) n h A.card := by
  funext V
  change _ = PairSize.sizeOp (oneSiteProb q) n h V.card
  have h1 : pairOp (unifW n) q (fun A => h A.card) V = ∑ e : Edge n, unifW n e *
      sizeRow (oneSiteProb q) h V.card (decide (e.1.1 ∈ V)) (decide (e.1.2 ∈ V)) := by
    refine sum_congr rfl fun e _ => ?_
    exact congrArg (unifW n e * ·) (gate_sizeRow h e V)
  have h2 : ∑ e : Edge n, sizeRow (oneSiteProb q) h V.card (decide (e.1.1 ∈ V)) (decide (e.1.2 ∈ V)) =
      (V.card : ℝ) * (V.card - 1) * ((1 - oneSiteProb q) * h V.card + oneSiteProb q * h (V.card - 1)) +
        2 * V.card * (n - V.card) * ((1 - oneSiteProb q) * h (V.card + 1) + oneSiteProb q * h V.card) +
          ((n : ℝ) - V.card) * (n - V.card - 1) * h V.card := by
    refine (sum_edge_class (fun i => decide (i ∈ V)) (sizeRow (oneSiteProb q) h V.card)).trans ?_
    simp only [Fintype.sum_bool, card_filter_decide_mem, sizeRow, ↓reduceIte, Bool.false_eq_true]
    ring
  have hD : (n : ℝ) * (n - 1) * (1 / (n * (n - 1))) = 1 := mul_one_div_cancel (PairSize.denom_pos hn).ne'
  rw [h1, sum_unifW_mul, h2]
  unfold PairSize.sizeOp PairSize.upProb PairSize.downProb
  linear_combination h V.card * hD

theorem pairOp_iterate_card_fun (hn : 2 ≤ n) (h : ℕ → ℝ) (T : ℕ) :
    (pairOp (unifW n) q)^[T] (fun A => h A.card) = fun A => (PairSize.sizeOp (oneSiteProb q) n)^[T] h A.card := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, pairOp_card_fun hn ((PairSize.sizeOp (oneSiteProb q) n)^[T] h)]
    funext A
    exact (congrFun (Function.iterate_succ_apply' _ T h) A.card).symm

/-! ## Relabelling -/

/-- One gate on a random pair commutes with relabellings of the sites. -/
theorem pairOp_map (τ : Equiv.Perm (Fin n)) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    pairOp (unifW n) q F (V.map τ.toEmbedding) = pairOp (unifW n) q (fun A => F (A.map τ.toEmbedding)) V := by
  unfold pairOp
  refine (sum_relabelEdge τ fun e =>
    unifW n e * ∑ mk, wt q mk * F (gateS e mk (V.map τ.toEmbedding))).symm.trans (sum_congr rfl fun e _ => ?_)
  change unifW n e * ∑ mk, wt q mk * F (gateS (relabelEdge τ e) mk (V.map τ.toEmbedding)) = _
  simp only [gateS_map]

theorem pairOp_relabelMean (F : Finset (Fin n) → ℝ) :
    pairOp (unifW n) q (relabelMean F) = relabelMean (pairOp (unifW n) q F) := by
  funext V
  have h1 : relabelMean (pairOp (unifW n) q F) V = permAvg n fun π => ∑ e : Edge n, unifW n e *
      ∑ mk, wt q mk * F ((gateS e mk V).map π.toEmbedding) :=
    congrArg (permAvg n) (funext fun π => pairOp_map (q := q) π F V)
  rw [h1, permAvg_sum]
  change ∑ e : Edge n, unifW n e * ∑ mk, wt q mk * relabelMean F (gateS e mk V) = _
  refine sum_congr rfl fun e _ => ?_
  rw [permAvg_const_mul, permAvg_sum]
  refine congrArg (unifW n e * ·) ?_
  exact sum_congr rfl fun mk _ => (permAvg_const_mul (wt q mk) _).symm

/-- The mean over all relabellings of the sites commutes with the gates. -/
theorem iterate_pairOp_relabelMean (F : Finset (Fin n) → ℝ) (T : ℕ) :
    (pairOp (unifW n) q)^[T] (relabelMean F) = relabelMean ((pairOp (unifW n) q)^[T] F) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pairOp_relabelMean]

/-! ## One exchange: the potential -/

/-- The potential of an exchange of two sites, for a set of size `w`. -/
def swapPot (q w : ℕ) : ℝ := 1 / ((w : ℝ) - 1 + 1 / (q : ℝ) ^ 2)

/-- Exchanging a site of `V` with a site outside changes `F` by at most `B swapPot(|V|)`. -/
def SwapLe (q : ℕ) (B : ℝ) (F : Finset (Fin n) → ℝ) : Prop :=
  ∀ (V : Finset (Fin n)) (x y : Fin n), x ∈ V → y ∉ V →
    |F V - F (V.map (Equiv.swap x y).toEmbedding)| ≤ B * swapPot q V.card

/-- The factor by which one gate lowers the effect of an exchange. -/
def swapRate (n q : ℕ) : ℝ := 1 - 2 * (1 - oneSiteProb q) * (n - 2) / (n * (n - 1))

/-- The sum over the pairs, for the potential `1/(M + s)`; `M = w - 1` and `N = n - 2`. -/
theorem swap_real {u s M N : ℝ} (hs : 0 < s) (hu : u * (1 + s) = 2 * s) (hu1 : u ≤ 2 / 5)
    (hM : M = 0 ∨ M = 1 ∨ 2 ≤ M) (hMN : M ≤ N) :
    2 * u * (1 / (M + s)) + 2 * M * ((1 - u) * (1 / (M + s)) + u / 2 * (1 / (M - 1 + s))) +
      2 * (N - M) * ((1 - u) * (1 / (M + 1 + s)) + u / 2 * (1 / (M + s))) + 2 * M * (u / 2 * (1 / (M + s))) +
      2 * (N - M) * (1 / (M + s)) + M * (M - 1) * ((1 - u) * (1 / (M + s)) + u * (1 / (M - 1 + s))) +
      2 * M * (N - M) * ((1 - u) * (1 / (M + 1 + s)) + u * (1 / (M + s))) + (N - M) * (N - M - 1) * (1 / (M + s)) ≤
        ((N + 2) * (N + 1) - 2 * (1 - u) * N) * (1 / (M + s)) := by
  have hM0 : 0 ≤ M := by rcases hM with h | h | h <;> linarith only [h]
  have hu0 : 0 < u := by
    by_contra h
    have h1 : u ≤ 0 := not_lt.1 h
    nlinarith only [h1, hs, hu]
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (M + s) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (M + 1 + s) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (M - 1 + s) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact one_div_pos.2 (by linarith only [hM0, hs])
  have hb0 : 0 < b := by
    rw [hb]
    exact one_div_pos.2 (by linarith only [hM0, hs])
  have pc : c * (M + s) = 1 := by
    rw [hc]
    exact one_div_mul_cancel (show (0 : ℝ) < M + s by linarith only [hM0, hs]).ne'
  have pb : b * (M + 1 + s) = 1 := by
    rw [hb]
    exact one_div_mul_cancel (show (0 : ℝ) < M + 1 + s by linarith only [hM0, hs]).ne'
  have pa : 1 ≤ M → a * (M - 1 + s) = 1 := fun h => by
    rw [ha]
    exact one_div_mul_cancel (show (0 : ℝ) < M - 1 + s by linarith only [h, hs]).ne'
  rw [← hc, ← hb, ← ha]
  -- the value for `M - 1` enters only with a factor `M`
  have pm : M * (a * (M - 1 + s) - 1) = 0 := by
    rcases hM with h | h | h
    · rw [h, zero_mul]
    · rw [pa (by linarith only [h]), sub_self, mul_zero]
    · rw [pa (by linarith only [h]), sub_self, mul_zero]
  have e1 : b = c * (1 - b) := by linear_combination c * pb - b * pc
  have e2 : M * a = M * (c * (1 + a)) := by linear_combination c * pm - M * a * pc
  have e3 : (M + 1) * b = 1 - s * b := by linear_combination pb
  have huM : 0 ≤ u * M := mul_nonneg hu0.le hM0
  -- the loss from sets that shrink
  have j1 : u * M ^ 2 * a ≤ 2 - 2 * u + 2 * (u * M) := by
    rcases hM with h | h | h
    · have z : u * M ^ 2 * a = 0 := by
        rw [h]
        ring
      linarith only [z, huM, hu1]
    · have z : u * M ^ 2 * a = 2 - u := by
        rw [h] at pm ⊢
        linear_combination a * hu - (u - 2) * pm
      have z2 : u * M = u := by rw [h, mul_one]
      linarith only [z, z2, hu0]
    · have p := pa (by linarith only [h])
      have ha0 : 0 < a := by
        rw [ha]
        exact one_div_pos.2 (by linarith only [h, hs])
      have k1 : 0 ≤ s * (M + 2) := mul_nonneg hs.le (by linarith only [h])
      have t : 0 ≤ u * (a * (M - 2 + s * (M + 2))) :=
        mul_nonneg hu0.le (mul_nonneg ha0.le (by linarith only [h, k1]))
      have t2 : u * M ^ 2 * a = u * (M + 2) - u * (a * (M - 2 + s * (M + 2))) := by
        linear_combination u * (M + 2) * p
      have t3 : u * (M + 2) = u * M + 2 * u := by ring
      linarith only [t, t2, t3, huM, hu1]
  -- the gain from sets that grow
  have j2 : 0 ≤ (N - M) * (u - 2 * (1 - u) * (s * b)) := by
    have k1 : 2 * (s * b) = u - u * (M * b) := by linear_combination (-b) * hu + u * pb
    have k2 : 0 ≤ u * (M * b) := mul_nonneg hu0.le (mul_nonneg hM0 hb0.le)
    have k3 : 2 * (s * b) ≤ u := by linarith only [k1, k2]
    have k4 := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 1 - u by linarith only [hu1])
    refine mul_nonneg (sub_nonneg.2 hMN) ?_
    linarith only [k4, mul_self_nonneg u]
  have j : 0 ≤ c * (2 - 2 * u + 2 * (u * M) - u * M ^ 2 * a + (N - M) * (u - 2 * (1 - u) * (s * b))) :=
    mul_nonneg hc0.le (by linarith only [j1, j2])
  refine sub_nonneg.1 (j.trans_eq ?_)
  linear_combination 2 * (N - M) * (1 - u) * (M + 1) * e1 + u * M * e2 - 2 * (N - M) * (1 - u) * c * e3

/-! ## One gate and one exchange -/

/-- `h` at the size of `U` if exactly one of the sites `x`, `y` is in `U`, and `0` if not. -/
def exch (x y : Fin n) (h : ℕ → ℝ) (U : Finset (Fin n)) : ℝ :=
  if decide (x ∈ U) = decide (y ∈ U) then 0 else h U.card

/-- The mean of `exch` after a gate on one of the two sites; `a` tells whether this is the site inside the set, and `b`
whether the other site of the gate is in the set. -/
def sharedRow (u : ℝ) (h : ℕ → ℝ) (w : ℕ) (a b : Bool) : ℝ :=
  if a = true then (if b = true then (1 - u) * h w + u / 2 * h (w - 1) else (1 - u) * h (w + 1) + u / 2 * h w)
  else if b = true then u / 2 * h w else h w

/-- The mean of `exch` after a gate on two sites of the given classes (`siteClass`). -/
def exchRow (u : ℝ) (h : ℕ → ℝ) (w : ℕ) (s t : Bool × Bool) : ℝ :=
  if s.1 = true then (if t.1 = true then u * h w else sharedRow u h w s.2 t.2)
  else if t.1 = true then sharedRow u h w t.2 s.2 else sizeRow u h w s.2 t.2

/-- One gate on a fixed pair, for any function of the set. -/
theorem gate_sum_setPair (e : Edge n) (V : Finset (Fin n)) (G : Finset (Fin n) → ℝ) :
    ∑ mk, wt q mk * G (gateS e mk V) =
      (1 - oneSiteProb q) * G (setPair e (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V))
        (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) V) +
      oneSiteProb q / 2 * G (setPair e (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) false V) +
      oneSiteProb q / 2 * G (setPair e false (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) V) := by
  have w0 : wt q 0 = 1 - oneSiteProb q := coefA_eq_oneSiteProb q
  have w1 : wt q 1 = oneSiteProb q / 2 := coefB_eq_oneSiteProb q
  have w2 : wt q 2 = oneSiteProb q / 2 := coefB_eq_oneSiteProb q
  rw [Fin.sum_univ_three, w0, w1, w2]
  rfl

/-- One gate on a fixed pair, for `exch`. `X` and `Y` tell whether `x` and `y` are occupied after the gate, as functions
of the two sites of the gate. -/
theorem gate_exch {e : Edge n} {V : Finset (Fin n)} {x y : Fin n} (h : ℕ → ℝ) (X Y : Bool → Bool → Bool)
    (hX : ∀ s t, decide (x ∈ setPair e s t V) = X s t) (hY : ∀ s t, decide (y ∈ setPair e s t V) = Y s t) {A B : Bool}
    (hA : decide (e.1.1 ∈ V) = A) (hB : decide (e.1.2 ∈ V) = B) :
    ∃ k : ℕ, V.card = k + A.toNat + B.toNat ∧ ∑ mk, wt q mk * exch x y h (gateS e mk V) =
      (1 - oneSiteProb q) *
        (if X (A || B) (A || B) = Y (A || B) (A || B) then 0 else h (k + (A || B).toNat + (A || B).toNat)) +
      oneSiteProb q / 2 * (if X (A || B) false = Y (A || B) false then 0 else h (k + (A || B).toNat + false.toNat)) +
      oneSiteProb q / 2 *
        (if X false (A || B) = Y false (A || B) then 0 else h (k + false.toNat + (A || B).toNat)) := by
  refine ⟨(rest e V).card, ?_, ?_⟩
  · rw [← hA, ← hB]
    have h1 := card_rest e V
    by_cases ha : e.1.1 ∈ V <;> by_cases hb : e.1.2 ∈ V <;> simpa [ha, hb] using h1
  · have key : ∀ s t, exch x y h (setPair e s t V) =
        if X s t = Y s t then 0 else h ((rest e V).card + s.toNat + t.toNat) := by
      intro s t
      have h1 : (setPair e s t V).card = (rest e V).card + s.toNat + t.toNat := by
        rw [card_setPair]
        cases s <;> cases t <;> rfl
      unfold exch
      rw [hX, hY, h1]
    refine (gate_sum_setPair e V (exch x y h)).trans ?_
    rw [hA, hB, key, key, key]

theorem decide_mem_setPair_fst {e : Edge n} {x : Fin n} (h : e.1.1 = x) (V : Finset (Fin n)) (s t : Bool) :
    decide (x ∈ setPair e s t V) = s := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← h]
  exact mem_setPair_fst e s t V

theorem decide_mem_setPair_snd {e : Edge n} {x : Fin n} (h : e.1.2 = x) (V : Finset (Fin n)) (s t : Bool) :
    decide (x ∈ setPair e s t V) = t := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← h]
  exact mem_setPair_snd e s t V

theorem decide_mem_setPair_of_ne {e : Edge n} {x : Fin n} (h1 : e.1.1 ≠ x) (h2 : e.1.2 ≠ x) (V : Finset (Fin n))
    (s t : Bool) : decide (x ∈ setPair e s t V) = decide (x ∈ V) :=
  decide_eq_decide.2 (mem_setPair_of_ne e s t V h1.symm h2.symm)

theorem siteClass_of_mem {e : Gate n} {z : Config n} {i : Fin n} {b : Bool} (h : i = e.fst ∨ i = e.snd) (hb : z i = b) :
    siteClass e z i = (true, b) := by
  unfold siteClass
  rw [hb, decide_eq_true h]

theorem siteClass_of_ne {e : Gate n} {z : Config n} {i : Fin n} {b : Bool} (h1 : i ≠ e.fst) (h2 : i ≠ e.snd)
    (hb : z i = b) : siteClass e z i = (false, b) := by
  unfold siteClass
  rw [hb, decide_eq_false (not_or.2 ⟨h1, h2⟩)]

/-- Unfolds the tables for given classes and compares the two sides. -/
local macro "table" : tactic => `(tactic| (
  simp only [exchRow, sharedRow, sizeRow, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.toNat_true,
    Bool.toNat_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, Nat.add_sub_cancel]
  ring))

/-- One gate on a fixed pair, for the event that exactly one of the two exchanged sites is occupied. -/
theorem gate_exchRow {V : Finset (Fin n)} {x y : Fin n} (hxy : x ≠ y) (hx : x ∈ V) (hy : y ∉ V) (h : ℕ → ℝ)
    (e : Edge n) : ∑ mk, wt q mk * exch x y h (gateS e mk V) = exchRow (oneSiteProb q) h V.card
      (siteClass ⟨x, y, hxy⟩ (fun i => decide (i ∈ V)) e.1.1)
      (siteClass ⟨x, y, hxy⟩ (fun i => decide (i ∈ V)) e.1.2) := by
  have hxt : decide (x ∈ V) = true := decide_eq_true hx
  have hyf : decide (y ∈ V) = false := decide_eq_false hy
  have hne : e.1.1 ≠ e.1.2 := e.2
  obtain ⟨z, hz⟩ : ∃ z : Config n, z = fun i => decide (i ∈ V) := ⟨_, rfl⟩
  have hz' : ∀ i, z i = decide (i ∈ V) := fun i => by rw [hz]
  obtain ⟨A, hA⟩ : ∃ A, decide (e.1.1 ∈ V) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, decide (e.1.2 ∈ V) = B := ⟨_, rfl⟩
  have zA : z e.1.1 = A := (hz' _).trans hA
  have zB : z e.1.2 = B := (hz' _).trans hB
  rw [← hz]
  by_cases a1 : e.1.1 = x
  · have a2 : e.1.1 ≠ y := fun h' => hxy (a1.symm.trans h')
    have b1 : e.1.2 ≠ x := fun h' => hne (a1.trans h'.symm)
    have A1 : A = true := by rw [← hA, a1, hxt]
    have c1 : siteClass ⟨x, y, hxy⟩ z e.1.1 = (true, A) := siteClass_of_mem (Or.inl a1) zA
    by_cases b2 : e.1.2 = y
    · have B1 : B = false := by rw [← hB, b2, hyf]
      have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (true, B) := siteClass_of_mem (Or.inr b2) zB
      obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun s _ => s) (fun _ t => t) (decide_mem_setPair_fst a1 V)
        (decide_mem_setPair_snd b2 V) hA hB
      rw [hs, c1, c2, hk, A1, B1]
      table
    · have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (false, B) := siteClass_of_ne b1 b2 zB
      obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun s _ => s) (fun _ _ => false) (decide_mem_setPair_fst a1 V)
        (fun s t => (decide_mem_setPair_of_ne a2 b2 V s t).trans hyf) hA hB
      rw [hs, c1, c2, hk, A1]
      cases B
      · table
      · table
  · by_cases a2 : e.1.1 = y
    · have b2 : e.1.2 ≠ y := fun h' => hne (a2.trans h'.symm)
      have A1 : A = false := by rw [← hA, a2, hyf]
      have c1 : siteClass ⟨x, y, hxy⟩ z e.1.1 = (true, A) := siteClass_of_mem (Or.inr a2) zA
      by_cases b1 : e.1.2 = x
      · have B1 : B = true := by rw [← hB, b1, hxt]
        have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (true, B) := siteClass_of_mem (Or.inl b1) zB
        obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun _ t => t) (fun s _ => s) (decide_mem_setPair_snd b1 V)
          (decide_mem_setPair_fst a2 V) hA hB
        rw [hs, c1, c2, hk, A1, B1]
        table
      · have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (false, B) := siteClass_of_ne b1 b2 zB
        obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun _ _ => true) (fun s _ => s)
          (fun s t => (decide_mem_setPair_of_ne a1 b1 V s t).trans hxt) (decide_mem_setPair_fst a2 V) hA hB
        rw [hs, c1, c2, hk, A1]
        cases B
        · table
        · table
    · have c1 : siteClass ⟨x, y, hxy⟩ z e.1.1 = (false, A) := siteClass_of_ne a1 a2 zA
      by_cases b1 : e.1.2 = x
      · have b2 : e.1.2 ≠ y := fun h' => hxy (b1.symm.trans h')
        have B1 : B = true := by rw [← hB, b1, hxt]
        have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (true, B) := siteClass_of_mem (Or.inl b1) zB
        obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun _ t => t) (fun _ _ => false) (decide_mem_setPair_snd b1 V)
          (fun s t => (decide_mem_setPair_of_ne a2 b2 V s t).trans hyf) hA hB
        rw [hs, c1, c2, hk, B1]
        cases A
        · table
        · table
      · by_cases b2 : e.1.2 = y
        · have B1 : B = false := by rw [← hB, b2, hyf]
          have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (true, B) := siteClass_of_mem (Or.inr b2) zB
          obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun _ _ => true) (fun _ t => t)
            (fun s t => (decide_mem_setPair_of_ne a1 b1 V s t).trans hxt) (decide_mem_setPair_snd b2 V) hA hB
          rw [hs, c1, c2, hk, B1]
          cases A
          · table
          · table
        · have c2 : siteClass ⟨x, y, hxy⟩ z e.1.2 = (false, B) := siteClass_of_ne b1 b2 zB
          obtain ⟨k, hk, hs⟩ := gate_exch (q := q) h (fun _ _ => true) (fun _ _ => false)
            (fun s t => (decide_mem_setPair_of_ne a1 b1 V s t).trans hxt)
            (fun s t => (decide_mem_setPair_of_ne a2 b2 V s t).trans hyf) hA hB
          rw [hs, c1, c2, hk]
          cases A
          · cases B
            · table
            · table
          · cases B
            · table
            · table

/-- The sum of the table over all pairs, in the form used by `swap_real`. -/
theorem sum_exchRow {M N : ℝ} (u : ℝ) (h : ℕ → ℝ) (w : ℕ) (hM : M = (w : ℝ) - 1) (hN : N = (n : ℝ) - 2) (e : Gate n)
    (z : Config n) (ha : z e.fst = true) (hb : z e.snd = false) (hz : (falseCount z : ℝ) = n - w) :
    ∑ d : Edge n, exchRow u h w (siteClass e z d.1.1) (siteClass e z d.1.2) =
      2 * u * h w + 2 * M * ((1 - u) * h w + u / 2 * h (w - 1)) +
        2 * (N - M) * ((1 - u) * h (w + 1) + u / 2 * h w) + 2 * M * (u / 2 * h w) + 2 * (N - M) * h w +
        M * (M - 1) * ((1 - u) * h w + u * h (w - 1)) + 2 * M * (N - M) * ((1 - u) * h (w + 1) + u * h w) +
        (N - M) * (N - M - 1) * h w := by
  have h1 : falseOut z e + 1 = falseCount z := by
    have h2 := falseOut_add z e
    rw [ha, hb] at h2
    simpa using h2
  have h2 : (falseOut z e : ℝ) = N - M := by
    have h3 : ((falseOut z e + 1 : ℕ) : ℝ) = n - w := by rw [h1, hz]
    rw [Nat.cast_add, Nat.cast_one] at h3
    linarith only [h3, hM, hN]
  have c1 : ((univ.filter fun i => siteClass e z i = (true, true)).card : ℝ) = 1 := by
    rw [card_class_in, ha, hb]
    simp
  have c2 : ((univ.filter fun i => siteClass e z i = (true, false)).card : ℝ) = 1 := by
    rw [card_class_in, ha, hb]
    simp
  have c3 : ((univ.filter fun i => siteClass e z i = (false, true)).card : ℝ) = M := by
    rw [card_class_out_true, h2, hN]
    ring
  have c4 : ((univ.filter fun i => siteClass e z i = (false, false)).card : ℝ) = N - M := by
    rw [card_class_out_false, h2]
  rw [sum_edge_class (siteClass e z) (exchRow u h w)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, c1, c2, c3, c4, exchRow, sharedRow, sizeRow, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- **One gate lowers the effect of an exchange of two sites.** -/
theorem SwapLe.pairOp (hq : 2 ≤ q) (hn : 3 ≤ n) {B : ℝ} (hB : 0 ≤ B) {F : Finset (Fin n) → ℝ} (hF : SwapLe q B F) :
    SwapLe q (B * swapRate n q) (pairOp (unifW n) q F) := by
  intro V x y hx hy
  have hq1 : 1 ≤ q := by omega
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hD : (0 : ℝ) < n * (n - 1) := PairSize.denom_pos (by omega)
  have hw0 : ∀ e : Edge n, 0 ≤ unifW n e := fun _ => (one_div_pos.2 hD).le
  -- the difference before the gate
  have h1 : ∀ U : Finset (Fin n), |F U - F (U.map (Equiv.swap x y).toEmbedding)| ≤ B * exch x y (swapPot q) U := by
    intro U
    unfold exch
    by_cases hU : x ∈ U ↔ y ∈ U
    · have h' : decide (x ∈ U) = decide (y ∈ U) := decide_eq_decide.2 hU
      refine le_of_eq ?_
      rw [map_swap_eq_self hU, sub_self, abs_zero, ite_eq_left h', mul_zero]
    · have h' : ¬ decide (x ∈ U) = decide (y ∈ U) := fun h => hU (decide_eq_decide.1 h)
      rw [ite_eq_right h']
      by_cases h : x ∈ U
      · exact hF U x y h fun h' => hU (iff_of_true h h')
      · have h' : y ∈ U := by
          by_contra h'
          exact hU (iff_of_false h h')
        rw [Equiv.swap_comm]
        exact hF U y x h' h
  have h2 : SharpLower.pairOp (unifW n) q F V -
      SharpLower.pairOp (unifW n) q F (V.map (Equiv.swap x y).toEmbedding) = ∑ e : Edge n, unifW n e *
        ∑ mk, wt q mk * (F (gateS e mk V) - F ((gateS e mk V).map (Equiv.swap x y).toEmbedding)) := by
    rw [pairOp_map (Equiv.swap x y) F V]
    simp only [mul_sub, sum_sub_distrib]
    rfl
  have h3 : ∀ e : Edge n, |∑ mk, wt q mk * (F (gateS e mk V) - F ((gateS e mk V).map (Equiv.swap x y).toEmbedding))| ≤
      B * ∑ mk, wt q mk * exch x y (swapPot q) (gateS e mk V) := by
    intro e
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun mk _ => ?_)
    rw [abs_mul, abs_of_nonneg (wt_nonneg hq1 mk)]
    refine (mul_le_mul_of_nonneg_left (h1 _) (wt_nonneg hq1 mk)).trans_eq ?_
    ring
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ e : Edge n, exchRow (oneSiteProb q) (swapPot q) V.card
      (siteClass ⟨x, y, hxy⟩ (fun i => decide (i ∈ V)) e.1.1)
      (siteClass ⟨x, y, hxy⟩ (fun i => decide (i ∈ V)) e.1.2) := ⟨_, rfl⟩
  have h4 : |SharpLower.pairOp (unifW n) q F V -
      SharpLower.pairOp (unifW n) q F (V.map (Equiv.swap x y).toEmbedding)| ≤ 1 / ((n : ℝ) * (n - 1)) * (B * S) := by
    rw [h2, hS, mul_sum, ← sum_unifW_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 e), ← gate_exchRow hxy hx hy (swapPot q) e]
    exact mul_le_mul_of_nonneg_left (h3 e) (hw0 e)
  -- the sum over the pairs
  have hv : 1 ≤ V.card := card_pos.2 ⟨x, hx⟩
  have hvn : V.card + 1 ≤ n := by
    have h5 := card_lt_univ_of_notMem hy
    rw [Fintype.card_fin] at h5
    exact h5
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (V.card : ℝ) - 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) - 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (by exact_mod_cast (show 0 < q by omega)) 2
  have hs0 : 0 < s := by
    rw [hs]
    exact one_div_pos.2 hq0
  have hsq : s * (q : ℝ) ^ 2 = 1 := by
    rw [hs]
    exact one_div_mul_cancel hq0.ne'
  have hus : oneSiteProb q * (1 + s) = 2 * s := by
    unfold oneSiteProb
    rw [div_mul_eq_mul_div, div_eq_iff (show (0 : ℝ) < (q : ℝ) ^ 2 + 1 by linarith only [hq0]).ne']
    linear_combination (-2) * hsq
  have hM3 : M = 0 ∨ M = 1 ∨ 2 ≤ M := by
    obtain h | h | h : V.card = 1 ∨ V.card = 2 ∨ 3 ≤ V.card := by omega
    · left
      rw [hM, h]
      norm_num
    · right
      left
      rw [hM, h]
      norm_num
    · right
      right
      have h' : (3 : ℝ) ≤ V.card := by exact_mod_cast h
      linarith only [hM, h']
  have hMN : M ≤ N := by
    have h' : (V.card : ℝ) + 1 ≤ n := by exact_mod_cast hvn
    linarith only [hM, hN, h']
  have e0 : swapPot q V.card = 1 / (M + s) := by
    unfold swapPot
    rw [hM, hs]
  have e1 : swapPot q (V.card + 1) = 1 / (M + 1 + s) := by
    unfold swapPot
    rw [Nat.cast_add, Nat.cast_one, hs, show (V.card : ℝ) + 1 - 1 = M + 1 by linarith only [hM]]
  have e2 : swapPot q (V.card - 1) = 1 / (M - 1 + s) := by
    unfold swapPot
    rw [Nat.cast_sub hv, Nat.cast_one, hM, hs]
  have hz : (falseCount (n := n) (fun i => decide (i ∈ V)) : ℝ) = n - V.card := by
    have h5 := card_filter_decide_mem V false
    rw [ite_eq_right (by decide : ¬ false = true)] at h5
    exact h5
  have h6 : S ≤ ((N + 2) * (N + 1) - 2 * (1 - oneSiteProb q) * N) * swapPot q V.card := by
    rw [hS, sum_exchRow (oneSiteProb q) (swapPot q) V.card hM hN ⟨x, y, hxy⟩ (fun i => decide (i ∈ V))
      (decide_eq_true hx) (decide_eq_false hy) hz, e0, e1, e2]
    exact swap_real hs0 hus (oneSiteProb_le hq) hM3 hMN
  refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hB) (one_div_pos.2 hD).le).trans_eq ?_)
  have hi : (n : ℝ) * (n - 1) * (1 / (n * (n - 1))) = 1 := mul_one_div_cancel hD.ne'
  unfold swapRate
  rw [hN]
  linear_combination B * swapPot q V.card * hi

/-! ## All gates -/

theorem swapRate_nonneg (hn : 2 ≤ n) : 0 ≤ swapRate n q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ oneSiteProb q * ((n : ℝ) - 2) := mul_nonneg (oneSiteProb_pos q).le (by linarith only [hn'])
  unfold swapRate
  rw [sub_nonneg, div_le_one (PairSize.denom_pos hn)]
  linarith only [h1, sq_nonneg ((n : ℝ) - 2), hn']

/-- Exchanges after `T` gates. -/
theorem swapLe_iterate (hq : 2 ≤ q) (hn : 3 ≤ n) {g : Finset (Fin n) → ℝ} (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) (T : ℕ) :
    SwapLe q (n * swapRate n q ^ T) ((pairOp (unifW n) q)^[T] g) := by
  induction T with
  | zero =>
    intro V x y hx _
    have h1 : |g V - g (V.map (Equiv.swap x y).toEmbedding)| ≤ 1 := abs_le.2
      ⟨by linarith only [(hg V).1, (hg (V.map (Equiv.swap x y).toEmbedding)).2],
        by linarith only [(hg V).2, (hg (V.map (Equiv.swap x y).toEmbedding)).1]⟩
    have hv1 : 1 ≤ V.card := card_pos.2 ⟨x, hx⟩
    have hv : (1 : ℝ) ≤ V.card := by exact_mod_cast hv1
    have hvn : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
    have hs0 : 0 < 1 / (q : ℝ) ^ 2 := one_div_pos.2 (by linarith only [hq1])
    have hs1 : 1 / (q : ℝ) ^ 2 ≤ 1 := (div_le_one (by linarith only [hq1])).2 hq1
    refine h1.trans ?_
    rw [pow_zero, mul_one, swapPot, mul_one_div, one_le_div (by linarith only [hv, hs0])]
    linarith only [hvn, hs1]
  | succ T ih =>
    have h1 := ih.pairOp hq hn (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (swapRate_nonneg (by omega)) T))
    rw [mul_assoc, ← pow_succ] at h1
    rw [Function.iterate_succ_apply']
    exact h1

/-- The comparison with the potential of `MatchingsHoles/Positions.lean`. -/
theorem swapPot_le (hq : 1 ≤ q) {w : ℕ} (hw : 1 ≤ w) : swapPot q w ≤ (q : ℝ) ^ 2 * LayerGates.psi w := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := by linarith only [hq1]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact one_div_pos.2 hq0
  have hsq : (q : ℝ) ^ 2 * s = 1 := by
    rw [hs]
    exact mul_one_div_cancel hq0.ne'
  unfold swapPot LayerGates.psi
  rw [← hs, mul_one_div, div_le_div_iff₀ (by linarith only [hw', hs0]) (by linarith only [hw'])]
  have h1 : 0 ≤ ((q : ℝ) ^ 2 - 1) * ((w : ℝ) - 1) :=
    mul_nonneg (by linarith only [hq1]) (by linarith only [hw'])
  have h2 : (q : ℝ) ^ 2 * ((w : ℝ) - 1 + s) = ((q : ℝ) ^ 2 - 1) * ((w : ℝ) - 1) + ((w : ℝ) - 1) + (q : ℝ) ^ 2 * s := by
    ring
  rw [h2, hsq]
  linarith only [h1]

theorem SwapLe.swapLip (hq : 1 ≤ q) {B : ℝ} (hB : 0 ≤ B) {F : Finset (Fin n) → ℝ} (hF : SwapLe q B F) :
    SwapLip ((q : ℝ) ^ 2 * B) F := by
  intro V x y hx hy
  have hv : 1 ≤ V.card := card_pos.2 ⟨x, hx⟩
  refine (hF V x y hx hy).trans ((mul_le_mul_of_nonneg_left (swapPot_le hq hv) hB).trans_eq ?_)
  ring

theorem sqrt_six_div_le (hq : 2 ≤ q) : √(6 / oneSiteProb q) ≤ 2 * q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 6 / oneSiteProb q = 3 * ((q : ℝ) ^ 2 + 1) := by
    unfold oneSiteProb
    rw [div_div_eq_mul_div]
    ring
  rw [h1, Real.sqrt_le_iff]
  refine ⟨by linarith only [hq'], ?_⟩
  have h2 : (2 : ℝ) * 2 ≤ q * q := mul_le_mul hq' hq' (by norm_num) (by linarith only [hq'])
  linarith only [h2]

/-- **The support chain forgets its start.** After `t + s` gates on uniformly random pairs, `s ≈ n/8`, the mean of a
function with values in `[0, 1]` is almost the same for all nonempty starting sets. The first term comes from the
positions of the sites, the second from the size. -/
theorem abs_pairOp_iterate_sub_le (hq : 2 ≤ q) (hn : 100 ≤ n) {κ : ℝ} (hκ : 2 ≤ κ) {g : Finset (Fin n) → ℝ}
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) {s t : ℕ} (hs : n ≤ 8 * s) (hs' : 8 * s ≤ n + 8) {V W : Finset (Fin n)}
    (hV : V.Nonempty) (hW : W.Nonempty) :
    |(pairOp (unifW n) q)^[t + s] g V - (pairOp (unifW n) q)^[t + s] g W| ≤
      6 * (q : ℝ) ^ 2 * n * swapRate n q ^ (t + s) +
        16 * q * (n * √n) * (κ + 1) * PairSize.sizeRate (oneSiteProb q) n κ ^ t := by
  have hu0 := oneSiteProb_pos q
  have hu1 := oneSiteProb_le hq
  have hB : 0 ≤ (n : ℝ) * swapRate n q ^ (t + s) :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (swapRate_nonneg (by omega)) _)
  have hD : 0 ≤ (q : ℝ) ^ 2 * (n * swapRate n q ^ (t + s)) := mul_nonneg (sq_nonneg _) hB
  have hL : SwapLip ((q : ℝ) ^ 2 * (n * swapRate n q ^ (t + s))) ((pairOp (unifW n) q)^[t + s] g) :=
    (swapLe_iterate hq (by omega) hg (t + s)).swapLip (by omega) hB
  -- after averaging over the relabellings only the size matters
  obtain ⟨h, hh, hsym⟩ := relabelMean_eq_card g hg
  have hrel : ∀ A : Finset (Fin n), relabelMean ((pairOp (unifW n) q)^[t + s] g) A =
      (PairSize.sizeOp (oneSiteProb q) n)^[t + s] h A.card := by
    intro A
    rw [← iterate_pairOp_relabelMean, hsym, pairOp_iterate_card_fun (show 2 ≤ n by omega) h (t + s)]
  have a1 := hL.abs_sub_relabelMean_le hD hV
  have a2 := hL.abs_sub_relabelMean_le hD hW
  rw [hrel] at a1 a2
  have hVn : V.card ≤ n := (card_le_univ V).trans_eq (Fintype.card_fin n)
  have hWn : W.card ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
  have hV1 : 1 ≤ V.card := card_pos.2 hV
  have hW1 : 1 ≤ W.card := card_pos.2 hW
  have a3 := PairSize.abs_iterate_sub_le_size hu0 hu1 hn hκ (h := h)
    (fun w _ _ => abs_le.2 ⟨by linarith only [(hh w).1], (hh w).2⟩) hs hs' (t := t) hV1 hVn hW1 hWn
  have a4 : 8 * √(6 / oneSiteProb q) * (n * √n) * (κ + 1) * PairSize.sizeRate (oneSiteProb q) n κ ^ t ≤
      16 * q * (n * √n) * (κ + 1) * PairSize.sizeRate (oneSiteProb q) n κ ^ t := by
    have k1 : 8 * √(6 / oneSiteProb q) ≤ 16 * q := by linarith only [sqrt_six_div_le hq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 ?_) ?_) ?_
    · exact mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
    · linarith only [hκ]
    · exact pow_nonneg (PairSize.sizeRate_nonneg hu0 hu1 (by omega) (by linarith only [hκ])) t
  have b1 := _root_.abs_sub_le ((pairOp (unifW n) q)^[t + s] g V)
    ((PairSize.sizeOp (oneSiteProb q) n)^[t + s] h V.card) ((pairOp (unifW n) q)^[t + s] g W)
  have b2 := _root_.abs_sub_le ((PairSize.sizeOp (oneSiteProb q) n)^[t + s] h V.card)
    ((PairSize.sizeOp (oneSiteProb q) n)^[t + s] h W.card) ((pairOp (unifW n) q)^[t + s] g W)
  rw [abs_sub_comm ((PairSize.sizeOp (oneSiteProb q) n)^[t + s] h W.card)] at b2
  have c : 6 * (q : ℝ) ^ 2 * n * swapRate n q ^ (t + s) = 3 * ((q : ℝ) ^ 2 * (n * swapRate n q ^ (t + s))) +
      3 * ((q : ℝ) ^ 2 * (n * swapRate n q ^ (t + s))) := by ring
  rw [c]
  linarith only [a1, a2, a3, a4, b1, b2]

end StrongDesign

end
