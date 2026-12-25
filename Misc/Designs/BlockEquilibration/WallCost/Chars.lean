import Misc.Designs.BlockEquilibration.WallCost.PiGeom

/-!
# Characters, the matrices `M_W`, and the weight bound

Lemma 1 and the weight argument of Theorem 1 of the note `BlockEquilibration/note/wall_cost.md`, in the
spectrum-free form used by `WallCost/L2Upper.lean`.

* `charBasis n`: the matrix `x, T ↦ χ_T(x)`. `charMat q e` (`M_e`) and `schedCharMat q W` (`M_W`, the product of
  the `M_g` in list order) are the action of `P_e`, `P_W` on the characters:
  `sched_mul_charBasis : P_W C = C M_W` (`gate_mul_charBasis` for one gate; `sched_mulVec_charF` pointwise).
* `trace_sched_eq_trace_schedCharMat`: `tr P_W = tr M_W` (via the orthogonality
  `charBasis_mul_transpose`, `transpose_mul_charBasis`).
* `schedCharMat_of_not_live`: the columns of the absorbers `∅`, `univ` are unit vectors;
  `charMat_nonneg`, `schedCharMat_nonneg`: all entries are `≥ 0`.
* `wallW n T = sin(π |T| / n)`, `wallW_nonneg`, `wallW_pos` (live `T`), `wallW_of_not_live`, and the
  one-gate identity `wallW_cross : β (w(T \ e) + w(T ∪ e)) = c_n w(T)`.
* `wc_weight_bound : ∑_U w(U) M_{W.reverse}(U, T) ≤ c_n^{m*(W; T)} w(T)`;
  `wc_diag_le : M_{W.reverse}(T, T) ≤ c_n^{m*(W; T)}` for live `T`;
  `wc_trace_schedCharMat_le : tr M_V ≤ 2 + 2^n c_n^{m*(V)}` for a palindromic `V`.
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Characters and the gate matrices `M_e` -/

/-- The matrix of the characters: `charBasis x T = χ_T(x)`. -/
def charBasis (n : ℕ) : Matrix (Config n) (Finset (Fin n)) ℝ := fun x T => charF T x

/-- `M_e`: the action of `P_e` on the characters, `P_e χ_T = ∑_U M_e(U, T) χ_U`. If `e` crosses `T`,
`P_e χ_T = β (χ_{T \ e} + χ_{T ∪ e})`; otherwise `P_e χ_T = χ_T`. -/
def charMat (q : ℝ) (e : Gate n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun U T =>
  if IsCross T e then
    beta q * ((if U = T \ {e.fst, e.snd} then 1 else 0) + (if U = T ∪ {e.fst, e.snd} then 1 else 0))
  else if U = T then 1 else 0

/-- `M_W = M_{g₁} ⋯ M_{g_m}` for `W = (g₁, …, g_m)`. -/
def schedCharMat (q : ℝ) (W : List (Gate n)) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  (W.map (charMat q)).prod

@[simp] theorem schedCharMat_nil (q : ℝ) : schedCharMat q ([] : List (Gate n)) = 1 := by
  simp [schedCharMat]

theorem schedCharMat_cons (q : ℝ) (e : Gate n) (W : List (Gate n)) :
    schedCharMat q (e :: W) = charMat q e * schedCharMat q W := by simp [schedCharMat]

theorem schedCharMat_append (q : ℝ) (W V : List (Gate n)) :
    schedCharMat q (W ++ V) = schedCharMat q W * schedCharMat q V := by
  simp [schedCharMat, List.prod_append]

theorem schedCharMat_singleton (q : ℝ) (e : Gate n) : schedCharMat q [e] = charMat q e := by
  simp [schedCharMat]

theorem wc_beta_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ beta q :=
  div_nonneg (by linarith) (by positivity)

theorem wc_eta_eq_two_mul_beta (q : ℝ) : eta q = 2 * beta q := by
  unfold eta beta; ring

/-! ### Crossing sets -/

private theorem mem_pullback' (T : Finset (Fin n)) (u v i : Fin n) :
    i ∈ pullback T u v ↔ (if i = u then v ∈ T else i ∈ T) := by
  simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and, relabel, Function.update_apply,
    id]
  by_cases h : i = u <;> simp [h]

theorem wc_isCross_cases {T : Finset (Fin n)} {e : Gate n} (h : IsCross T e) :
    (e.fst ∈ T ∧ e.snd ∉ T) ∨ (e.fst ∉ T ∧ e.snd ∈ T) := by
  unfold IsCross at h
  tauto

theorem wc_cross_pullback {T : Finset (Fin n)} {e : Gate n} (h : IsCross T e) :
    (pullback T e.fst e.snd = T \ {e.fst, e.snd} ∧ pullback T e.snd e.fst = T ∪ {e.fst, e.snd}) ∨
    (pullback T e.fst e.snd = T ∪ {e.fst, e.snd} ∧ pullback T e.snd e.fst = T \ {e.fst, e.snd}) := by
  have hne := e.ne
  rcases wc_isCross_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor <;> ext i <;> simp only [mem_pullback', Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] <;> by_cases hi1 : i = e.fst <;>
      by_cases hi2 : i = e.snd <;> simp_all
  · right
    constructor <;> ext i <;> simp only [mem_pullback', Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] <;> by_cases hi1 : i = e.fst <;>
      by_cases hi2 : i = e.snd <;> simp_all

theorem wc_not_cross_pullback {T : Finset (Fin n)} {e : Gate n} (h : ¬ IsCross T e) :
    pullback T e.fst e.snd = T ∧ pullback T e.snd e.fst = T := by
  have h' : e.fst ∈ T ↔ e.snd ∈ T := by unfold IsCross at h; tauto
  constructor <;> ext i <;> simp only [mem_pullback'] <;> by_cases hi1 : i = e.fst <;>
    by_cases hi2 : i = e.snd <;> simp_all

theorem wc_cross_card {T : Finset (Fin n)} {e : Gate n} (h : IsCross T e) :
    (T \ {e.fst, e.snd}).card + 1 = T.card ∧ (T ∪ {e.fst, e.snd}).card = T.card + 1 := by
  have hne := e.ne
  rcases wc_isCross_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 : T \ {e.fst, e.snd} = T.erase e.fst := by
      ext i; by_cases hi1 : i = e.fst <;> by_cases hi2 : i = e.snd <;> simp_all
    have a2 : T ∪ {e.fst, e.snd} = insert e.snd T := by
      ext i; by_cases hi1 : i = e.fst <;> by_cases hi2 : i = e.snd <;> simp_all
    rw [a1, a2, Finset.card_erase_of_mem h1, Finset.card_insert_of_notMem h2]
    have := Finset.card_pos.2 ⟨_, h1⟩
    omega
  · have a1 : T \ {e.fst, e.snd} = T.erase e.snd := by
      ext i; by_cases hi1 : i = e.fst <;> by_cases hi2 : i = e.snd <;> simp_all
    have a2 : T ∪ {e.fst, e.snd} = insert e.fst T := by
      ext i; by_cases hi1 : i = e.fst <;> by_cases hi2 : i = e.snd <;> simp_all
    rw [a1, a2, Finset.card_erase_of_mem h2, Finset.card_insert_of_notMem h1]
    have := Finset.card_pos.2 ⟨_, h2⟩
    omega


/-! ## Expansion of `P_W` on characters -/

theorem gate_mul_charBasis {q : ℝ} (hq : 1 < q) (e : Gate n) :
    gateKernel q e * charBasis n = charBasis n * charMat q e := by
  ext x T
  have h1 : (gateKernel q e * charBasis n) x T = (gateKernel q e).mulVec (charF T) x := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, charBasis]
  rw [h1, gate_char hq e T x, Matrix.mul_apply]
  simp only [charBasis, charMat]
  by_cases hc : IsCross T e
  · have hc' : Crosses T (e.fst, e.snd) := hc
    simp only [hc, hc', ite_true, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    rcases wc_cross_pullback hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, wc_eta_eq_two_mul_beta] <;> ring
  · have hc' : ¬ Crosses T (e.fst, e.snd) := hc
    obtain ⟨h1, h2⟩ := wc_not_cross_pullback hc
    simp only [hc, hc', ite_false, h1, h2]
    simp

/-- `P_W C = C M_W`. -/
theorem sched_mul_charBasis {q : ℝ} (hq : 1 < q) (W : List (Gate n)) :
    schedKernel q W * charBasis n = charBasis n * schedCharMat q W := by
  induction W with
  | nil => simp [wc_schedKernel_nil]
  | cons e W ih =>
    rw [wc_schedKernel_cons, schedCharMat_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      gate_mul_charBasis hq, Matrix.mul_assoc]

theorem sched_mulVec_charF {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (T : Finset (Fin n)) (x : Config n) :
    (schedKernel q W).mulVec (charF T) x = ∑ U, schedCharMat q W U T * charF U x := by
  have := congrFun (congrFun (sched_mul_charBasis hq W) x) T
  simp only [Matrix.mul_apply, charBasis] at this
  simp only [Matrix.mulVec, dotProduct]
  rw [this]
  exact Finset.sum_congr rfl fun U _ => mul_comm _ _


/-! ## The trace -/

theorem charBasis_mul_transpose (n : ℕ) :
    charBasis n * (charBasis n)ᵀ = ((2 : ℝ) ^ n) • (1 : Matrix (Config n) (Config n) ℝ) := by
  ext τ y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, charBasis, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [← indicator_expansion τ y]
  by_cases h : τ = y <;> simp [h, eq_comm]

theorem transpose_mul_charBasis (n : ℕ) :
    (charBasis n)ᵀ * charBasis n = ((2 : ℝ) ^ n) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) := by
  have hcard : Fintype.card (Config n) = Fintype.card (Finset (Fin n)) := by simp
  have h2 : ((2 : ℝ) ^ n)⁻¹ • charBasis n * (charBasis n)ᵀ = 1 := by
    rw [Matrix.smul_mul, charBasis_mul_transpose, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have h3 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 h2
  rw [Matrix.mul_smul] at h3
  have h4 := congrArg (fun M => ((2 : ℝ) ^ n) • M) h3
  simpa [smul_smul] using h4

/-- `tr P_W = tr M_W`. -/
theorem trace_sched_eq_trace_schedCharMat {q : ℝ} (hq : 1 < q) (W : List (Gate n)) :
    (schedKernel q W).trace = (schedCharMat q W).trace := by
  have h1 : schedKernel q W * (charBasis n * (charBasis n)ᵀ) =
      charBasis n * schedCharMat q W * (charBasis n)ᵀ := by
    rw [← Matrix.mul_assoc, sched_mul_charBasis hq]
  rw [charBasis_mul_transpose, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    transpose_mul_charBasis, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul] at h2
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) h2

/-! ## Absorbers and nonnegativity -/

theorem wc_not_isLive_iff {T : Finset (Fin n)} : ¬ IsLive T ↔ T = ∅ ∨ T = univ := by
  unfold IsLive
  rw [not_and_or, Finset.not_nonempty_iff_eq_empty, not_not]

theorem wc_not_isCross_of_not_live {T : Finset (Fin n)} (e : Gate n) (h : ¬ IsLive T) : ¬ IsCross T e := by
  rcases wc_not_isLive_iff.1 h with rfl | rfl <;> simp [IsCross]

theorem charMat_of_not_live (q : ℝ) (e : Gate n) {T : Finset (Fin n)} (h : ¬ IsLive T)
    (U : Finset (Fin n)) : charMat q e U T = if U = T then 1 else 0 := by
  simp [charMat, wc_not_isCross_of_not_live e h]

/-- The columns of the absorbers `∅`, `univ` of `M_W` are unit vectors. -/
theorem schedCharMat_of_not_live (q : ℝ) {T : Finset (Fin n)} (h : ¬ IsLive T) (W : List (Gate n))
    (U : Finset (Fin n)) : schedCharMat q W U T = if U = T then 1 else 0 := by
  induction W generalizing U with
  | nil => simp [Matrix.one_apply]
  | cons e W ih =>
    rw [schedCharMat_cons, Matrix.mul_apply]
    simp [ih, charMat_of_not_live q e h]

theorem charMat_nonneg {q : ℝ} (hq : 1 < q) (e : Gate n) (U T : Finset (Fin n)) :
    0 ≤ charMat q e U T := by
  by_cases hc : IsCross T e
  · simp only [charMat, hc, ite_true]
    exact mul_nonneg (wc_beta_nonneg hq) (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  · simp only [charMat, hc, ite_false]
    split_ifs <;> norm_num

theorem schedCharMat_nonneg {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (U T : Finset (Fin n)) :
    0 ≤ schedCharMat q W U T := by
  induction W generalizing U with
  | nil => simp only [schedCharMat_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons e W ih =>
    rw [schedCharMat_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun V _ => mul_nonneg (charMat_nonneg hq e U V) (ih V)

/-! ## The weight `w(T) = sin(π |T| / n)` -/

/-- The weight `w(T) = sin(π |T| / n)`. -/
def wallW (n : ℕ) (T : Finset (Fin n)) : ℝ := Real.sin (Real.pi * T.card / n)

theorem wallW_nonneg (hn : 0 < n) (T : Finset (Fin n)) : 0 ≤ wallW n T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (T.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ T)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hn']
    nlinarith [Real.pi_pos]

theorem wallW_pos {T : Finset (Fin n)} (hT : IsLive T) : 0 < wallW n T := by
  obtain ⟨i, hi⟩ := hT.1
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hk : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  have hlt : (T.card : ℝ) < n := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hT.2)
    simpa using (by exact_mod_cast this : (T.card : ℝ) < (univ : Finset (Fin n)).card)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

theorem wallW_of_not_live (hn : 0 < n) {T : Finset (Fin n)} (h : ¬ IsLive T) : wallW n T = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases wc_not_isLive_iff.1 h with rfl | rfl
  · simp [wallW]
  · simp [wallW, hn']


/-- One crossing gate: `β (w(T \ e) + w(T ∪ e)) = c_n w(T)`. -/
theorem wallW_cross (q : ℝ) {T : Finset (Fin n)} {e : Gate n} (h : IsCross T e) :
    beta q * (wallW n (T \ {e.fst, e.snd}) + wallW n (T ∪ {e.fst, e.snd})) =
      cWall n q * wallW n T := by
  obtain ⟨h1, h2⟩ := wc_cross_card h
  have c1 : ((T \ {e.fst, e.snd}).card : ℝ) = (T.card : ℝ) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at this
    linarith
  have c2 : ((T ∪ {e.fst, e.snd}).card : ℝ) = (T.card : ℝ) + 1 := by
    exact_mod_cast h2
  unfold wallW cWall
  rw [c1, c2]
  have e1 : Real.pi * ((T.card : ℝ) - 1) / n = Real.pi * T.card / n - Real.pi / n := by ring
  have e2 : Real.pi * ((T.card : ℝ) + 1) / n = Real.pi * T.card / n + Real.pi / n := by ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring

theorem cWall_nonneg {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) : 0 ≤ cWall n q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cWall
  refine mul_nonneg (by have := wc_beta_nonneg hq; positivity) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have : 0 ≤ Real.pi / n := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.pi_pos]

theorem cWall_le_one {q : ℝ} (hq : 1 < q) (n : ℕ) : cWall n q ≤ 1 := by
  have hb : 2 * beta q ≤ 1 := by
    unfold beta
    rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [sq_nonneg (q - 1)]
  have hb0 := wc_beta_nonneg hq
  unfold cWall
  calc 2 * beta q * Real.cos (Real.pi / n) ≤ 2 * beta q :=
        mul_le_of_le_one_right (by linarith) (Real.cos_le_one _)
    _ ≤ 1 := hb

theorem weight_bound_not_live {q : ℝ} (hn : 0 < n) {T : Finset (Fin n)} (hT : ¬ IsLive T)
    (W : List (Gate n)) :
    ∑ U, wallW n U * schedCharMat q W.reverse U T ≤ epow (cWall n q) (mstarFrom W T) * wallW n T := by
  rw [mstarFrom_of_not_live hT, epow_top, zero_mul]
  simp [schedCharMat_of_not_live q hT, wallW_of_not_live hn hT]

/-- The weight inequality: `∑_U w(U) M_{W^rev}(U, T) ≤ c_n^{m*(W; T)} w(T)`. -/
theorem wc_weight_bound {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (W : List (Gate n)) (T : Finset (Fin n)) :
    ∑ U, wallW n U * schedCharMat q W.reverse U T ≤
      epow (cWall n q) (mstarFrom W T) * wallW n T := by
  have hn0 : 0 < n := by omega
  have hc0 := cWall_nonneg hq hn
  have hc1 := cWall_le_one hq n
  have hβ := wc_beta_nonneg hq
  induction W generalizing T with
  | nil =>
    by_cases hT : IsLive T
    · simp [hT, Matrix.one_apply]
    · exact weight_bound_not_live hn0 hT []
  | cons g W ih =>
    by_cases hT : IsLive T
    swap
    · exact weight_bound_not_live hn0 hT _
    rw [List.reverse_cons, schedCharMat_append, schedCharMat_singleton]
    have hexp : ∑ U, wallW n U * (schedCharMat q W.reverse * charMat q g) U T =
        ∑ V, (∑ U, wallW n U * schedCharMat q W.reverse U V) * charMat q g V T := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun U _ => by ring
    rw [hexp]
    have hle : ∑ V, (∑ U, wallW n U * schedCharMat q W.reverse U V) * charMat q g V T ≤
        ∑ V, (epow (cWall n q) (mstarFrom W V) * wallW n V) * charMat q g V T :=
      Finset.sum_le_sum fun V _ => mul_le_mul_of_nonneg_right (ih V) (charMat_nonneg hq g V T)
    refine hle.trans ?_
    by_cases hc : IsCross T g
    · rw [mstarFrom_cons_cross hT hc, epow_one_add]
      simp only [charMat, hc, ite_true, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      set m1 := mstarFrom W (T \ {g.fst, g.snd})
      set m2 := mstarFrom W (T ∪ {g.fst, g.snd})
      have hE := epow_nonneg hc0 (min m2 m1)
      have i1 : epow (cWall n q) m1 ≤ epow (cWall n q) (min m2 m1) := by
        rw [epow_min hc0 hc1]; exact le_max_right _ _
      have i2 : epow (cWall n q) m2 ≤ epow (cWall n q) (min m2 m1) := by
        rw [epow_min hc0 hc1]; exact le_max_left _ _
      have hw1 := wallW_nonneg hn0 (T \ {g.fst, g.snd})
      have hw2 := wallW_nonneg hn0 (T ∪ {g.fst, g.snd})
      have j1 := mul_le_mul_of_nonneg_right i1 (mul_nonneg hw1 hβ)
      have j2 := mul_le_mul_of_nonneg_right i2 (mul_nonneg hw2 hβ)
      have hcr := congrArg (fun r => epow (cWall n q) (min m2 m1) * r) (wallW_cross q hc)
      nlinarith [j1, j2, hcr]
    · rw [mstarFrom_cons_not_cross hT hc]
      simp [charMat, hc]


/-- On the diagonal at a live `T`: `M_{W^rev}(T, T) ≤ c_n^{m*(W; T)}`. -/
theorem wc_diag_le {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (W : List (Gate n)) {T : Finset (Fin n)}
    (hT : IsLive T) : schedCharMat q W.reverse T T ≤ epow (cWall n q) (mstarFrom W T) := by
  have hn0 : 0 < n := by omega
  have h := wc_weight_bound hq hn W T
  have hw := wallW_pos hT
  have h2 : wallW n T * schedCharMat q W.reverse T T ≤
      ∑ U, wallW n U * schedCharMat q W.reverse U T :=
    Finset.single_le_sum (f := fun U => wallW n U * schedCharMat q W.reverse U T)
      (fun U _ => mul_nonneg (wallW_nonneg hn0 U) (schedCharMat_nonneg hq _ U T)) (Finset.mem_univ T)
  exact le_of_mul_le_mul_left (by linarith [mul_comm (epow (cWall n q) (mstarFrom W T)) (wallW n T)]) hw

/-- For a palindromic `V`: `tr M_V ≤ 2 + 2^n c_n^{m*(V)}`. -/
theorem wc_trace_schedCharMat_le {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (V : List (Gate n))
    (hV : V.reverse = V) :
    (schedCharMat q V).trace ≤ 2 + 2 ^ n * epow (cWall n q) (mstar V) := by
  have hn0 : 0 < n := by omega
  have hc0 := cWall_nonneg hq hn
  have hc1 := cWall_le_one hq n
  have hne : (∅ : Finset (Fin n)) ≠ univ := by
    intro h
    have : (⟨0, hn0⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ _
    simp at this
  have hsplit := Finset.sum_add_sum_compl ({∅, univ} : Finset (Finset (Fin n)))
    (fun U => schedCharMat q V U U)
  have hs1 : ∑ U ∈ ({∅, univ} : Finset (Finset (Fin n))), schedCharMat q V U U = 2 := by
    rw [Finset.sum_pair hne, schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inl rfl)),
      schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inr rfl))]
    simp
    norm_num
  have hs2 : ∑ U ∈ ({∅, univ} : Finset (Finset (Fin n)))ᶜ, schedCharMat q V U U ≤
      2 ^ n * epow (cWall n q) (mstar V) := by
    have hb : ∀ U ∈ ({∅, univ} : Finset (Finset (Fin n)))ᶜ,
        schedCharMat q V U U ≤ epow (cWall n q) (mstar V) := by
      intro U hU
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      have hlive : IsLive U := by
        by_contra h
        rcases wc_not_isLive_iff.1 h with h | h
        · exact hU.1 h
        · exact hU.2 h
      have := wc_diag_le hq hn V hlive
      rw [hV] at this
      exact this.trans (epow_anti hc0 hc1 (mstar_le V U))
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (({∅, univ} : Finset (Finset (Fin n)))ᶜ.card : ℝ) ≤ 2 ^ n := by
      have := Finset.card_le_univ (({∅, univ} : Finset (Finset (Fin n)))ᶜ)
      simp only [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcard (epow_nonneg hc0 _)
  have htr : (schedCharMat q V).trace = ∑ U, schedCharMat q V U U := rfl
  rw [htr, ← hsplit, hs1]
  linarith

end BlockEquilibration
