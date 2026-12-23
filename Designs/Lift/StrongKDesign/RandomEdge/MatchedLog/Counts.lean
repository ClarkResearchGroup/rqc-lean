import StrongKDesign.RandomEdge.Exp.Const
import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.MatchedLog.CountDefs
import StrongKDesign.RandomEdge.MatchedLog.Statement
import StrongKDesign.Tools.BellDefect.SingleConst

/-!
# Arithmetic of the matched reduction for random edges

Real-number inequalities for the proof of `randomEdgeMatchedLog` (`StrongKDesign/RandomEdge/MatchedLog/Main.lean`). No operators appear
in this file, except that `IsMinCut` is a condition on a graph. Throughout, `x = log (1/θ)` and `U = log n + x`.

## Main results

* `IsMinCut.bounds`: `1 ≤ c`, `c ≤ E` and `c ≤ n` for the edge connectivity `c` of a connected graph.
* `kTheta_le_self`, `log_kTheta_le`: the accuracy `kTheta 136 θ k` against `θ`.
* `maEps1`, `maTL`: the accuracy and the length of the small-`θ` seed.
* `maReps θ η`: number of repetitions that amplify a parallel error `θ ≤ 1/4` to `η` (`maReps_spec`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The edge connectivity -/

theorem IsMinCut.bounds {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hconn : G.Connected)
    (h : IsMinCut G c) : 1 ≤ c ∧ c ≤ reE G ∧ c ≤ n := by
  classical
  obtain ⟨hc, A, hA, hA', hcard⟩ := h
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    exact hA' (Finset.eq_univ_of_forall h)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p⟩ := hconn.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑A : Set (Fin n)) (by simpa using hu) (by simpa using hv)
    rw [← hcard, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨(d.fst, d.snd), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨⟨by simpa using hd1, by simpa using hd2⟩, d.adj⟩⟩
  · rw [← hcard]
    have hne : ∀ p ∈ (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2), p.1 ≠ p.2 := fun p hp =>
      (Finset.mem_filter.mp hp).2.ne
    refine Finset.card_le_card_of_injOn
      (fun p => if h : p.1 < p.2 then ⟨(p.1, p.2), h.ne⟩ else
        if h' : p.2 < p.1 then ⟨(p.2, p.1), h'.ne⟩ else ⟨(u, v), fun e : u = v => hv (e ▸ hu)⟩) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_coe.mp hp
      have hadj := (Finset.mem_filter.mp hp').2
      rcases lt_or_gt_of_ne (hne p hp') with h | h
      · simp [reEdges, h, hadj]
      · simp [reEdges, h, h.not_gt, hadj.symm]
    · intro p hp p' hp' hpp
      have m := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have m' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have a := Finset.mem_product.mp m.1
      have a' := Finset.mem_product.mp m'.1
      rcases lt_or_gt_of_ne (hne p (Finset.mem_coe.mp hp)) with h | h <;>
        rcases lt_or_gt_of_ne (hne p' (Finset.mem_coe.mp hp')) with h' | h'
      · simp only [h, h', ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact Prod.ext hpp.1 hpp.2
      · simp only [h, h', h'.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact absurd (hpp.1 ▸ a.1) (Finset.mem_compl.mp a'.2)
      · simp only [h, h', h.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact absurd (hpp.1 ▸ a'.1) (Finset.mem_compl.mp a.2)
      · simp only [h, h', h.not_gt, h'.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact Prod.ext hpp.2 hpp.1
  · have hne : ({u} : Finset (Fin n)) ≠ Finset.univ := by
      intro h
      have := Finset.mem_univ v
      rw [← h, Finset.mem_singleton] at this
      exact hv (this ▸ hu)
    refine (card_bd_ge_of_isEdgeConnected hc (Finset.singleton_nonempty u) hne).trans ?_
    unfold SetChain.bd
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Finset.card_le_univ _).trans (by simp)

/-! ## Logarithms -/

theorem midTmin_scale (k : ℕ) (θ : ℝ) : midTmin k θ = θ ^ 2 * midTmin k 1 := by
  unfold midTmin midT
  ring

theorem ma_log_scale {A N θ : ℝ} (hA : 0 < A) (hN : 0 < N) (hθ : 0 < θ) :
    Real.log (A * N / θ ^ 2) = Real.log A + Real.log N + 2 * Real.log (1 / θ) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hA.ne' hN.ne', Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem ma_le_abs_mul {a U : ℝ} (hU : 1 ≤ U) : a ≤ |a| * U :=
  (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) hU)

theorem ma_ceil_le {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) : (⌈a⌉₊ : ℝ) ≤ b + 1 :=
  (Nat.cast_le.mpr (Nat.ceil_mono h)).trans (Nat.ceil_lt_add_one hb).le

theorem ma_log_n_nonneg (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n

/-- `log_q (e^y) ≤ 2 y` for `q ≥ 2`, `y ≥ 0`. -/
theorem ma_div_log_q (hq : 2 ≤ q) {y : ℝ} (hy : 0 ≤ y) : y / Real.log q ≤ 2 * y := by
  have h := half_le_log_q hq
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem arbLam_scale (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    arbLam n q k θ = arbLam 1 q k 1 + Real.log n + 2 * Real.log (1 / θ) := by
  have ht := midTmin_pos (k := k) one_pos
  have hl := half_le_log_q hq
  have hl0 : 0 < Real.log q := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold arbLam
  rw [← ma_log_scale (by positivity) hn0 hθ, midTmin_scale k θ]
  congr 1
  push_cast
  field_simp

theorem arbLam_le_maCL (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    arbLam n q k θ ≤ maCL q k * (Real.log n + Real.log (1 / θ)) := by
  have hΛ := ma_log_n_nonneg n
  have h := ma_le_abs_mul (a := arbLam 1 q k 1) (U := Real.log n + Real.log (1 / θ)) (by linarith)
  rw [arbLam_scale hq hk hn hθ]
  unfold maCL
  linarith

theorem log_rsZ0_le_maCQ (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ)
    (hx : 1 ≤ Real.log (1 / θ)) :
    Real.log (2 * rsZ0 n q k Δ / midTmin k θ) ≤ maCQ q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have ht := midTmin_pos (k := k) one_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΛ := ma_log_n_nonneg n
  have hZe : rsZ0 n q k Δ = rsZ0 1 q k Δ * (n : ℝ) ^ 4 := by
    unfold rsZ0
    push_cast
    ring
  have hZ : 0 < rsZ0 1 q k Δ := by
    have h := rsZ0_pos (n := n) hn hq hk hΔ
    rw [hZe] at h
    exact pos_of_mul_pos_left h (by positivity)
  have e : 2 * rsZ0 n q k Δ / midTmin k θ = 2 * rsZ0 1 q k Δ / midTmin k 1 * (n : ℝ) ^ 4 / θ ^ 2 := by
    rw [hZe, midTmin_scale k θ]
    field_simp
  have h := ma_le_abs_mul (a := Real.log (2 * rsZ0 1 q k Δ / midTmin k 1))
    (U := Real.log n + Real.log (1 / θ)) (by linarith)
  rw [e, ma_log_scale (by positivity) (by positivity) hθ, Real.log_pow]
  unfold maCQ
  push_cast
  linarith

theorem rsL_le_maCY (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ)
    (hx : 1 ≤ Real.log (1 / θ)) :
    (rsL n q k Δ θ : ℝ) ≤ maCY q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have ht := midTmin_pos (k := k) one_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΛ := ma_log_n_nonneg n
  have e1 : rsY n q k Δ θ = rsY 1 q k Δ 1 * (n : ℝ) ^ 4 / θ ^ 2 := by
    unfold rsY
    rw [midTmin_scale k θ]
    push_cast
    field_simp
  have hY : 0 < rsY 1 q k Δ 1 := by
    have h := rsY_pos (n := n) hn hq hk hΔ hθ
    have h' : rsY n q k Δ θ * θ ^ 2 = rsY 1 q k Δ 1 * (n : ℝ) ^ 4 := by
      rw [e1]
      field_simp
    have h2 : 0 < rsY 1 q k Δ 1 * (n : ℝ) ^ 4 := by
      rw [← h']
      positivity
    exact pos_of_mul_pos_left h2 (by positivity)
  have e : Real.logb q (rsY n q k Δ θ) =
      Real.logb q (rsY 1 q k Δ 1) + (4 * Real.log n + 2 * Real.log (1 / θ)) / Real.log q := by
    unfold Real.logb
    rw [e1, ma_log_scale hY (by positivity) hθ, Real.log_pow]
    push_cast
    ring
  have h2 := ma_div_log_q hq (y := 4 * Real.log n + 2 * Real.log (1 / θ)) (by linarith)
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have h := ma_le_abs_mul (a := Real.logb q (rsY 1 q k Δ 1)) hU
  have h0 := mul_nonneg (abs_nonneg (Real.logb q (rsY 1 q k Δ 1)))
    (by linarith : 0 ≤ Real.log n + Real.log (1 / θ))
  have hc := ma_ceil_le (a := Real.logb q (rsY n q k Δ θ))
    (b := |Real.logb q (rsY 1 q k Δ 1)| * (Real.log n + Real.log (1 / θ)) +
      8 * (Real.log n + Real.log (1 / θ))) (by rw [e]; linarith) (by linarith)
  have hM := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (rsM q k Δ)) hU
  have hmax : (max ⌈Real.logb q (rsY n q k Δ θ)⌉₊ (5 * rsM q k Δ + 1) : ℕ) ≤
      ⌈Real.logb q (rsY n q k Δ θ)⌉₊ + (5 * rsM q k Δ + 1) := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hmax' : ((max ⌈Real.logb q (rsY n q k Δ θ)⌉₊ (5 * rsM q k Δ + 1) : ℕ) : ℝ) ≤
      (⌈Real.logb q (rsY n q k Δ θ)⌉₊ : ℝ) + (5 * rsM q k Δ + 1) := by exact_mod_cast hmax
  unfold rsL maCY
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-! ## Signs of the constants -/

theorem maCQ_nonneg : 0 ≤ maCQ q k Δ := by unfold maCQ; positivity
theorem maCL_nonneg : 0 ≤ maCL q k := by unfold maCL; positivity
theorem maCY_ge : 20 ≤ maCY q k Δ := by
  unfold maCY
  have := abs_nonneg (Real.logb q (rsY 1 q k Δ 1))
  have := Nat.cast_nonneg (α := ℝ) (rsM q k Δ)
  linarith

/-! ## Seed accuracy -/

theorem ma_rpow_eq_exp (hn : 2 ≤ n) (hθ : 0 < θ) (C : ℝ) :
    (θ / n) ^ C = Real.exp (-(C * (Real.log n + Real.log (1 / θ)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div hθ.ne' hn0.ne', one_div, Real.log_inv]
  congr 1
  ring

/-! ## The accuracies of the ladder -/

theorem ma_log_four : (13 : ℝ) / 10 ≤ Real.log 4 ∧ Real.log 4 ≤ 14 / 10 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith

theorem ma_log_four_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) : Real.log 4 ≤ Real.log (1 / θ) := by
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hθ]
  linarith

theorem ma_log_136_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) : Real.log 136 ≤ 4 * Real.log (1 / θ) := by
  have h : Real.log 136 ≤ Real.log (4 ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  have := ma_log_four_le hθ hθ4
  push_cast at h
  linarith

/-- `log (1/(136 (θ/136)^m / b)) ≤ 5 m log (1/θ)` for `b ≤ 136`. -/
theorem ma_log_ladder (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (m : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 136) :
    Real.log (1 / (136 * (θ / 136) ^ m / b)) ≤ 5 * m * Real.log (1 / θ) := by
  have h1 := ma_log_136_le hθ hθ4
  have hb2 := Real.log_le_log hb hb'
  have hinv : Real.log θ = -Real.log (1 / θ) := by rw [one_div, Real.log_inv, neg_neg]
  have e : Real.log (1 / (136 * (θ / 136) ^ m / b)) =
      m * (Real.log (1 / θ) + Real.log 136) - Real.log 136 + Real.log b := by
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hb.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_div hθ.ne' (by norm_num), hinv]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
  linarith

theorem maK_ge_one (k : ℕ) : 1 ≤ maK k := by
  have : (1 : ℝ) ≤ 2 ^ (k - 3) := one_le_pow₀ (by norm_num)
  unfold maK
  linarith

theorem log_kTheta_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / kTheta 136 θ k) ≤ maK k * Real.log (1 / θ) := by
  have h := ma_log_ladder hθ hθ4 (2 ^ (k - 3)) (b := 2) (by norm_num) (by norm_num)
  unfold kTheta maK
  push_cast at h
  exact h

theorem kTheta_le_self (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : kTheta 136 θ k ≤ θ := by
  have h : (θ / 136) ^ 2 ^ (k - 3) ≤ θ / 136 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold kTheta
  linarith

theorem le_log_kTheta (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / θ) ≤ Real.log (1 / kTheta 136 θ k) :=
  Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (kTheta_pos (by norm_num) hθ k) (kTheta_le_self hθ hθ4 k))

/-- The accuracy of the parallel errors behind one strong 2-design block: `ε₂²/136`, `ε₂ = kEpsTwo 136 θ k`. -/
def maEps1 (θ : ℝ) (k : ℕ) : ℝ := kEpsTwo 136 θ k ^ 2 / 136

theorem maEps1_pos (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : 0 < maEps1 θ k := by
  have := (kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)).1
  unfold maEps1
  positivity

theorem maEps1_lt_one (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : maEps1 θ k < 1 := by
  obtain ⟨h0, h1⟩ := kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)
  unfold maEps1
  nlinarith

/-- One level of the sandwich recursion with `δ = η = maEps1` ends at `kEpsTwo`. -/
theorem maEps1_level (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    maEps1 θ k + 2 * maEps1 θ k + 4 * √(2 * maEps1 θ k) ≤ kEpsTwo 136 θ k := by
  obtain ⟨h0, h1⟩ := kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)
  have hs : √(2 * maEps1 θ k) ≤ kEpsTwo 136 θ k / 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    unfold maEps1
    nlinarith [sq_nonneg (kEpsTwo 136 θ k)]
  have h2 : maEps1 θ k ≤ kEpsTwo 136 θ k / 136 := by
    unfold maEps1
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    nlinarith
  linarith

theorem log_maEps1_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hk : 3 ≤ k) :
    Real.log (1 / maEps1 θ k) ≤ 5 * 2 ^ (k - 1) * Real.log (1 / θ) := by
  have h := ma_log_ladder hθ hθ4 (2 ^ (k - 1)) (b := 1) (by norm_num) (by norm_num)
  have e : maEps1 θ k = 136 * (θ / 136) ^ 2 ^ (k - 1) / 1 := by
    unfold maEps1 kEpsTwo
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ 2 (k - 2), pow_mul]
    ring
  rw [e]
  push_cast at h
  exact h

/-! ## The middle count -/

theorem ma_div_rcSigma_le {E c : ℕ} (hc1 : 1 ≤ c) : (E : ℝ) / rcSigma c ≤ 2 * ((E : ℝ) / c) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hs := rcSigma_pos c
  have hs2 : (c : ℝ) / 2 ≤ rcSigma c := le_max_right _ _
  calc (E : ℝ) / rcSigma c ≤ (E : ℝ) / ((c : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs2
    _ = 2 * ((E : ℝ) / c) := by field_simp

/-- The part of the middle count for the ordinary and `Q` sectors, on every system. -/
theorem rcN0_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E)
    (hθ : 0 < θ) (hx : 1 ≤ Real.log (1 / θ)) :
    (rcN0 n q k E c Δ θ : ℝ) ≤ (4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2) *
      ((E : ℝ) / c * (Real.log n + Real.log (1 / θ))) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hU : 1 ≤ Real.log n + Real.log (1 / θ) := by linarith [ma_log_n_nonneg n]
  have hσ := ma_div_rcSigma_le (E := E) hc1
  have hσ0 : 0 ≤ (E : ℝ) / rcSigma c := div_nonneg (Nat.cast_nonneg _) (rcSigma_pos c).le
  have hmu := (rsMuInv_pos hq k hΔ).le
  have hrT := (randTreeC_pos (k := k) hq hΔ).le
  have hCQ := maCQ_nonneg (q := q) (k := k) (Δ := Δ)
  have hCL := maCL_nonneg (q := q) (k := k)
  have hlQ := log_rsZ0_le_maCQ hq hk hn hΔ hθ hx
  have hlL := arbLam_le_maCL hq (by omega : 1 ≤ k) hn hθ hx
  set W : ℝ := (E : ℝ) / c
  set U : ℝ := Real.log n + Real.log (1 / θ)
  set σ' : ℝ := (E : ℝ) / rcSigma c with hσ'
  have hWU : 1 ≤ W * U := one_le_mul_of_one_le_of_one_le hW hU
  have h1 : (rcNQ n q k E c Δ θ : ℝ) ≤ 4 * rsMuInv q k Δ * maCQ q k Δ * (W * U) + 1 := by
    unfold rcNQ
    refine ma_ceil_le ?_ (by positivity)
    calc 2 * σ' * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ)
        ≤ 2 * σ' * rsMuInv q k Δ * (maCQ q k Δ * U) := mul_le_mul_of_nonneg_left hlQ (by positivity)
      _ ≤ 2 * (2 * W) * rsMuInv q k Δ * (maCQ q k Δ * U) := by gcongr
      _ = 4 * rsMuInv q k Δ * maCQ q k Δ * (W * U) := by ring
  have h2 : (⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊ : ℝ) ≤
      (1 + 2 * randTreeC q k Δ) * maCL q k * (W * U) + 1 := by
    refine ma_ceil_le ?_ (by positivity)
    unfold rcAord
    rw [← hσ']
    calc (1 + randTreeC q k Δ * σ') * arbLam n q k θ
        ≤ (1 + randTreeC q k Δ * σ') * (maCL q k * U) := mul_le_mul_of_nonneg_left hlL (by positivity)
      _ ≤ (W + randTreeC q k Δ * (2 * W)) * (maCL q k * U) := by gcongr
      _ = (1 + 2 * randTreeC q k Δ) * maCL q k * (W * U) := by ring
  have h3 : rcN0 n q k E c Δ θ ≤ rcNQ n q k E c Δ θ + ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊ :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h3' : (rcN0 n q k E c Δ θ : ℝ) ≤ rcNQ n q k E c Δ θ + ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊ := by
    exact_mod_cast h3
  linarith

/-! ## Repetitions -/

/-- Repetitions that amplify a parallel error `θ` to `η`: `⌈2 log (1/η) / log (1/θ)⌉₊`. -/
def maReps (θ η : ℝ) : ℕ := ⌈2 * Real.log (1 / η) / Real.log (1 / θ)⌉₊

/-- `m ≥ maReps θ η` blocks of error `θ ≤ 1/4` have error `(2θ)^m / 2 ≤ η`. -/
theorem maReps_spec {η : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hη : 0 < η) {m : ℕ} (hm : maReps θ η ≤ m) :
    (2 * θ) ^ m / 2 ≤ η := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h1 : 2 * Real.log (1 / η) / Real.log (1 / θ) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hl] at h1
  have h2 : 2 * θ ≤ Real.exp (-(Real.log (1 / θ) / 2)) := by
    refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
    have h3 := ma_log_four_le hθ hθ4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [Real.log_mul (by norm_num) hθ.ne']
    rw [one_div, Real.log_inv] at h3 ⊢
    linarith
  have h5 : (2 * θ) ^ m ≤ η := by
    calc (2 * θ) ^ m ≤ Real.exp (-(Real.log (1 / θ) / 2)) ^ m := pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (m * -(Real.log (1 / θ) / 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log η) := by
          refine Real.exp_le_exp.mpr ?_
          rw [one_div η, Real.log_inv] at h1
          linarith
      _ = η := Real.exp_log hη
  have : 0 ≤ (2 * θ) ^ m := by positivity
  linarith

theorem one_le_maReps {η : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hη : 0 < η) (hη1 : η < 1) : 1 ≤ maReps θ η := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  exact Nat.ceil_pos.mpr (by positivity)

theorem maReps_le {η b : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hb : 0 ≤ b) (h : Real.log (1 / η) ≤ b) :
    (maReps θ η : ℝ) ≤ 2 * b / Real.log (1 / θ) + 1 := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  exact ma_ceil_le (div_le_div_of_nonneg_right (by linarith) hl.le) (by positivity)

/-! ## The total count -/

/-- Gates of an `L` block of the ladder: two parallel times at accuracy `maEps1`. -/
def maTL (k T₂ : ℕ) (θ : ℝ) : ℕ := 2 * (maReps θ (maEps1 θ k) * T₂)

theorem maTL_le (hk : 3 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (T₂ : ℕ) :
    (maTL k T₂ θ : ℝ) ≤ 11 * 2 ^ k * T₂ := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h := maReps_le hθ hθ4 (by positivity) (log_maEps1_le hθ hθ4 hk)
  have e : 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) / Real.log (1 / θ) = (10 : ℝ) * 2 ^ (k - 1) := by
    field_simp
    norm_num
  have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have h2 : (maReps θ (maEps1 θ k) : ℝ) ≤ 11 * 2 ^ (k - 1) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) T₂)
  unfold maTL
  rw [e2]
  push_cast
  linarith

end StrongKDesign

end
