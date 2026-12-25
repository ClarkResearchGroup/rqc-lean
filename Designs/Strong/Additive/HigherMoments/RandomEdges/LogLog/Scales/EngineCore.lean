import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.PotentialStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ChangeOfScale
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ScaleRecursion

/-!
# Decay of the global entropy over all scales

The potentials of the cut levels `2^J c, …, 2 c, c` are run one after another. Each stage uses `potential_step`, each
passage to the next cut level uses `change_of_scale`, and `sum_durations_le` bounds the total time.

## Main results

* `engine_decay_of_weightHyp`: for `DecayData d G` with minimum cut at least `c`, one has `y N ≤ v` for every
  `N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))`. The existence of weights with `WeightHyp` is a
  hypothesis of the theorem.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- **Decay of the global entropy, from the Bell weights.** The hypothesis `h` supplies a waiting time `TB` and weights
that satisfy `WeightHyp`, for every graph that meets the size conditions and every `DecayData` with the constants `d`.
The conclusion: `y N ≤ v` for every `N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))`. Here `c` is a
lower bound on all cuts, `E` is the number of edges, `K ≤ n/4` is a size cut-off of order at least
`1 + log n + log (1/v)`, and `X` bounds `E/c` and `(E/κ) log |classes G κ|` for all `c ≤ κ ≤ E`. The constants `CK` and
`C` depend on `d` only. -/
theorem engine_decay_of_weightHyp (d : DC) (hd : d.Valid)
    (h : ∃ g β b₁ C₁ C₂ CK Cw : ℝ, 0 < g ∧ g < 1 ∧ 1 ≤ b₁ ∧ b₁ < β ∧ 0 < CK ∧ 0 < Cw ∧
        ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J : ℕ} {X : ℝ},
          3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
          c * n ≤ 2 * G.edgeFinset.card → CK * (1 + Real.log n) ≤ K → 4 * K ≤ n → K ≤ 2 ^ J → 2 ^ J < 2 * K →
          (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
            (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
          ∃ (TB : ℕ) (eps : ℕ → ℝ) (epsK : ℝ) (b : ℕ → Fin n → ℝ),
            (TB : ℝ) ≤ Cw * (X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K)) ∧
            (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 ∧ WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) :
    ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Y : DecayData d G) (c K : ℕ) (v X : ℝ),
      3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
      c * n ≤ 2 * G.edgeFinset.card → 0 < v → v ≤ 1 →
      CK * (1 + Real.log n + Real.log (1 / v)) ≤ K → 4 * K ≤ n →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → ∀ N : ℕ,
      C * (X * (1 + Real.log (1 + Real.log n)) +
        (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / v))) ≤ N → Y.y N ≤ v := by
  obtain ⟨g, β, b₁, C₁, C₂, CK₀, Cw, hg, hg1, hb₁, hβ, hCK₀, hCw, hweights⟩ := h
  set mu := min (g / 2) ((1 - √d.lam) / 2) with hmu
  have hmu0 : 0 < mu := lt_min (by linarith) (by have := sqrt_lam_lt hd; linarith)
  obtain ⟨tau, c₃, C₆, htau, hc₃, hc₃1, hC₆, hpot⟩ :=
    potential_step (C₁ := C₁) (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 le_rfl
  obtain ⟨C₅, hC₅, hchange⟩ := change_of_scale (C₁ := C₁) (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 le_rfl
  obtain ⟨C₇, hC₇, hcrude⟩ := DD_le (C₁ := C₁) (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 le_rfl
  have hcI := hd.nonneg.2.2.1
  obtain ⟨Lc, hLc, hq1, hq2, hq3⟩ := exists_Lc (A := C₆) (B := 2 * C₆ + tau * C₅) (C := d.cI + tau * C₇) hC₆
    (by positivity) (by positivity)
  have hu : 0 < Real.log (β / b₁) := Real.log_pos ((one_lt_div (by linarith)).2 hβ)
  set CK₁ := (2 + |Real.log (2 * C₆)|) / Real.log (β / b₁) with hCK₁
  have hCK₁0 : 0 ≤ CK₁ := by positivity
  refine ⟨CK₀ + CK₁ + (d.a + 2), Cw + 2 + 1 / c₃ * (2 * Lc + 5), by positivity, by positivity, ?_⟩
  intro n G _ Y c K v X hn hconn hc hcut hcn hv hv1 hK hKn hX hXe N hN
  -- logarithms
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hell : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hLv : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
  have hs1 : 1 ≤ 1 + Real.log n + Real.log (1 / v) := by linarith
  have hCKs : ∀ x : ℝ, 0 ≤ x → x ≤ CK₀ + CK₁ + (d.a + 2) → x * (1 + Real.log n + Real.log (1 / v)) ≤ K :=
    fun x _ hx => (mul_le_mul_of_nonneg_right hx (by linarith)).trans hK
  have ha0 : (0 : ℝ) ≤ d.a := Nat.cast_nonneg _
  have hK0 : CK₀ * (1 + Real.log n) ≤ K :=
    (mul_le_mul_of_nonneg_left (by linarith) hCK₀.le).trans (hCKs CK₀ hCK₀.le (by linarith))
  have hK1 := hCKs CK₁ hCK₁0 (by linarith)
  have hK2 := hCKs (d.a + 2) (by linarith) (by linarith)
  have hKa : (d.a : ℝ) + 2 ≤ K := (le_mul_of_one_le_right (by linarith) hs1).trans hK2
  have hKa' : d.a + 2 ≤ K := by exact_mod_cast hKa
  have hKl : Real.log n ≤ K := by nlinarith only [hK2, ha0, hell, hLv, mul_nonneg ha0 hell, mul_nonneg ha0 hLv]
  have hLK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  -- the number of scales
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J, K ≤ 2 ^ J ∧ 2 ^ J < 2 * K := by
    refine ⟨Nat.clog 2 K, Nat.le_pow_clog one_lt_two K, ?_⟩
    have h := Nat.pow_pred_clog_lt_self one_lt_two (by omega : 1 < K)
    have h0 := Nat.clog_pos one_lt_two (by omega : 2 ≤ K)
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 K = j + 1 := ⟨Nat.clog 2 K - 1, by omega⟩
    rw [hj] at h ⊢
    rw [pow_succ]
    simp only [Nat.pred_succ] at h
    omega
  have hJ : 1 ≤ J := by
    by_contra h
    have : J = 0 := by omega
    subst this
    omega
  have hJE : 2 ^ J * c ≤ G.edgeFinset.card := by nlinarith only [hJ2, hKn, hcn, hc, Nat.zero_le c]
  have hκE : ∀ l ≤ J, 2 ^ l * c ≤ G.edgeFinset.card := fun l hl =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hl)).trans hJE
  have hκc : ∀ l, c ≤ 2 ^ l * c := fun l => Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨TB, eps, epsK, b, hTB, hEK, hW⟩ := hweights Y hn hconn hc hcut hcn hK0 hKn hJ1 hJ2 hX
  have hn2 : 2 ≤ n := by omega
  have haK : d.a < K := by omega
  have hKn' : K < n := by omega
  have hgeo : Geo d G c K := ⟨hconn, hn2, haK, hKn', hc, hcut⟩
  have hE := hgeo.E_pos
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set e : ℝ := (G.edgeFinset.card : ℝ) / c with he
  have he0 : 0 < e := div_pos hE hc0
  have hX0 : 0 ≤ X := he0.le.trans hXe
  have he1 : 1 ≤ e := by
    rw [he, one_le_div hc0]
    exact_mod_cast (hκc 0).trans (hκE 0 (Nat.zero_le _))
  set r : ℕ → ℝ := fun l => ((classes G (2 ^ l * c)).card : ℝ) with hr
  have hr1 : ∀ l, 1 ≤ r l := fun l => by
    simp only [hr]
    exact_mod_cast hgeo.classes_pos (2 ^ l * c)
  have hr0 : ∀ l, 0 < r l := fun l => one_pos.trans_le (hr1 l)
  set ρ : ℕ → ℝ := fun l => Real.log (r l) with hρ
  have hρ0 : ∀ l, 0 ≤ ρ l := fun l => Real.log_nonneg (hr1 l)
  have hρm : ∀ l, ρ l ≤ ρ (l + 1) := fun l => Real.log_le_log (hr0 l) (by
    simp only [hr]
    exact_mod_cast classes_card_mono (G := G)
      (Nat.mul_le_mul_right c (Nat.pow_le_pow_right two_pos (Nat.le_succ l))))
  have hρJ : ρ J ≤ Real.log n := Real.log_le_log (hr0 J) (by
    simp only [hr]
    exact_mod_cast classes_card_le (G := G) _)
  have hρX : ∀ l ≤ J, e / 2 ^ l * ρ l ≤ X := by
    intro l hl
    have h := hX (2 ^ l * c) (hκc l) (hκE l hl)
    refine le_of_eq_of_le ?_ h
    simp only [hρ, hr, he]
    push_cast
    rw [div_div, mul_comm (c : ℝ)]
  set a : ℕ → ℝ := fun l => c₃ * 2 ^ l / e with ha
  have haeq : ∀ l, a l = c₃ * ((2 ^ l * c : ℕ) : ℝ) / G.edgeFinset.card := by
    intro l
    simp only [ha, he]
    push_cast
    field_simp
  have hapos : ∀ l, 0 < a l := fun l => by simp only [ha]; positivity
  have ha1 : ∀ l ≤ J, a l ≤ 1 := by
    intro l hl
    rw [haeq, div_le_one hE]
    have : ((2 ^ l * c : ℕ) : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE l hl
    exact (mul_le_of_le_one_left (by positivity) hc₃1.le).trans this
  set Lam : ℕ → ℝ := fun l => Lc + ((if l = J then 2 * Real.log n else ρ (l + 1) - ρ l) +
    (if l = 0 then ρ 0 + Real.log (1 / v) else 0)) with hLam
  set s : ℕ → ℕ := fun l => ⌈Lam l / a l⌉₊ with hs
  set W : ℕ → ℕ → ℝ := fun l t => Y.y t + tau * DD Y (2 ^ l * c) K mu t (N - t) with hWdef
  have hstep : ∀ l ≤ J, ∀ t, TB ≤ t → t < N → W l (t + 1) ≤ (1 - a l) * W l t + a l * (C₆ *
      (if 2 ^ l * c = c then (n : ℝ) ^ 2 * (b₁ / β) ^ K else r l)) := by
    intro l hl t ht htN
    have h := hpot Y hW hconn hn2 haK hKn' hc hcut hEK (2 ^ l * c) (hκc l) (hκE l hl) t (N - (t + 1)) ht
    rw [show N - (t + 1) + 1 = N - t by omega] at h
    rw [haeq]
    refine h.trans (le_of_eq ?_)
    simp only [hWdef, hr]
    ring
  -- the durations
  have hsum := sum_durations_le (J := J) (X := X) hc₃ he0 hX0 hell hLc hLv hρ0 hρm hρJ hρX
    (hKl.trans (by exact_mod_cast hJ1))
  have hJK : (J : ℝ) + 1 ≤ 2 * (1 + Real.log K) := by
    have h1 : (2 : ℝ) ^ J ≤ 2 * K := by exact_mod_cast hJ2.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul two_ne_zero (by linarith)] at h2
    have h3 := half_lt_log_two
    have h4 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith only [h2, h3, h4]
  have hNN : TB + ∑ l ∈ range (J + 1), s l ≤ N := by
    have hLL : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith)
    have h1 : ((TB + ∑ l ∈ range (J + 1), s l : ℕ) : ℝ) ≤ N := by
      push_cast
      refine le_trans (add_le_add hTB (hsum.trans (add_le_add hJK le_rfl))) (le_trans ?_ hN)
      have p1 : 0 ≤ X * Real.log (1 + Real.log n) := mul_nonneg hX0 hLL
      have p2 : 0 ≤ e * Real.log K := mul_nonneg he0.le hLK
      have p3 : 0 ≤ e * Real.log (1 / v) := mul_nonneg he0.le hLv
      have q1 : 2 * (1 + Real.log K) ≤ 2 * (e * (1 + Real.log K)) := by
        have := le_mul_of_one_le_left (by linarith : 0 ≤ 1 + Real.log K) he1
        linarith
      have q2 : e * (2 * Lc + 3 + Real.log (1 / v)) + X * (5 * (1 + Real.log (1 + Real.log n))) ≤
          (2 * Lc + 5) * (X * (1 + Real.log (1 + Real.log n)) +
            e * (1 + Real.log K + Real.log (1 / v))) := by
        have r1 := mul_nonneg hLc hX0
        have r2 := mul_nonneg hLc p1
        have r3 := mul_nonneg hLc p2
        have r4 := mul_nonneg hLc p3
        linarith
      have q3 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ 1 / c₃)
      have q4 := mul_nonneg hCw.le p1
      have q5 := mul_nonneg hCw.le p3
      linarith
    exact_mod_cast h1
  have hfin : W 0 N ≤ v := by
    refine scales_induction (r := r) (a := a) (s := s) (C₆ := C₆) (C₅ := tau * C₅)
      (B₀ := C₆ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K)) (M := (d.cI + tau * C₇) * (n : ℝ) ^ 2) hJ hC₆.le (by positivity)
      (mul_nonneg hC₆.le (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)))
      (by positivity) (fun l => (hr0 l).le) ha1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (phi_zero_le hb₁ hβ hC₆ hn1 hv hv1 hK1) hNN
    · intro l hl1 hl t ht htN
      have h := hstep l hl t ht htN
      have hne : 2 ^ l * c ≠ c := by
        have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hl1
        nlinarith only [this, hc]
      rwa [ite_eq_right hne] at h
    · intro t ht htN
      have h := hstep 0 (Nat.zero_le _) t ht htN
      rwa [ite_eq_left (by simp)] at h
    · intro l hl t ht _
      have h := hchange Y hW hconn hn2 haK hKn' hc hcut (2 ^ l * c) (hκc l)
        (by have := hκE (l + 1) hl; rw [pow_succ] at this; linarith) t (N - t) ht
      have e1 : 2 * (2 ^ l * c) = 2 ^ (l + 1) * c := by ring
      rw [e1] at h
      have := mul_le_mul_of_nonneg_left h htau.le
      simp only [hWdef, hr]
      linarith
    · intro t _ _
      have h1 := Y.y_le t
      have h2 := mul_le_mul_of_nonneg_left
        (hcrude Y hW hconn hn2 haK hKn' hc hcut (2 ^ J * c) (hκc J) t (N - t)) htau.le
      have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      have h4 := mul_le_mul_of_nonneg_left h3 hcI
      simp only [hWdef]
      linarith
    · refine (exp_duration_le (hapos J) (by positivity)).trans ?_
      have e1 : Lam J = Lc + 2 * Real.log n := by
        simp only [hLam, ite_true]
        rw [ite_eq_right (by omega), add_zero]
      have e2 : Real.exp (-(Lc + 2 * Real.log n)) = Real.exp (-Lc) / (n : ℝ) ^ 2 := by
        rw [neg_add, Real.exp_add, Real.exp_neg (2 * Real.log n),
          show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
        rfl
      rw [e1, e2]
      calc _ = Real.exp (-Lc) * (d.cI + tau * C₇) := by field_simp
        _ ≤ C₆ := hq3
        _ ≤ _ := le_mul_of_one_le_right hC₆.le (hr1 J)
    · intro l hl1 hl
      refine (exp_duration_le (hapos l) (mul_nonneg (by positivity) (hr0 _).le)).trans ?_
      have e1 : Lam l = Lc + (ρ (l + 1) - ρ l) := by
        simp only [hLam]
        rw [ite_eq_right hl.ne, ite_eq_right (by omega), add_zero]
      have e2 : Real.exp (-(Lc + (ρ (l + 1) - ρ l))) = Real.exp (-Lc) * (r l / r (l + 1)) := by
        rw [neg_add, Real.exp_add, neg_sub, Real.exp_sub, Real.exp_log (hr0 _), Real.exp_log (hr0 _)]
      have h0 := (hr0 (l + 1)).ne'
      rw [e1, e2]
      calc _ = Real.exp (-Lc) * (2 * C₆ + tau * C₅) * r l := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hq1 (hr0 l).le
    · refine (exp_duration_le (hapos 0) (mul_nonneg (by positivity) (hr0 _).le)).trans ?_
      have e1 : Lam 0 = Lc + (ρ 1 + Real.log (1 / v)) := by
        simp only [hLam]
        simp only [ite_true]
        rw [ite_eq_right (by omega), zero_add]
        ring
      have e2 : Real.exp (-(Lc + (ρ 1 + Real.log (1 / v)))) = Real.exp (-Lc) * (v / r 1) := by
        rw [neg_add, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg (ρ 1), Real.exp_log (hr0 _), one_div,
          Real.log_inv, neg_neg, Real.exp_log hv]
        ring
      have h0 := (hr0 1).ne'
      rw [e1, e2]
      calc _ = Real.exp (-Lc) * (2 * C₆ + tau * C₅) * v := by field_simp
        _ ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right hq2 hv.le
        _ = _ := by ring
  have h1 : 0 ≤ tau * DD Y (2 ^ 0 * c) K mu N (N - N) :=
    mul_nonneg htau.le (DD_nonneg hd hE Y _ K hmu0.le N _)
  simp only [hWdef] at hfin
  linarith

end StrongKDesign.ScaleChain
