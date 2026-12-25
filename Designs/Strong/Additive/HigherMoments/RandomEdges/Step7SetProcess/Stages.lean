import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Process

/-!
# Stage potentials

Lemma 6 of `Notes/13_12_single_log_middle_any_graph.tex`, Section 5.2. With `ρ = √λ` and `κ = ρ⁻¹`, the stage
potential with thresholds `lo < hi` and parameters `δ' ≤ δ` is, at a state `(A, Γ, m)`,

  `W = ρ^(lo+1) κ^|A| ∑_{x ∈ A} R_{δ'}(x, u)` if `m ≤ lo`, `∑_{x ∈ A} R_δ(x, u)` if `lo < m ≤ hi`, `0` otherwise.

With `hi_j = 2^j a_max`, `lo_0 = 0`, `lo_{j+1} = hi_j`, `δ_j = (1 − λ)/(4 hi_j)`, `δ'_{j+1} = ρ(1 − ρ)/(4 hi_j)`,
the sum `V_u = ∑_{j ≤ L} W_j` satisfies `V_u ≥ 𝟙[u ∈ A]/E + ω Q V_u` at active states, where `ω = 1 + μ/Es` for a time scale `Es > 0`
with `E ≤ Es |∂A|` (`Es = E` is the original statement).

## Main results

* `W`, `W_nonneg`, `W_step`: one stage.
* `hiS`, `loS`, `dS`, `dS'`, `Vu`, `Vu_nonneg`, `Vu_step`: the sum over stages.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Facts about `ρ = √λ` for `0 < λ < 1`. -/
theorem sqrt_facts {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < Real.sqrt lam ∧ Real.sqrt lam < 1 ∧ Real.sqrt lam * Real.sqrt lam = lam ∧
      lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam ∧ 1 ≤ (Real.sqrt lam)⁻¹ ∧ lam ≤ Real.sqrt lam := by
  have h0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have h1 : Real.sqrt lam < 1 := by
    have := Real.sqrt_lt_sqrt hlam0.le hlam1
    rwa [Real.sqrt_one] at this
  have h2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam0.le
  refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
  · rw [eq_comm, eq_mul_inv_iff_mul_eq₀ h0.ne']; exact h2
  · exact one_le_inv₀ h0 |>.mpr h1.le
  · nlinarith

omit [Fintype V] [DecidableEq V] in
theorem gk_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {r : V → ℝ} (hr : ∀ x, 0 ≤ r x) (A : Finset V) :
    0 ≤ gk κ r A :=
  mul_nonneg (pow_nonneg hκ _) (sum_nonneg fun x _ => hr x)

/-- One stage potential. -/
def W (lam : ℝ) (u : V) (lo hi : ℕ) (d' d : ℝ) (s : State V) : ℝ :=
  if s.2.2 ≤ lo then Real.sqrt lam ^ (lo + 1) * gk (Real.sqrt lam)⁻¹ (res G lam d' u) s.1
  else if s.2.2 ≤ hi then gk 1 (res G lam d u) s.1 else 0

variable {G}

theorem W_lo {lam : ℝ} {u : V} {lo hi : ℕ} {d' d : ℝ} {t : State V} (h : t.2.2 ≤ lo) :
    W G lam u lo hi d' d t = Real.sqrt lam ^ (lo + 1) * gk (Real.sqrt lam)⁻¹ (res G lam d' u) t.1 := by
  simp only [W, h, ite_true]

theorem W_mid {lam : ℝ} {u : V} {lo hi : ℕ} {d' d : ℝ} {t : State V} (h1 : ¬ t.2.2 ≤ lo) (h2 : t.2.2 ≤ hi) :
    W G lam u lo hi d' d t = gk 1 (res G lam d u) t.1 := by
  simp only [W, h1, h2, ite_true, ite_false]

theorem W_hi {lam : ℝ} {u : V} {lo hi : ℕ} {d' d : ℝ} {t : State V} (h1 : ¬ t.2.2 ≤ lo) (h2 : ¬ t.2.2 ≤ hi) :
    W G lam u lo hi d' d t = 0 := by
  simp only [W, h1, h2, ite_false]

theorem W_nonneg {lam : ℝ} (hlam0 : 0 < lam) (hdeg : ∀ x, 1 ≤ deg G x) {u : V} {lo hi : ℕ} {d' d : ℝ}
    (hd' : 0 < d') (hd : 0 < d) (s : State V) : 0 ≤ W G lam u lo hi d' d s := by
  have hρ := Real.sqrt_nonneg lam
  unfold W
  split_ifs
  · exact mul_nonneg (pow_nonneg hρ _)
      (gk_nonneg (inv_nonneg.mpr hρ) (res_nonneg hlam0.le hd' hdeg u) _)
  · exact gk_nonneg zero_le_one (res_nonneg hlam0.le hd hdeg u) _
  · exact le_refl 0

/-- **One stage** (the claim in the proof of Lemma 6 of the note). -/
theorem W_step (hdeg : ∀ x, 1 ≤ deg G x) {lam E mu : ℝ} {L : ℕ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hE : 0 < E) {Es : ℝ} (hEs : 0 < Es) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2) {u : V} {lo hi : ℕ} {d' d : ℝ}
    (hlohi : lo + 1 ≤ hi) (hd' : 0 < d') (hdd : d' ≤ d)
    (hlo : (Real.sqrt lam)⁻¹ * d' * (4 * lo) ≤ 1 - lam * (Real.sqrt lam)⁻¹)
    (hhi : 1 * d * (4 * hi) ≤ 1 - lam * 1)
    {s : State V} (hA1 : 1 ≤ s.1.card) (hAm : s.1.card ≤ s.2.2) (hB : 1 ≤ (bd G s.1).card)
    (hBs : E ≤ Es * (bd G s.1).card) :
    (if u ∈ s.1 ∧ lo < s.2.2 ∧ s.2.2 ≤ hi then 1 else 0) / E
      + (1 + mu / Es) * Q G lam E L (W G lam u lo hi d' d) s ≤ W G lam u lo hi d' d s := by
  obtain ⟨hρ0, hρ1, hρρ, hlk, hκ1, hlρ⟩ := sqrt_facts hlam0 hlam1
  set ρ := Real.sqrt lam with hρdef
  set κ := ρ⁻¹ with hκdef
  have hd : 0 < d := lt_of_lt_of_le hd' hdd
  have hom : 0 ≤ 1 + mu / Es := by have := div_nonneg hmu0 hEs.le; linarith
  have hWnn := W_nonneg (G := G) hlam0 hdeg (u := u) (lo := lo) (hi := hi) hd' hd
  have hr' := res_nonneg (G := G) hlam0.le hd' hdeg u
  have hr := res_nonneg (G := G) hlam0.le hd hdeg u
  have hplus2 : (plus s (u, u)).2.2 = max s.2.2 (s.1.card + 1) := rfl
  by_cases hm : s.2.2 ≤ lo
  · -- stage below: the potential grows like `κ^|A|`
    set c := ρ ^ (lo + 1) with hc
    set g := gk κ (res G lam d' u) with hg
    have hc0 : 0 ≤ c := pow_nonneg hρ0.le _
    have hg0 : ∀ A, 0 ≤ g A := gk_nonneg (by positivity) hr'
    have hWs : W G lam u lo hi d' d s = c * g s.1 := W_lo hm
    have hQ : Q G lam E L (W G lam u lo hi d' d) s ≤ c * Qe G lam E g s.1 := by
      refine Q_le_Qe hlam0.le hE hWs (fun p _ => ?_) (fun p hp => ?_)
      · refine ind_mul_le (mul_nonneg hc0 (hg0 _)) (fun _ _ => le_of_eq ?_)
        exact ite_eq_left hm
      · refine ind_mul_le (mul_nonneg hc0 (hg0 _)) (fun _ _ => ?_)
        have hy := (mem_bd.mp hp).2.1
        by_cases hm' : max s.2.2 (s.1.card + 1) ≤ lo
        · exact le_of_eq (W_lo (t := plus s p) hm')
        · have hcard : s.1.card = lo := by
            have : ¬ (s.1.card + 1 ≤ lo) := fun h => hm' (max_le hm h)
            omega
          have hm'' : max s.2.2 (s.1.card + 1) ≤ hi := max_le (by omega) (by omega)
          have e : W G lam u lo hi d' d (plus s p) = gk 1 (res G lam d u) (insert p.2 s.1) :=
            W_mid (t := plus s p) hm' hm''
          rw [e, hg, gk, gk, card_insert_of_notMem hy, hcard, one_pow, one_mul, hc, ← mul_assoc,
            ← mul_pow, hκdef, mul_inv_cancel₀ hρ0.ne', one_pow, one_mul]
          exact sum_le_sum fun x _ => res_anti hlam0.le hd' hdd hdeg u x
    have hos := onestep (G := G) (S := lo) (u := u) hlam0.le hκ1 (by rw [hlk]; exact hρ1.le) hd' hlo hmu0
      (by rw [hlk]; exact hmu) hE hEs hA1 (hAm.trans hm) hB hBs hr' (helm_res hlam0.le hd' hdeg u)
    have hI : (0 : ℝ) ≤ (if u ∈ s.1 then 1 else 0) / E := div_nonneg (by split_ifs <;> norm_num) hE.le
    have hind : (if u ∈ s.1 ∧ lo < s.2.2 ∧ s.2.2 ≤ hi then (1 : ℝ) else 0) = 0 :=
      ite_eq_right fun h => absurd hm (not_le.mpr h.2.1)
    rw [hind, zero_div, zero_add, hWs]
    have h1 := mul_le_mul_of_nonneg_left hQ hom
    have h2 : (1 + mu / Es) * Qe G lam E g s.1 ≤ g s.1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    nlinarith
  · by_cases hm2 : s.2.2 ≤ hi
    · -- the current stage
      set g := gk 1 (res G lam d u) with hg
      have hg0 : ∀ A, 0 ≤ g A := gk_nonneg zero_le_one hr
      have hWs : W G lam u lo hi d' d s = 1 * g s.1 := by
        rw [one_mul]; exact W_mid hm hm2
      have hQ : Q G lam E L (W G lam u lo hi d' d) s ≤ 1 * Qe G lam E g s.1 := by
        refine Q_le_Qe hlam0.le hE hWs (fun p _ => ?_) (fun p _ => ?_)
        · refine ind_mul_le (mul_nonneg zero_le_one (hg0 _)) (fun _ _ => le_of_eq ?_)
          rw [one_mul]; exact W_mid (t := minus s p) hm hm2
        · refine ind_mul_le (mul_nonneg zero_le_one (hg0 _)) (fun _ _ => ?_)
          have hm' : ¬ max s.2.2 (s.1.card + 1) ≤ lo := fun h => hm ((le_max_left _ _).trans h)
          rw [one_mul]
          by_cases hm3 : max s.2.2 (s.1.card + 1) ≤ hi
          · exact le_of_eq (W_mid (t := plus s p) hm' hm3)
          · rw [W_hi (t := plus s p) hm' hm3]; exact hg0 _
      have hos := onestep (G := G) (S := hi) (u := u) hlam0.le le_rfl (by linarith) hd hhi hmu0
        (by linarith) hE hEs hA1 (hAm.trans hm2) hB hBs hr (helm_res hlam0.le hd hdeg u)
      have hind : (if u ∈ s.1 ∧ lo < s.2.2 ∧ s.2.2 ≤ hi then (1 : ℝ) else 0)
          = if u ∈ s.1 then 1 else 0 := by
        by_cases hu : u ∈ s.1
        · rw [ite_eq_left ⟨hu, lt_of_not_ge hm, hm2⟩, ite_eq_left hu]
        · rw [ite_eq_right (fun h => hu h.1), ite_eq_right hu]
      rw [hind, hWs]
      have h1 := mul_le_mul_of_nonneg_left hQ hom
      rw [one_mul] at h1 ⊢
      linarith
    · -- stages above: the potential vanishes
      have hW0 : ∀ t : State V, ¬ t.2.2 ≤ hi → W G lam u lo hi d' d t = 0 := fun t ht =>
        W_hi (fun h => ht (h.trans (by omega))) ht
      have hQ : Q G lam E L (W G lam u lo hi d' d) s ≤ 0 * Qe G lam E (fun _ => 0) s.1 := by
        refine Q_le_Qe hlam0.le hE (by rw [hW0 s hm2, zero_mul]) (fun p _ => ?_) (fun p _ => ?_)
        · rw [hW0 (minus s p) hm2, mul_zero, zero_mul]
        · rw [hW0 (plus s p) (fun h => hm2 ((le_max_left _ _).trans h)), mul_zero, zero_mul]
      rw [zero_mul] at hQ
      have hind : (if u ∈ s.1 ∧ lo < s.2.2 ∧ s.2.2 ≤ hi then (1 : ℝ) else 0) = 0 :=
        ite_eq_right fun h => hm2 h.2.2
      rw [hind, zero_div, zero_add, hW0 s hm2]
      exact mul_nonpos_of_nonneg_of_nonpos hom hQ

/-! ## The sum over stages -/

/-- Upper threshold of stage `j`: `2^j a_max`. -/
def hiS (amax j : ℕ) : ℕ := 2 ^ j * amax

/-- Lower threshold of stage `j`: `0` for `j = 0`, `2^(j-1) a_max` otherwise. -/
def loS (amax : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ j * amax

/-- `δ_j = (1 − λ)/(4 hi_j)`. -/
def dS (lam : ℝ) (amax j : ℕ) : ℝ := (1 - lam) / (4 * (hiS amax j : ℝ))

/-- `δ'_0 = δ_0`, `δ'_{j+1} = ρ(1 − ρ)/(4 hi_j)`. -/
def dS' (lam : ℝ) (amax : ℕ) : ℕ → ℝ
  | 0 => dS lam amax 0
  | j + 1 => Real.sqrt lam * (1 - Real.sqrt lam) / (4 * (hiS amax j : ℝ))

theorem hiS_pos {amax : ℕ} (ha : 1 ≤ amax) (j : ℕ) : 1 ≤ hiS amax j :=
  le_trans ha (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))

/-- The parameters of each stage satisfy the hypotheses of `W_step`. -/
theorem stage_params {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {amax : ℕ} (ha : 1 ≤ amax) (j : ℕ) :
    loS amax j + 1 ≤ hiS amax j ∧ 0 < dS' lam amax j ∧ dS' lam amax j ≤ dS lam amax j ∧
      (Real.sqrt lam)⁻¹ * dS' lam amax j * (4 * loS amax j) ≤ 1 - lam * (Real.sqrt lam)⁻¹ ∧
      1 * dS lam amax j * (4 * hiS amax j) ≤ 1 - lam * 1 := by
  obtain ⟨hρ0, hρ1, hρρ, hlk, hκ1, hlρ⟩ := sqrt_facts hlam0 hlam1
  have hpos : ∀ j, (0 : ℝ) < hiS amax j := fun j => by exact_mod_cast hiS_pos ha j
  have hdS : ∀ j, 1 * dS lam amax j * (4 * hiS amax j) = 1 - lam * 1 := fun j => by
    have := hpos j; unfold dS; field_simp
  have hdSpos : ∀ j, 0 < dS lam amax j := fun j => div_pos (by linarith) (by linarith [hpos j])
  cases j with
  | zero =>
    refine ⟨by simp [loS, hiS]; omega, hdSpos 0, le_rfl, ?_, (hdS 0).le⟩
    simp only [loS, Nat.cast_zero, mul_zero]
    rw [hlk]; linarith
  | succ j =>
    have hh : (hiS amax (j + 1) : ℝ) = 2 * hiS amax j := by
      unfold hiS; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, (hdS _).le⟩
    · have := hiS_pos ha j
      simp only [loS, hiS] at this ⊢
      rw [pow_succ]; nlinarith
    · exact div_pos (mul_pos hρ0 (by linarith)) (by linarith [hpos j])
    · unfold dS' dS
      rw [hh, div_le_div_iff₀ (by linarith [hpos j]) (by linarith [hpos j])]
      have : Real.sqrt lam * (1 - Real.sqrt lam) * 2 ≤ 1 - lam := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by linarith [hpos j] : (0 : ℝ) ≤ 4 * hiS amax j)
      nlinarith
    · have hlo : (loS amax (j + 1) : ℝ) = hiS amax j := by simp [loS, hiS]
      unfold dS'
      rw [hlo, hlk]
      have := hpos j
      field_simp
      linarith

variable (G) in
/-- The stage-sum potential `V_u = ∑_{j ≤ L} W_j`. -/
def Vu (lam : ℝ) (L amax : ℕ) (u : V) : State V → ℝ :=
  ∑ j ∈ range (L + 1), W G lam u (loS amax j) (hiS amax j) (dS' lam amax j) (dS lam amax j)

theorem Vu_nonneg (hdeg : ∀ x, 1 ≤ deg G x) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {L amax : ℕ}
    (ha : 1 ≤ amax) (u : V) (s : State V) : 0 ≤ Vu G lam L amax u s := by
  rw [Vu, Finset.sum_apply]
  refine sum_nonneg fun j _ => ?_
  obtain ⟨-, hd', hdd, -, -⟩ := stage_params hlam0 hlam1 ha j
  exact W_nonneg hlam0 hdeg hd' (lt_of_lt_of_le hd' hdd) s

/-- Every state with `1 ≤ m < L` is in some stage `j ≤ L`. -/
theorem exists_stage {amax L m : ℕ} (ha : 1 ≤ amax) (hm1 : 1 ≤ m) (hmL : m < L) :
    ∃ j ∈ range (L + 1), loS amax j < m ∧ m ≤ hiS amax j := by
  have hex : ∃ j, m ≤ hiS amax j := ⟨L, by
    unfold hiS
    have := Nat.lt_two_pow_self (n := L)
    nlinarith⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have : Nat.find hex ≤ L := Nat.find_min' hex (by
      unfold hiS
      have := Nat.lt_two_pow_self (n := L)
      nlinarith)
    exact mem_range.mpr (by omega)
  · rcases h : Nat.find hex with _ | k
    · simp [loS]; omega
    · have := Nat.find_min hex (show k < Nat.find hex by omega)
      simp only [loS]
      unfold hiS at this
      omega

/-- **Lemma 6 of the note**: `V_u ≥ 𝟙[u ∈ A]/E + ω Q V_u` at active states, where `ω = 1 + μ/Es` for a time scale `Es > 0`
with `E ≤ Es |∂A|` (`Es = E` is the original statement). -/
theorem Vu_step (hdeg : ∀ x, 1 ≤ deg G x) {lam E mu : ℝ} {L amax : ℕ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hE : 0 < E) {Es : ℝ} (hEs : 0 < Es) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2) (ha : 1 ≤ amax) (u : V)
    {s : State V} (hA1 : 1 ≤ s.1.card) (hAm : s.1.card ≤ s.2.2) (hmL : s.2.2 < L)
    (hB : 1 ≤ (bd G s.1).card) (hBs : E ≤ Es * (bd G s.1).card) :
    (if u ∈ s.1 then 1 else 0) / E + (1 + mu / Es) * Q G lam E L (Vu G lam L amax u) s
      ≤ Vu G lam L amax u s := by
  rw [Vu, map_sum, Finset.sum_apply, Finset.sum_apply, mul_sum]
  have hstep : ∀ j ∈ range (L + 1),
      (if u ∈ s.1 ∧ loS amax j < s.2.2 ∧ s.2.2 ≤ hiS amax j then 1 else 0) / E
        + (1 + mu / Es) * Q G lam E L (W G lam u (loS amax j) (hiS amax j) (dS' lam amax j) (dS lam amax j)) s
        ≤ W G lam u (loS amax j) (hiS amax j) (dS' lam amax j) (dS lam amax j) s := by
    intro j _
    obtain ⟨h1, h2, h3, h4, h5⟩ := stage_params hlam0 hlam1 ha j
    exact W_step hdeg hlam0 hlam1 hE hEs hmu0 hmu h1 h2 h3 h4 h5 hA1 hAm hB hBs
  have hsum := sum_le_sum hstep
  rw [sum_add_distrib] at hsum
  obtain ⟨j0, hj0, hlo, hhi⟩ := exists_stage ha (hA1.trans hAm) hmL
  have hI : (if u ∈ s.1 then (1 : ℝ) else 0) / E ≤
      ∑ j ∈ range (L + 1), (if u ∈ s.1 ∧ loS amax j < s.2.2 ∧ s.2.2 ≤ hiS amax j then (1 : ℝ) else 0) / E := by
    have hj : (if u ∈ s.1 then (1 : ℝ) else 0) / E =
        (if u ∈ s.1 ∧ loS amax j0 < s.2.2 ∧ s.2.2 ≤ hiS amax j0 then (1 : ℝ) else 0) / E := by
      by_cases hu : u ∈ s.1
      · rw [ite_eq_left hu, ite_eq_left ⟨hu, hlo, hhi⟩]
      · rw [ite_eq_right hu, ite_eq_right (fun h => hu h.1)]
    rw [hj]
    exact single_le_sum (f := fun j => (if u ∈ s.1 ∧ loS amax j < s.2.2 ∧ s.2.2 ≤ hiS amax j
      then (1 : ℝ) else 0) / E) (fun j _ => div_nonneg (by split_ifs <;> norm_num) hE.le) hj0
  linarith

end StrongKDesign.SetChain
