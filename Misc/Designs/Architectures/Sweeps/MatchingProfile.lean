import Misc.Designs.Architectures.Sweeps.MatchingProfileStatement
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.MeasurableError.Proof
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Model.TwoCopies
import Designs.Graphs.TiledSweeps
import Designs.Operational.Strong
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongKDesign.Middle.SweepMiddle
import Misc.Designs.StrongKDesign.SweepStatement

/-!
# Two copies on any connected graph: proofs for the matching profile

The proofs of `Misc/Designs/Architectures/Sweeps/MatchingProfileStatement.lean`. The voter model carries the potential
`exp (−F(|V|)/10)`, where `F(i) = ∑_{j ≤ i} h(min (j, n + 1 − j))` and `h` is the smoothed profile
`h(t) = max (h₀(t), (5/8) h(t − 1))`, `h₀(t) = 1 / f_G(⌈t/2⌉)`. At a gate whose endpoints disagree the potential
times `exp (h(s)/40)`, `s = min (|V|, n − |V|)`, does not increase in expectation, and every window started without
consensus collects at least `1` in `∑ h(s)`.

## Main results

* **`profileVoter`**, **`matchingProfileK2`**, **`matchingProfileSweepK`**.
* **`profileWHalf`**, **`profileWLog`**.
* `rowExpanderW`: `W_G ≤ (2∆ − 1)(1 + log n) / h` on a graph with edge expansion `≥ h`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.Coins

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ## Crossing matchings and the profile -/

theorem card_le_crossMatch {A : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : IsCrossMatching G A M) :
    M.card ≤ crossMatch G A :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem exists_crossMatching (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∃ M, IsCrossMatching G A M ∧ M.card = crossMatch G A := by
  have hne : (Finset.univ.filter fun M => IsCrossMatching G A M).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [IsCrossMatching]⟩⟩
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨M, (Finset.mem_filter.1 hM).2, h.symm⟩

theorem crossMatch_le_side (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    crossMatch G A ≤ min A.card (n - A.card) := by
  obtain ⟨M, hM, h⟩ := exists_crossMatching G A
  rw [← h]
  refine le_min ?_ ?_
  · refine Finset.card_le_card_of_injOn Prod.fst (fun m hm => (hM.1 m hm).1) fun a ha b hb hab => ?_
    exact hM.2 a ha b hb (Or.inl hab)
  · have hc : n - A.card = Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [hc]
    refine Finset.card_le_card_of_injOn Prod.snd
      (fun m hm => Finset.mem_coe.2 (Finset.mem_compl.2 (hM.1 m hm).2.1)) fun a ha b hb hab => ?_
    exact hM.2 a ha b hb (Or.inr hab)

theorem one_le_crossMatch (hG : G.Connected) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    1 ≤ crossMatch G A := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact hA' (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑A) hx hy
  have h : IsCrossMatching G A {(d.fst, d.snd)} := by
    refine ⟨fun m hm => ?_, fun m hm m' hm' _ => ?_⟩
    · rw [Finset.mem_singleton] at hm
      subst hm
      exact ⟨hd1, hd2, d.adj⟩
    · rw [Finset.mem_singleton] at hm hm'
      rw [hm, hm']
  simpa using card_le_crossMatch h

theorem matchProfile_le {s : ℕ} {A : Finset (Fin n)} (h1 : s ≤ A.card) (h2 : s ≤ n - A.card) :
    matchProfile G s ≤ crossMatch G A :=
  Nat.sInf_le ⟨A, h1, h2, rfl⟩

theorem profileSet_nonempty (G : SimpleGraph (Fin n)) {s : ℕ} (hs : s ≤ n / 2) :
    {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ crossMatch G A = m}.Nonempty := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨_, A, hA.ge, by omega, rfl⟩

theorem le_matchProfile {s : ℕ} (hs : s ≤ n / 2) {c : ℝ}
    (h : ∀ A : Finset (Fin n), s ≤ A.card → s ≤ n - A.card → c ≤ crossMatch G A) : c ≤ matchProfile G s := by
  obtain ⟨A, h1, h2, h3⟩ := Nat.sInf_mem (profileSet_nonempty G hs)
  unfold matchProfile
  rw [← h3]
  exact h A h1 h2

theorem one_le_matchProfile (hG : G.Connected) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n / 2) : 1 ≤ matchProfile G s := by
  have h : (1 : ℝ) ≤ matchProfile G s := by
    refine le_matchProfile hs fun A h1 h2 => ?_
    have h3 : A ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at h2
      omega
    exact_mod_cast one_le_crossMatch hG (Finset.card_pos.1 (by omega)) h3
  exact_mod_cast h

theorem matchProfile_mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n / 2) : matchProfile G s ≤ matchProfile G t := by
  obtain ⟨A, h1, h2, h3⟩ := Nat.sInf_mem (profileSet_nonempty G ht)
  refine le_trans (matchProfile_le (G := G) (A := A) (hst.trans h1) (hst.trans h2)) (le_of_eq h3)

theorem matchProfile_of_gt {s : ℕ} (hs : n / 2 < s) : matchProfile G s = 0 := by
  have h : {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ crossMatch G A = m} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m ⟨A, h1, h2, _⟩ => ?_
    omega
  unfold matchProfile
  rw [h, Nat.sInf_empty]

/-! ## The smoothed profile -/

/-- `h₀(t) = 1 / f_G(⌈t/2⌉)`. -/
def profH0 (G : SimpleGraph (Fin n)) (t : ℕ) : ℝ := 1 / (matchProfile G ((t + 1) / 2) : ℝ)

/-- `h(t) = max (h₀(t), (5/8) h(t − 1))`, `h(0) = 0`. -/
def profH (G : SimpleGraph (Fin n)) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (profH0 G (t + 1)) (5 / 8 * profH G t)

theorem profH0_nonneg (G : SimpleGraph (Fin n)) (t : ℕ) : 0 ≤ profH0 G t := by
  unfold profH0; positivity

theorem profH_nonneg (G : SimpleGraph (Fin n)) : ∀ t, 0 ≤ profH G t
  | 0 => le_rfl
  | _ + 1 => (profH0_nonneg G _).trans (le_max_left _ _)

theorem profH0_le_one (G : SimpleGraph (Fin n)) (t : ℕ) : profH0 G t ≤ 1 := by
  unfold profH0
  rcases Nat.eq_zero_or_pos (matchProfile G ((t + 1) / 2)) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast h

theorem profH_le_one (G : SimpleGraph (Fin n)) : ∀ t, profH G t ≤ 1
  | 0 => zero_le_one
  | t + 1 => max_le (profH0_le_one G _) (by linarith [profH_le_one G t])

theorem profH0_anti (hG : G.Connected) {t : ℕ} (ht : 1 ≤ t) : profH0 G (t + 1) ≤ profH0 G t := by
  unfold profH0
  by_cases h : (t + 1 + 1) / 2 ≤ n / 2
  · have h1 := one_le_matchProfile hG (s := (t + 1) / 2) (by omega) (by omega)
    refine one_div_le_one_div_of_le (by exact_mod_cast h1) ?_
    exact_mod_cast matchProfile_mono (by omega) h
  · rw [matchProfile_of_gt (by omega)]
    simp

theorem profH_anti_succ (hG : G.Connected) {t : ℕ} (ht : 1 ≤ t) : profH G (t + 1) ≤ profH G t := by
  refine max_le ((profH0_anti hG ht).trans ?_) (by linarith [profH_nonneg G t])
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  exact le_max_left _ _

theorem profH_anti (hG : G.Connected) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) : profH G t ≤ profH G s := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (profH_anti_succ hG (hs.trans ht)).trans ih

theorem profH_ratio (G : SimpleGraph (Fin n)) (t : ℕ) : 5 / 8 * profH G t ≤ profH G (t + 1) := le_max_right _ _

/-! ## The potential -/

/-- `F(i) = ∑_{j = 1}^{i} h(min (j, n + 1 − j))`. -/
def profF (G : SimpleGraph (Fin n)) (i : ℕ) : ℝ := ∑ j ∈ range i, profH G (min (j + 1) (n - j))

theorem profF_succ (G : SimpleGraph (Fin n)) (i : ℕ) :
    profF G (i + 1) = profF G i + profH G (min (i + 1) (n - i)) := Finset.sum_range_succ _ _

theorem profF_nonneg (G : SimpleGraph (Fin n)) (i : ℕ) : 0 ≤ profF G i :=
  Finset.sum_nonneg fun _ _ => profH_nonneg G _

theorem profF_mono (G : SimpleGraph (Fin n)) {i j : ℕ} (h : i ≤ j) : profF G i ≤ profF G j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => profH_nonneg G _

theorem sum_profH_le (G : SimpleGraph (Fin n)) (T : ℕ) :
    ∑ t ∈ Icc 1 T, profH G t ≤ 8 / 3 * ∑ t ∈ Icc 1 T, profH0 G t := by
  have key : ∀ T, ∑ t ∈ Icc 1 T, profH G t ≤
      ∑ t ∈ Icc 1 T, profH0 G t + 5 / 8 * ∑ t ∈ Icc 1 T, profH G t - 5 / 8 * profH G T := by
    intro T
    induction T with
    | zero => simp [profH]
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have h : profH G (T + 1) ≤ profH0 G (T + 1) + 5 / 8 * profH G T :=
        max_le (by linarith [profH_nonneg G T]) (by linarith [profH0_nonneg G (T + 1)])
      linarith
  linarith [key T, profH_nonneg G T]

theorem sum_comp_le_two {ι : Type*} (s : Finset ι) (t : Finset ℕ) (m : ι → ℕ) (f : ℕ → ℝ) (hf : ∀ b, 0 ≤ f b)
    (hm : ∀ a ∈ s, m a ∈ t) (hc : ∀ b ∈ t, (s.filter fun a => m a = b).card ≤ 2) :
    ∑ a ∈ s, f (m a) ≤ 2 * ∑ b ∈ t, f b := by
  rw [← Finset.sum_fiberwise_of_maps_to' hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc b hb) (hf b)

theorem profF_top_le (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : profF G n ≤ 32 / 3 * profileW G := by
  have h1 : profF G n ≤ 2 * ∑ t ∈ Icc 1 ((n + 1) / 2), profH G t := by
    refine sum_comp_le_two (range n) _ (fun j => min (j + 1) (n - j)) _ (profH_nonneg G) (fun a ha => ?_)
      fun b _ => ?_
    · rw [Finset.mem_range] at ha
      rw [Finset.mem_Icc]
      omega
    · refine le_trans (Finset.card_le_card (t := {b - 1, n - b}) fun a ha => ?_) Finset.card_le_two
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
  have h2 : ∑ t ∈ Icc 1 ((n + 1) / 2), profH0 G t ≤ 2 * profileW G := by
    refine sum_comp_le_two (Icc 1 ((n + 1) / 2)) (Icc 1 (n / 2)) (fun t => (t + 1) / 2)
      (fun s => 1 / (matchProfile G s : ℝ)) (fun _ => by positivity) (fun a ha => ?_) fun b _ => ?_
    · rw [Finset.mem_Icc] at ha ⊢
      omega
    · refine le_trans (Finset.card_le_card (t := {2 * b - 1, 2 * b}) fun a ha => ?_) Finset.card_le_two
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
  linarith [sum_profH_le G ((n + 1) / 2)]

/-! ## One gate -/

/-- The smaller side of the cut `V`. -/
def side (V : Finset (Fin n)) : ℕ := min V.card (n - V.card)

/-- What a gate collects: `h(s)` if its endpoints disagree, else `0`. -/
def gain (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (e : Edge n) : ℝ :=
  if IsConflict V e then profH G (side V) else 0

theorem gain_nonneg (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (e : Edge n) : 0 ≤ gain G V e := by
  unfold gain
  split_ifs
  exacts [profH_nonneg G _, le_rfl]

theorem card_step {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    (step V e true).card = V.card + 1 ∧ (step V e false).card + 1 = V.card := by
  rw [step_true h, step_false h]
  have hne := e.2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1), Finset.card_insert_of_notMem h2,
      Finset.erase_eq_of_notMem (s := V.erase e.1.1) (fun h => h2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one h1]
    exact ⟨rfl, rfl⟩
  · rw [Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h2),
      Finset.card_insert_of_notMem h1, Finset.erase_eq_of_notMem h1, Finset.card_erase_add_one h2]
    exact ⟨rfl, rfl⟩

/-- The scalar estimate: an up step of size `a ≥ (5/8) H` with probability `p ≥ 4/5` against a down step of size
`b ≤ H`. -/
theorem scalar_step {p H a b : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H) (hH1 : H ≤ 1) (ha : 5 / 8 * H ≤ a)
    (hb : b ≤ H) : p * Real.exp (H / 40 - a / 10) + (1 - p) * Real.exp (H / 40 + b / 10) ≤ 1 := by
  set u : ℝ := -(3 * H / 80) with hu
  set v : ℝ := H / 8 with hv
  have hu1 : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hv1 : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have h2 : Real.exp v ≤ 1 + v + v ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hv1)).2]
  have h3 : Real.exp (H / 40 - a / 10) ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (H / 40 + b / 10) ≤ Real.exp v := Real.exp_le_exp.2 (by linarith)
  have huv : Real.exp u ≤ Real.exp v := Real.exp_le_exp.2 (by linarith)
  have h5 : p * Real.exp u + (1 - p) * Real.exp v ≤ 4 / 5 * Real.exp u + 1 / 5 * Real.exp v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 huv)]
  have h6 : 4 / 5 * (1 + u + u ^ 2) + 1 / 5 * (1 + v + v ^ 2) ≤ 1 := by
    rw [hu, hv]; nlinarith
  have h7 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ p)
  have h8 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - p)
  linarith

/-- The potential `exp (−F(|V|)/10)`. -/
def pot (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) : ℝ := Real.exp (-(profF G V.card) / 10)

theorem four_fifths_le_coefP {q : ℕ} (hq : 2 ≤ q) : 4 / 5 ≤ coefP q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefP
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem pot_step (hG : G.Connected) {q : ℕ} (hq : 2 ≤ q) (V : Finset (Fin n)) (e : Edge n) :
    coefP q * (Real.exp (gain G V e / 40) * pot G (step V e true)) +
      (1 - coefP q) * (Real.exp (gain G V e / 40) * pot G (step V e false)) ≤ pot G V := by
  by_cases h : IsConflict V e
  · obtain ⟨hup, hdn⟩ := card_step h
    have hV1 : 1 ≤ V.card := by omega
    have hVn : V.card + 1 ≤ n := by
      have := Finset.card_le_univ (step V e true)
      rw [Fintype.card_fin] at this
      omega
    set i := V.card with hi
    set s := side V with hs
    have hs' : s = min i (n - i) := rfl
    have hs1 : 1 ≤ s := by omega
    have hF1 : profF G (step V e true).card = profF G i + profH G (min (i + 1) (n - i)) := by
      rw [hup, profF_succ]
    have hF2 : profF G i = profF G (step V e false).card + profH G (min i (n - (i - 1))) := by
      have h1 : i = (step V e false).card + 1 := hdn.symm
      conv_lhs => rw [h1, profF_succ]
      congr 3
      omega
    have hrange : ∀ t, t = s ∨ t = s + 1 → 5 / 8 * profH G s ≤ profH G t ∧ profH G t ≤ profH G s := by
      rintro t (rfl | rfl)
      · exact ⟨by linarith [profH_nonneg G s], le_rfl⟩
      · exact ⟨profH_ratio G s, profH_anti_succ hG hs1⟩
    have ha := (hrange (min (i + 1) (n - i)) (by omega)).1
    have hb := (hrange (min i (n - (i - 1))) (by omega)).2
    have key := scalar_step (four_fifths_le_coefP hq) (coefP_le_one q) (profH_nonneg G s) (profH_le_one G s) ha hb
    have hg : gain G V e = profH G s := by rw [gain, ite_eq_left h]
    have e1 : Real.exp (gain G V e / 40) * pot G (step V e true) =
        pot G V * Real.exp (profH G s / 40 - profH G (min (i + 1) (n - i)) / 10) := by
      unfold pot
      rw [← Real.exp_add, ← Real.exp_add, hg, hF1, ← hi]
      ring_nf
    have e2 : Real.exp (gain G V e / 40) * pot G (step V e false) =
        pot G V * Real.exp (profH G s / 40 + profH G (min i (n - (i - 1))) / 10) := by
      unfold pot
      rw [← Real.exp_add, ← Real.exp_add, hg, ← hi, hF2]
      ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left key (Real.exp_pos (-(profF G V.card) / 10)).le
    unfold pot
    rw [← hi] at this ⊢
    linarith
  · rw [step_of_not_conflict h, step_of_not_conflict h, gain, ite_eq_right h, zero_div, Real.exp_zero, one_mul]
    linarith

/-! ## Gate lists -/

/-- The sum of the gains along the run of `B` from `V` with coins `ω`. -/
def total (G : SimpleGraph (Fin n)) : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℝ
  | [], _, _ => 0
  | e :: B, V, ω => gain G V e + total G B (step V e (ω 0)) (fun i => ω (i + 1))

theorem total_nonneg (G : SimpleGraph (Fin n)) (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    0 ≤ total G B V ω := by
  induction B generalizing V ω with
  | nil => exact le_rfl
  | cons e B ih => exact add_nonneg (gain_nonneg G V e) (ih _ _)

theorem total_append (G : SimpleGraph (Fin n)) (B B' : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    total G (B ++ B') V ω = total G B V ω + total G B' (Coins.run B V ω) (fun i => ω (B.length + i)) := by
  induction B generalizing V ω with
  | nil => simp [total]
  | cons e B ih =>
    simp only [List.cons_append, total, run_cons, ih, List.length_cons, add_assoc]
    congr 3
    funext i
    congr 1
    omega

/-- The supermartingale bound: `E[F] ≤ K pot(V)` if `F ≤ K exp (total/40) pot` on every run. -/
theorem ex_le_pot (hG : G.Connected) {q : ℕ} (hq : 2 ≤ q) (F : Finset (Fin n) → ℝ) (B : List (Edge n))
    (V : Finset (Fin n)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ ω, F (Coins.run B V ω) ≤ K * (Real.exp (total G B V ω / 40) * pot G (Coins.run B V ω))) :
    ex q B V F ≤ K * pot G V := by
  induction B generalizing V K with
  | nil => simpa [total] using h fun _ => true
  | cons e B ih =>
    have hb : ∀ b, ex q B (step V e b) F ≤ K * (Real.exp (gain G V e / 40) * pot G (step V e b)) := by
      intro b
      rw [← mul_assoc]
      refine ih _ _ (mul_nonneg hK (Real.exp_pos _).le) fun ω => ?_
      have : F (Coins.run B (step V e b) ω) ≤
          K * (Real.exp ((gain G V e + total G B (step V e b) ω) / 40) * pot G (Coins.run B (step V e b) ω)) :=
        h (fun i => Nat.casesOn (motive := fun _ => Bool) i b ω)
      refine this.trans_eq ?_
      rw [add_div, Real.exp_add]
      ring
    rw [ex_cons]
    have h1 := mul_le_mul_of_nonneg_left (hb true) (coefP_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left (hb false) (one_sub_coefP_nonneg q)
    have h3 := mul_le_mul_of_nonneg_left (pot_step hG hq V e) hK
    linarith

/-! ## One window -/

/-- The number of gates at which the endpoints disagree. -/
def crossings : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℕ
  | [], _, _ => 0
  | e :: B, V, ω => (if IsConflict V e then 1 else 0) + crossings B (step V e (ω 0)) (fun i => ω (i + 1))

/-- The first `k` crossings collect at least `w` each if `h ≥ w` on the cuts that they can reach. -/
theorem le_total (G : SimpleGraph (Fin n)) {w : ℝ} (B : List (Edge n)) (V : Finset (Fin n))
    (ω : ℕ → Bool) (k : ℕ)
    (h : ∀ D : Finset (Fin n), ¬ Absorbed D → D.card < V.card + k → V.card < D.card + k → w ≤ profH G (side D)) :
    w * (min (crossings B V ω) k : ℕ) ≤ total G B V ω := by
  induction B generalizing V ω k with
  | nil => simp [crossings, total]
  | cons e B ih =>
    by_cases hc : IsConflict V e
    · rcases k with _ | k
      · simpa using total_nonneg G (e :: B) V ω
      have hV : ¬ Absorbed V := fun hV => not_isConflict_of_absorbed hV e hc
      have h1 : w ≤ gain G V e := by
        rw [gain, ite_eq_left hc]
        exact h V hV (by omega) (by omega)
      have hcard : (step V e (ω 0)).card = V.card + 1 ∨ (step V e (ω 0)).card + 1 = V.card := by
        cases ω 0
        exacts [Or.inr (card_step hc).2, Or.inl (card_step hc).1]
      have h2 := ih (step V e (ω 0)) (fun i => ω (i + 1)) k fun D hD h1 h2 => h D hD (by omega) (by omega)
      simp only [crossings, total, ite_eq_left hc]
      have h3 : min (1 + crossings B (step V e (ω 0)) fun i => ω (i + 1)) (k + 1) =
          min (crossings B (step V e (ω 0)) fun i => ω (i + 1)) k + 1 := by omega
      rw [h3]
      push_cast at h2 ⊢
      linarith
    · have hs : step V e (ω 0) = V := step_of_not_conflict hc _
      simp only [crossings, total, gain, ite_eq_right hc, zero_add, hs]
      exact ih V _ k h

/-- Every edge of a crossing matching that the list fires accounts for one crossing. -/
theorem card_le_crossings (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) (M : Finset (Fin n × Fin n))
    (hc : ∀ m ∈ M, (m.1 ∈ V ∧ m.2 ∉ V) ∧ ∃ e ∈ B, edgeSym e = s(m.1, m.2))
    (hd : ∀ m ∈ M, ∀ m' ∈ M, ∀ x, (x = m.1 ∨ x = m.2) → (x = m'.1 ∨ x = m'.2) → m = m') :
    M.card ≤ crossings B V ω := by
  induction B generalizing V ω M with
  | nil =>
    have : M = ∅ := Finset.eq_empty_of_forall_notMem fun m hm => by
      obtain ⟨-, e, he, -⟩ := hc m hm
      cases he
    simp [this]
  | cons e B ih =>
    by_cases h : IsConflict V e
    · obtain ⟨x, hx, hflip⟩ : ∃ x, (x = e.1.1 ∨ x = e.1.2) ∧ ∀ z, z ≠ x → (z ∈ step V e (ω 0) ↔ z ∈ V) := by
        have hne := e.2
        cases hω : ω 0
        · rw [step_false h]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨e.1.1, Or.inl rfl, fun z hz => ?_⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => h.2.2, fun h => ⟨fun hz2 => h2 (hz2 ▸ h), hz, h⟩⟩
          · refine ⟨e.1.2, Or.inr rfl, fun z hz => ?_⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => h.2.2, fun h => ⟨hz, fun hz1 => h1 (hz1 ▸ h), h⟩⟩
        · rw [step_true h]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨e.1.2, Or.inr rfl, fun z hz => ?_⟩
            rw [Finset.mem_insert, Finset.mem_insert]
            exact ⟨fun h => h.elim (fun hz1 => hz1 ▸ h1) fun h => h.resolve_left hz, fun h => Or.inr (Or.inr h)⟩
          · refine ⟨e.1.1, Or.inl rfl, fun z hz => ?_⟩
            rw [Finset.mem_insert, Finset.mem_insert]
            exact ⟨fun h => (h.resolve_left hz).elim (fun hz2 => hz2 ▸ h2) id, fun h => Or.inr (Or.inr h)⟩
      set M' := M.filter fun m => ¬(x = m.1 ∨ x = m.2) with hM'
      have hcard : M.card ≤ M'.card + 1 := by
        have h1 : (M.filter fun m => x = m.1 ∨ x = m.2).card ≤ 1 := by
          refine Finset.card_le_one.2 fun a ha b hb => ?_
          rw [Finset.mem_filter] at ha hb
          exact hd a ha.1 b hb.1 x ha.2 hb.2
        have h2 := Finset.card_filter_add_card_filter_not (s := M) fun m => x = m.1 ∨ x = m.2
        rw [hM']
        omega
      have hrec : M'.card ≤ crossings B (step V e (ω 0)) fun i => ω (i + 1) := by
        refine ih _ _ M' (fun m hm => ?_) fun a ha b hb => hd a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
        obtain ⟨hm, hxm⟩ := Finset.mem_filter.1 hm
        rw [not_or] at hxm
        obtain ⟨⟨h1, h2⟩, f, hf, hfs⟩ := hc m hm
        refine ⟨⟨(hflip _ (Ne.symm hxm.1)).2 h1, fun h => h2 ((hflip _ (Ne.symm hxm.2)).1 h)⟩, f, ?_, hfs⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · have : x ∈ s(m.1, m.2) := by
            rw [← hfs]
            exact Sym2.mem_iff.2 hx
          exact absurd (Sym2.mem_iff.1 this) (not_or.2 hxm)
        · exact hf
      simp only [crossings, ite_eq_left h]
      omega
    · simp only [crossings, ite_eq_right h, zero_add, step_of_not_conflict h]
      refine ih V _ M (fun m hm => ?_) hd
      obtain ⟨hm12, f, hf, hfs⟩ := hc m hm
      refine ⟨hm12, f, ?_, hfs⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · refine absurd ?_ h
        rcases Sym2.eq_iff.1 hfs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1 ▸ hm12.1, h2 ▸ hm12.2⟩
        · exact Or.inr ⟨h1 ▸ hm12.2, h2 ▸ hm12.1⟩
      · exact hf

/-- A window started without consensus collects at least `1`. -/
theorem one_le_total (hG : G.Connected) {B : List (Edge n)} (hB : CoversG G B) {V : Finset (Fin n)}
    (hV : ¬ Absorbed V) (ω : ℕ → Bool) : 1 ≤ total G B V ω := by
  have hne : V.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hV (Or.inl h)
  have hnu : V ≠ Finset.univ := fun h => hV (Or.inr h)
  have hlt : V.card < n := by
    have := (Finset.card_lt_iff_ne_univ V).2 hnu
    rwa [Fintype.card_fin] at this
  have hpos := Finset.card_pos.2 hne
  have hs1 : 1 ≤ side V := by unfold side; omega
  have hs2 : side V ≤ n / 2 := by unfold side; omega
  set f := matchProfile G (side V) with hf
  have hf1 : 1 ≤ f := one_le_matchProfile hG hs1 hs2
  have hfV : f ≤ crossMatch G V := matchProfile_le (min_le_left _ _) (min_le_right _ _)
  have hfs : f ≤ side V := hfV.trans (crossMatch_le_side G V)
  obtain ⟨M, hM, hMc⟩ := exists_crossMatching G V
  have hcross : f ≤ crossings B V ω := by
    refine hfV.trans (hMc ▸ card_le_crossings B V ω M (fun m hm => ?_) fun a ha b hb x hxa hxb => ?_)
    · obtain ⟨h1, h2, h3⟩ := hM.1 m hm
      exact ⟨⟨h1, h2⟩, hB _ _ h3⟩
    · rcases hxa with rfl | rfl <;> rcases hxb with h | h
      · exact hM.2 a ha b hb (Or.inl h)
      · exact absurd (h ▸ (hM.1 a ha).1) (hM.1 b hb).2.1
      · exact absurd (h ▸ (hM.1 b hb).1) (hM.1 a ha).2.1
      · exact hM.2 a ha b hb (Or.inr h)
  have hfr : (0 : ℝ) < f := by exact_mod_cast hf1
  have h := le_total G (w := 1 / (f : ℝ)) B V ω f fun D hD h1 h2 => by
    have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hD (Or.inl h)
    have hDlt : D.card < n := by
      have := (Finset.card_lt_iff_ne_univ D).2 fun h => hD (Or.inr h)
      rwa [Fintype.card_fin] at this
    have hDpos := Finset.card_pos.2 hDne
    have hD1 : 1 ≤ side D := by unfold side; omega
    have hD2 : side D ≤ 2 * side V - 1 := by unfold side at hfs ⊢; omega
    refine le_trans ?_ (profH_anti hG hD1 hD2)
    have h0 : profH0 G (2 * side V - 1) = 1 / (f : ℝ) := by
      unfold profH0
      rw [show (2 * side V - 1 + 1) / 2 = side V by omega, ← hf]
    rw [← h0, show 2 * side V - 1 = (2 * side V - 2) + 1 by omega]
    exact le_max_left _ _
  rwa [min_eq_right hcross, one_div, inv_mul_cancel₀ hfr.ne'] at h

/-! ## Many windows -/

theorem absorbed_run {V : Finset (Fin n)} (hV : Absorbed V) (B : List (Edge n)) (ω : ℕ → Bool) :
    Coins.run B V ω = V := by
  induction B generalizing ω with
  | nil => rfl
  | cons e B ih => rw [run_cons, step_of_absorbed hV, ih]

theorem not_absorbed_of_run {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool} (h : ¬ Absorbed (Coins.run B V ω)) :
    ¬ Absorbed V := fun hV => h (by rwa [absorbed_run hV])

theorem length_le_total (hG : G.Connected) (Z : List (List (Edge n) × List (Edge n))) (hZ : ∀ p ∈ Z, CoversG G p.1)
    (V : Finset (Fin n)) (ω : ℕ → Bool) (h : ¬ Absorbed (Coins.run (flat Z) V ω)) :
    (Z.length : ℝ) ≤ total G (flat Z) V ω := by
  induction Z generalizing V ω with
  | nil => simp [flat, total]
  | cons p Z ih =>
    have hflat : flat (p :: Z) = p.1 ++ (p.2 ++ flat Z) := by simp [flat]
    rw [hflat] at h ⊢
    have h1 := one_le_total hG (hZ p (by simp)) (not_absorbed_of_run h) ω
    rw [run_append, run_append] at h
    have h2 := ih (fun p' hp' => hZ p' (List.mem_cons_of_mem _ hp')) _ _ h
    rw [total_append, total_append, List.length_cons]
    push_cast
    linarith [total_nonneg G p.2 (Coins.run p.1 V ω) fun i => ω (p.1.length + i)]

/-- **`ProfileVoter` holds.** -/
theorem profileVoter : ProfileVoter := by
  intro n q G M R S y hn hq hG hS
  obtain ⟨W, Bw, hP, hS⟩ := hS
  set Z : List (List (Edge n) × List (Edge n)) := List.ofFn fun k : Fin R => (Bw k, W k.succ) with hZ
  have hflat : List.ofFn S = W 0 ++ flat Z := by
    rw [hS]
    simp only [flat, hZ, List.map_ofFn]
    rfl
  have hlen : Z.length = R := by simp [hZ]
  have hZP : ∀ p ∈ Z, CoversG G p.1 := by
    intro p hp
    simp only [hZ, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hP k
  rw [alphaAt_eq_alphaFrom, alphaFrom_eq_ex]
  set K := Real.exp ((profF G n - R / 4) / 10) with hK
  have h := ex_le_pot hG hq notAbs (List.ofFn S) {y} K (Real.exp_pos _).le fun ω => by
    unfold notAbs
    split_ifs with hab
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    · have h1 : (R : ℝ) ≤ total G (List.ofFn S) {y} ω := by
        rw [hflat] at hab ⊢
        rw [run_append] at hab
        rw [total_append]
        have h3 := length_le_total hG Z hZP _ _ hab
        rw [hlen] at h3
        linarith [total_nonneg G (W 0) {y} ω]
      have h2 : profF G (Coins.run (List.ofFn S) {y} ω).card ≤ profF G n :=
        profF_mono G (by simpa using Finset.card_le_univ (Coins.run (List.ofFn S) {y} ω))
      rw [hK, pot, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
  refine h.trans ?_
  have h1 : pot G {y} ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    linarith [profF_nonneg G ({y} : Finset (Fin n)).card]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans (Real.exp_le_exp.2 ?_)
  linarith [profF_top_le hn G]

/-! ## The strong 2-design -/

theorem profileW_nonneg (G : SimpleGraph (Fin n)) : 0 ≤ profileW G :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **`MatchingProfileK2` holds.** -/
theorem matchingProfileK2 : MatchingProfileK2 := by
  intro n q G hn hq hG ε hε hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hW := profileW_nonneg G
  have hl : 0 < Real.log (n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  unfold profileR₂ at hR
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) < R := by linarith
    exact_mod_cast this
  have hwin : ∀ B, CoversG G B → IsWindow B := fun B hB => isWindow_of_coversG hG hB
  have hcov : ∀ B, CoversG G B → CoversG G B.reverse := fun B hB x y h => by
    obtain ⟨e, he, hs⟩ := hB x y h
    exact ⟨e, List.mem_reverse.2 he, hs⟩
  have htau : ∀ S' : Fin M → Edge n, HasWindows S' R (CoversG G) → tau (q := q) S' ≤ ε := by
    intro S' hS'
    refine tau_le_of_alphaAt hq hn S' (Grid.everyTouched_of hn S' hR1 (hasWindows_mono hS' hwin)) ε fun y => ?_
    refine (profileVoter n q G M R S' y hn hq hG hS').trans ?_
    have h1 : (32 / 3 * profileW G - R / 4) / 10 ≤ -Real.log (n / ε) := by linarith
    refine (Real.exp_le_exp.2 h1).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hcount : sameTypeCount n q ε ≤ R := by
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans ?_
    have h1 : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
      rw [← Real.log_mul hn0.ne' (one_div_pos.2 hε).ne', mul_one_div]
    linarith
  have hmeas : MeasErrLe (q := q) S ε := by
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    by_cases hfw : Q₁.forward = Q₂.forward
    · exact sameTypeWindows n q M R S ε hn hq hε hε1 (hasWindows_mono hS hwin) hcount Q₁ Q₂ hfw α x
    · exact mixed_le hq S (Grid.everyTouched_of hn S hR1 (hasWindows_mono hS hwin)) ε (htau S hS)
        (htau (rev S) (hasWindows_rev_of hcov hS)) Q₁ Q₂ hfw α x
  exact (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε).2 (sErrLe_two_of_measErrLe hmeas)

/-- **`MatchingProfileSweepK` holds.** -/
theorem matchingProfileSweepK : MatchingProfileSweepK := by
  intro n q k g ε G R M S hn hq hg hk hε0 hε1 hG hS hR
  exact sweepDesignK n q k g ε G (GraphSweep G g) (profileR₂ G) R M S hn hq hg hk hε0 hε1 hG (fun _ h => h)
    (K2Windows.tiled fun ε' h0 h1 R M S hS hR =>
      matchingProfileK2 n q G hn hq hG ε' h0 h1 R M S (hasWindows_mono hS fun _ hB => hB.1.2) hR)
    hS hR

/-! ## The two evaluations -/

/-- **`ProfileWHalf` holds.** -/
theorem profileWHalf : ProfileWHalf := by
  intro n G hG
  have h : profileW G ≤ ∑ _s ∈ Icc 1 (n / 2), (1 : ℝ) := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have h1 : (1 : ℝ) ≤ matchProfile G s := by exact_mod_cast one_le_matchProfile hG hs.1 hs.2
    rw [div_le_one (by linarith)]
    exact h1
  refine h.trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  exact Nat.cast_div_le

/-- **`ProfileWLog` holds.** -/
theorem profileWLog : ProfileWLog := by
  intro n G h hh hexp
  have h1 : profileW G ≤ ∑ s ∈ Icc 1 (n / 2), (s : ℝ)⁻¹ / h := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs.1
    have h2 : h * s ≤ matchProfile G s := by
      refine le_matchProfile hs.2 fun A hA hA' => le_trans ?_ (hexp A)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_min hA hA') hh.le
    refine (one_div_le_one_div_of_le (by positivity) h2).trans_eq ?_
    field_simp
  have h3 : ∑ s ∈ Icc 1 (n / 2), (s : ℝ)⁻¹ = (harmonic (n / 2) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← Finset.sum_div, h3] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hh.le)
  refine (harmonic_le_one_add_log _).trans ?_
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [Real.log_natCast_nonneg n]
  · have : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n 2)
    linarith

/-! ## Edge expansion -/

/-- On a graph of maximum degree `∆`, a largest crossing matching has a `1/(2∆ − 1)` fraction of the cut edges. -/
theorem card_cut_le_crossMatch {n Δ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (A : Finset (Fin n)) :
    ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card ≤ (2 * Δ - 1) * crossMatch G A := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_crossMatching G A
  set E := (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 with hE
  have memE : ∀ x : Fin n × Fin n, x ∈ E ↔ x.1 ∈ A ∧ x.2 ∉ A ∧ G.Adj x.1 x.2 := fun x => by
    rw [hE, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, and_assoc]
  -- every cut edge meets the matching
  have hmax : ∀ e ∈ E, ∃ m ∈ M, e.1 = m.1 ∨ e.2 = m.2 := by
    intro e he
    by_contra hne
    push Not at hne
    have heM : e ∉ M := fun h => (hne e h).1 rfl
    have hins : IsCrossMatching G A (insert e M) := by
      refine ⟨fun m hm => ?_, fun m hm m' hm' h => ?_⟩
      · rcases Finset.mem_insert.1 hm with rfl | hm
        · exact (memE _).1 he
        · exact hM.1 m hm
      · rcases Finset.mem_insert.1 hm with h1 | h1 <;> rcases Finset.mem_insert.1 hm' with h2 | h2
        · rw [h1, h2]
        · rw [h1] at h
          exact absurd h (not_or.2 (hne m' h2))
        · rw [h2] at h
          exact absurd (h.imp Eq.symm Eq.symm) (not_or.2 (hne m h1))
        · exact hM.2 m h1 m' h2 h
    have h := card_le_crossMatch hins
    rw [Finset.card_insert_of_notMem heM] at h
    omega
  -- each edge of the matching meets at most `2∆ − 1` cut edges
  have hfib : ∀ m ∈ M, (E.filter fun e => e.1 = m.1 ∨ e.2 = m.2).card ≤ 2 * Δ - 1 := by
    intro m hm
    have hmE : m ∈ E := (memE _).2 (hM.1 m hm)
    have h1 : (E.filter fun e => e.1 = m.1).card ≤ Δ := by
      refine le_trans (Finset.card_le_card_of_injOn (t := G.neighborFinset m.1) Prod.snd (fun e he => ?_)
        (fun a ha c hc h => ?_)) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _)
      · have he' := Finset.mem_filter.1 he
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← he'.2]
        exact ((memE _).1 he'.1).2.2
      · have ha' := (Finset.mem_filter.1 ha).2
        have hc' := (Finset.mem_filter.1 hc).2
        exact Prod.ext (ha'.trans hc'.symm) h
    have h2 : (E.filter fun e => e.2 = m.2).card ≤ Δ := by
      refine le_trans (Finset.card_le_card_of_injOn (t := G.neighborFinset m.2) Prod.fst (fun e he => ?_)
        (fun a ha c hc h => ?_)) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _)
      · have he' := Finset.mem_filter.1 he
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← he'.2]
        exact ((memE _).1 he'.1).2.2.symm
      · have ha' := (Finset.mem_filter.1 ha).2
        have hc' := (Finset.mem_filter.1 hc).2
        exact Prod.ext h (ha'.trans hc'.symm)
    have hint : 0 < ((E.filter fun e => e.1 = m.1) ∩ E.filter fun e => e.2 = m.2).card :=
      Finset.card_pos.2 ⟨m, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hmE, rfl⟩, Finset.mem_filter.2 ⟨hmE, rfl⟩⟩⟩
    have h := Finset.card_union_add_card_inter (E.filter fun e => e.1 = m.1) (E.filter fun e => e.2 = m.2)
    rw [Finset.filter_or]
    omega
  have hcover : E ⊆ M.biUnion fun m => E.filter fun e => e.1 = m.1 ∨ e.2 = m.2 := fun e he => by
    obtain ⟨m, hm, h⟩ := hmax e he
    exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_filter.2 ⟨he, h⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum hfib).trans (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- **`RowExpanderW` holds.** -/
theorem rowExpanderW : RowExpanderW := by
  intro n Δ h G _ hΔ hh hdeg hexp
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : 0 < 2 * (Δ : ℝ) - 1 := by linarith
  have hcross : ∀ A : Finset (Fin n),
      h / (2 * Δ - 1) * (min A.card (n - A.card) : ℕ) ≤ crossMatch G A := by
    intro A
    have hcut : h * (min A.card (n - A.card) : ℕ) ≤ (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := by
      have hAn : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
      rcases Nat.eq_zero_or_pos (min A.card (n - A.card)) with h0 | h0
      · rw [h0]
        simp
      have hcompl : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      rcases Nat.le_total (2 * A.card) n with h2 | h2
      · rw [show min A.card (n - A.card) = A.card by omega]
        exact hexp A (by omega) h2
      · rw [show min A.card (n - A.card) = Aᶜ.card by omega]
        refine (hexp Aᶜ (by omega) (by omega)).trans (Nat.cast_le.2 ?_)
        refine Finset.card_le_card_of_injOn Prod.swap (fun x hx => ?_) (Prod.swap_injective.injOn)
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, compl_compl] at hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
    have hm : (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) ≤ (2 * Δ - 1) * crossMatch G A := by
      have h' := Nat.cast_le (α := ℝ) |>.2 (card_cut_le_crossMatch hΔ hdeg A)
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
      simpa using h'
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (crossMatch G A : ℝ)]
    exact hcut.trans hm
  refine (profileWLog n G (h / (2 * Δ - 1)) (div_pos hh hd) hcross).trans (le_of_eq ?_)
  rw [div_div_eq_mul_div, mul_comm]

end StrongKDesign

end
