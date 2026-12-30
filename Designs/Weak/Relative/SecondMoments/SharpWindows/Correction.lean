import Designs.Weak.Relative.SecondMoments.SharpWindows.MergeLipschitz

/-!
# The correction term of the exponential potential

At a gate between two parts the probability of a merge is smaller than `1 - η`, and the difference is `q/(q+1)²` times
the mean decrease of `swapSum` (`swapSum_gate`). The potential of `Supermartingale.lean` contains the expected sum of
these defects over all future gates, a gate that is followed by `j` complete windows after its own window counted with
the weight `wgt q θ j`. The sum telescopes inside a window, so it only involves `swapSum` now and at the ends of the
windows.

## Main definitions

* `wgt q θ j = θ η^j (2 - (9/10)^j)`.
* `corrAt q θ L Ws X`: the expected weighted sum of the defects, times `h X`, if the present window still has the gates
  `L` and the windows `Ws` follow. `corr q θ Ws` is its value at the start of the windows `Ws`.
* `corrLip q θ j = θ η^j (3 + (9/2) γ j)`, `γ = ((q-1)/(q+1))²`.

## Main results

* `mergeLip_corrAt`: merging two parts changes `corrAt/h` by at most `corrLip`.
* `abs_corr_le`: `|corr/h|` is at most `corrLip` times the number of parts minus one.
-/

open private tilt tilt_append tilt_const_mul tilt_add from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ} {q θ : ℝ}

/-! ## The weights -/

/-- The weight `θ η^j (2 - (9/10)^j)` of a window that is followed by `j` windows. -/
def wgt (q θ : ℝ) (j : ℕ) : ℝ := θ * eta q ^ j * (2 - (9 / 10) ^ j)

theorem eta_le (hq : 2 ≤ q) : eta q ≤ 4 / 5 := by
  unfold eta
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem nine_tenths (j : ℕ) : 0 < (9 / 10 : ℝ) ^ j ∧ (9 / 10 : ℝ) ^ j ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem wgt_zero (q θ : ℝ) : wgt q θ 0 = θ := by
  simp [wgt]
  ring

theorem wgt_nonneg (hq : 1 < q) (hθ : 0 ≤ θ) (j : ℕ) : 0 ≤ wgt q θ j := by
  have h := nine_tenths j
  exact mul_nonneg (mul_nonneg hθ (pow_nonneg (zero_lt_eta hq).le j)) (by linarith)

theorem wgt_le (hq : 1 < q) (hθ : 0 ≤ θ) (j : ℕ) : wgt q θ j ≤ 2 * (θ * eta q ^ j) := by
  have h := nine_tenths j
  have h1 := mul_nonneg hθ (pow_nonneg (zero_lt_eta hq).le j)
  unfold wgt
  nlinarith

/-- The gain per gate. -/
theorem wgt_succ_sub (q θ : ℝ) (j : ℕ) :
    wgt q θ (j + 1) - eta q * wgt q θ j = θ * eta q ^ (j + 1) * (9 / 10) ^ j / 10 := by
  unfold wgt
  rw [pow_succ (eta q), pow_succ (9 / 10 : ℝ)]
  ring

theorem wgt_succ_le (hq : 2 ≤ q) (hθ : 0 ≤ θ) (j : ℕ) : wgt q θ (j + 1) ≤ wgt q θ j := by
  have hq1 : 1 < q := by linarith
  have h := nine_tenths j
  have h0 := (zero_lt_eta hq1).le
  have h1 := mul_nonneg hθ (pow_nonneg h0 j)
  have h2 := eta_le hq
  have e : wgt q θ j - wgt q θ (j + 1) = θ * eta q ^ j * (2 - (9 / 10) ^ j - eta q * (2 - 9 / 10 * (9 / 10) ^ j)) := by
    unfold wgt
    rw [pow_succ (eta q), pow_succ (9 / 10 : ℝ)]
    ring
  have h3 : 0 ≤ 2 - (9 / 10) ^ j - eta q * (2 - 9 / 10 * (9 / 10) ^ j) := by nlinarith
  have := mul_nonneg h1 h3
  linarith

theorem swapK_bounds (hq : 2 ≤ q) : 0 ≤ swapK q ∧ swapK q ≤ 2 / 9 := by
  unfold swapK
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- `q/(q+1)² · (1 - η)/η = γ/2`. -/
theorem swapK_mul_ratio (hq : 1 < q) : swapK q * ((1 - eta q) / eta q) = pPrime q / 2 := by
  have h0 : q ≠ 0 := by linarith
  have h1 : q + 1 ≠ 0 := by linarith
  have h2 : q ^ 2 + 1 ≠ 0 := by positivity
  unfold swapK eta pPrime
  field_simp
  ring

/-! ## The correction -/

/-- The expected weighted sum of the defects of all gates of the windows `Ws`, times the weight of the state. -/
def corr (q θ : ℝ) : List (List (Edge n)) → SLab n → ℝ
  | [], _ => 0
  | W :: Ws, X => swapK q * wgt q θ Ws.length * (swapSum q X - tilt q (swapSum q) W X) + tilt q (corr q θ Ws) W X

/-- The same sum when the present window still has the gates `L` and the windows `Ws` follow. -/
def corrAt (q θ : ℝ) (L : List (Edge n)) (Ws : List (List (Edge n))) (X : SLab n) : ℝ :=
  swapK q * wgt q θ Ws.length * (swapSum q X - tilt q (swapSum q) L X) + tilt q (corr q θ Ws) L X

theorem corr_cons (q θ : ℝ) (W : List (Edge n)) (Ws : List (List (Edge n))) (X : SLab n) :
    corr q θ (W :: Ws) X = corrAt q θ W Ws X := rfl

theorem corrAt_nil (q θ : ℝ) (Ws : List (List (Edge n))) (X : SLab n) : corrAt q θ [] Ws X = corr q θ Ws X := by
  simp [corrAt, tilt]

private theorem tilt_zero (q : ℝ) (L : List (Edge n)) (X : SLab n) : tilt q (fun _ => (0 : ℝ)) L X = 0 := by
  have := tilt_const_mul q 0 (fun _ => (0 : ℝ)) L X
  simpa using this

private theorem tilt_corr_cons (q θ : ℝ) (L W : List (Edge n)) (Ws : List (List (Edge n))) (X : SLab n) :
    tilt q (corr q θ (W :: Ws)) L X = swapK q * wgt q θ Ws.length *
      (tilt q (swapSum q) L X - tilt q (swapSum q) (L ++ W) X) + tilt q (corr q θ Ws) (L ++ W) X := by
  have h : corr q θ (W :: Ws) = fun X => (swapK q * wgt q θ Ws.length * swapSum q X +
      -(swapK q * wgt q θ Ws.length) * tilt q (swapSum q) W X) + tilt q (corr q θ Ws) W X := by
    funext X
    simp only [corr]
    ring
  rw [h, tilt_add q (fun X => swapK q * wgt q θ Ws.length * swapSum q X +
      -(swapK q * wgt q θ Ws.length) * tilt q (swapSum q) W X) (tilt q (corr q θ Ws) W),
    tilt_add q (fun X => swapK q * wgt q θ Ws.length * swapSum q X), tilt_const_mul q _ (swapSum q),
    tilt_const_mul q _ (tilt q (swapSum q) W), tilt_append, tilt_append]
  ring

/-- The bound for `corrAt` without the present value of `swapSum`, by induction over the windows. -/
private theorem mergeLip_corr_aux (hq : 2 ≤ q) (hθ : 0 ≤ θ) : ∀ (Ws : List (List (Edge n))), (∀ W ∈ Ws, IsWindow W) →
    ∀ (L : List (Edge n)) (i : ℕ), Decays q L i →
      MergeLip q (fun X => tilt q (corr q θ Ws) L X + -(swapK q * wgt q θ Ws.length) * tilt q (swapSum q) L X)
        (9 / 2 * swapK q * (θ * eta q ^ (i + Ws.length) * (1 + 2 * ((1 - eta q) / eta q) * Ws.length))) := by
  have hq1 : 1 < q := by linarith
  have h0 := zero_lt_eta hq1
  have h1 := (eta_lt_one' hq1).le
  obtain ⟨k0, -⟩ := swapK_bounds hq
  intro Ws
  induction Ws with
  | nil =>
    intro _ L i hL
    have h := (mergeLip_swapSum hq hL).const_mul (-(swapK q * wgt q θ 0))
    have e : (fun X : SLab n => tilt q (corr q θ []) L X + -(swapK q * wgt q θ ([] : List (List (Edge n))).length) *
        tilt q (swapSum q) L X) = fun X => -(swapK q * wgt q θ 0) * tilt q (swapSum q) L X := by
      funext X
      have : corr (n := n) q θ [] = fun _ => 0 := rfl
      rw [this, tilt_zero, zero_add]
      rfl
    rw [e]
    refine h.mono (le_of_eq ?_)
    rw [wgt_zero, abs_neg, abs_of_nonneg (mul_nonneg k0 hθ)]
    simp only [List.length_nil, Nat.cast_zero, add_zero, mul_zero, mul_one]
    ring
  | cons W Ws ih =>
    intro hW L i hL
    have hLW : Decays q (L ++ W) (i + 1) := hL.append hq1 (decays_window hq1 (hW W (by simp)))
    have hih := ih (fun W' h => hW W' (by simp [h])) (L ++ W) (i + 1) hLW
    have h := ((mergeLip_swapSum hq hL).const_mul
      (swapK q * (wgt q θ Ws.length - wgt q θ (Ws.length + 1)))).add hih
    have e : (fun X : SLab n => tilt q (corr q θ (W :: Ws)) L X + -(swapK q * wgt q θ (W :: Ws).length) *
        tilt q (swapSum q) L X) = fun X => swapK q * (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) *
          tilt q (swapSum q) L X + (tilt q (corr q θ Ws) (L ++ W) X +
            -(swapK q * wgt q θ Ws.length) * tilt q (swapSum q) (L ++ W) X) := by
      funext X
      rw [tilt_corr_cons, List.length_cons]
      ring
    rw [e]
    refine h.mono ?_
    have hw := wgt_succ_le hq hθ Ws.length
    have hw2 : wgt q θ Ws.length - wgt q θ (Ws.length + 1) ≤ 2 * (1 - eta q) * (θ * eta q ^ Ws.length) := by
      have h2 := wgt_succ_sub q θ Ws.length
      have h3 : 0 ≤ θ * eta q ^ (Ws.length + 1) * (9 / 10) ^ Ws.length / 10 := by positivity
      have h4 := mul_le_mul_of_nonneg_left (wgt_le hq1 hθ Ws.length) (by linarith : 0 ≤ 1 - eta q)
      linarith
    rw [abs_of_nonneg (mul_nonneg k0 (sub_nonneg.2 hw)), List.length_cons]
    push_cast
    have h5 := mul_le_mul_of_nonneg_left hw2 (mul_nonneg k0 (pow_nonneg h0.le i))
    have e2 : 9 / 2 * swapK q * (θ * eta q ^ (i + (Ws.length + 1)) *
        (1 + 2 * ((1 - eta q) / eta q) * ((Ws.length : ℝ) + 1))) =
        9 / 2 * (swapK q * eta q ^ i * (2 * (1 - eta q) * (θ * eta q ^ Ws.length))) +
          9 / 2 * swapK q * (θ * eta q ^ (i + 1 + Ws.length) * (1 + 2 * ((1 - eta q) / eta q) * Ws.length)) := by
      rw [show i + (Ws.length + 1) = i + Ws.length + 1 by ring, show i + 1 + Ws.length = i + Ws.length + 1 by ring,
        pow_succ, pow_add]
      field_simp
      ring
    rw [e2]
    linarith

/-- `θ η^j (3 + (9/2) γ j)`. -/
def corrLip (q θ : ℝ) (j : ℕ) : ℝ := θ * eta q ^ j * (3 + 9 / 2 * pPrime q * j)

/-- **Merging two parts changes the correction by at most `corrLip`.** -/
theorem mergeLip_corrAt (hq : 2 ≤ q) (hθ : 0 ≤ θ) (L : List (Edge n)) {Ws : List (List (Edge n))}
    (hW : ∀ W ∈ Ws, IsWindow W) : MergeLip q (corrAt q θ L Ws) (corrLip q θ Ws.length) := by
  have hq1 : 1 < q := by linarith
  have h0 := zero_lt_eta hq1
  obtain ⟨k0, k1⟩ := swapK_bounds hq
  have h1 := mergeLip_corr_aux hq hθ Ws hW L 0 (decays_zero hq1 L)
  have h2 := (mergeLip_swapSum hq (decays_zero hq1 ([] : List (Edge n)))).const_mul (swapK q * wgt q θ Ws.length)
  have e : corrAt q θ L Ws = fun X => swapK q * wgt q θ Ws.length * tilt q (swapSum q) [] X +
      (tilt q (corr q θ Ws) L X + -(swapK q * wgt q θ Ws.length) * tilt q (swapSum q) L X) := by
    funext X
    simp only [corrAt, tilt]
    ring
  rw [e]
  refine (h2.add h1).mono ?_
  have hw := wgt_nonneg hq1 hθ Ws.length
  have hw2 := mul_le_mul_of_nonneg_left (wgt_le hq1 hθ Ws.length) k0
  have hp : 0 ≤ θ * eta q ^ Ws.length := by positivity
  have hr := swapK_mul_ratio hq1
  rw [abs_of_nonneg (mul_nonneg k0 hw), pow_zero, zero_add, corrLip]
  have h3 : 9 / 2 * swapK q * (θ * eta q ^ Ws.length * (1 + 2 * ((1 - eta q) / eta q) * Ws.length)) =
      9 / 2 * (swapK q * (θ * eta q ^ Ws.length)) +
        9 * (swapK q * ((1 - eta q) / eta q)) * (θ * eta q ^ Ws.length) * Ws.length := by ring
  rw [h3, hr]
  have h4 := mul_le_mul_of_nonneg_right k1 hp
  nlinarith

/-! ## States of weight zero -/

/-- The function is zero on the states of weight zero. -/
def Vanishes (q : ℝ) (G : SLab n → ℝ) : Prop := ∀ Y : SLab n, Y.h q = 0 → G Y = 0

theorem abs_swapW_le (hq : 1 ≤ q) (X : SLab n) (S : Finset (Fin n)) : |swapW q X S| ≤ X.h q := by
  rw [h_eq_swapW, swapW, labelProd, labelProd, abs_prod]
  exact prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => abs_swapF_le hq S _ _

theorem vanishes_swapSum (hq : 1 ≤ q) : Vanishes (n := n) q (swapSum q) := fun Y hY =>
  sum_eq_zero fun x _ => abs_nonpos_iff.1 (hY ▸ abs_swapW_le hq Y {x})

/-- If a state has weight zero, so have the three states after a gate. -/
theorem h_eq_zero_of_gate (hq : 1 < q) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) (hX : X.h q = 0) :
    (X.merge (X.l e.1.1) (X.l e.1.2)).h q = 0 ∧ (X.move e.1.1 (X.l e.1.2)).h q = 0 ∧
      (X.move e.1.2 (X.l e.1.1)).h q = 0 := by
  have h0 := zero_lt_eta hq
  have h1 := eta_lt_one' hq
  have hs := SLab.h_split hq X (toGate e) hab
  simp only [toGate] at hs
  have a := (X.merge (X.l e.1.1) (X.l e.1.2)).h_nonneg hq
  have b := (X.move e.1.1 (X.l e.1.2)).h_nonneg hq
  have c := (X.move e.1.2 (X.l e.1.1)).h_nonneg hq
  have a' := mul_nonneg (by linarith : 0 ≤ (1 - eta q) / 2) a
  have b' := mul_nonneg (by linarith : 0 ≤ eta q / 2) b
  have c' := mul_nonneg (by linarith : 0 ≤ eta q / 2) c
  rw [hX] at hs
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.1 (le_antisymm (by linarith) a')).resolve_left (by linarith)
  · exact (mul_eq_zero.1 (le_antisymm (by linarith) b')).resolve_left (by linarith)
  · exact (mul_eq_zero.1 (le_antisymm (by linarith) c')).resolve_left (by linarith)

theorem Vanishes.tilt_list (hq : 1 < q) {G : SLab n → ℝ} (hG : Vanishes q G) (L : List (Edge n)) :
    Vanishes q (tilt q G L) := by
  induction L with
  | nil => exact hG
  | cons e L ih =>
    intro X hX
    simp only [tilt]
    split_ifs with hab
    · exact ih X hX
    · obtain ⟨h1, h2, h3⟩ := h_eq_zero_of_gate hq X e hab hX
      rw [ih _ h1, ih _ h2, ih _ h3]
      ring

theorem vanishes_corr (hq : 1 < q) (θ : ℝ) (Ws : List (List (Edge n))) : Vanishes q (corr q θ Ws) := by
  induction Ws with
  | nil => exact fun _ _ => rfl
  | cons W Ws ih =>
    intro X hX
    have hZ := vanishes_swapSum (n := n) hq.le
    simp only [corr]
    rw [hZ X hX, hZ.tilt_list hq W X hX, ih.tilt_list hq W X hX]
    ring

theorem vanishes_corrAt (hq : 1 < q) (θ : ℝ) (L : List (Edge n)) (Ws : List (List (Edge n))) :
    Vanishes q (corrAt q θ L Ws) := by
  intro X hX
  have hZ := vanishes_swapSum (n := n) hq.le
  rw [corrAt, hZ X hX, hZ.tilt_list hq L X hX, (vanishes_corr hq θ Ws).tilt_list hq L X hX]
  ring

/-! ## One part -/

/-- A state with one part does not change. -/
theorem tilt_of_parts_eq_one (q : ℝ) (G : SLab n → ℝ) (L : List (Edge n)) {X : SLab n} (hX : X.parts = 1) :
    tilt q G L X = G X := by
  have h : ∀ i j, X.l i = X.l j := fun i j =>
    card_le_one.1 (le_of_eq hX) _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
  induction L with
  | nil => rfl
  | cons e L ih => simp only [tilt, h e.1.1 e.1.2, ite_true, ih]

theorem corr_of_parts_eq_one (q θ : ℝ) (Ws : List (List (Edge n))) {X : SLab n} (hX : X.parts = 1) :
    corr q θ Ws X = 0 := by
  induction Ws with
  | nil => rfl
  | cons W Ws ih =>
    simp only [corr, tilt_of_parts_eq_one q _ W hX, ih]
    ring

/-- A merge of two parts of a state of positive weight has positive weight. -/
theorem h_merge_pos (hq : 1 < q) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) (hX : 0 < X.h q) :
    0 < (X.merge (X.l e.1.1) (X.l e.1.2)).h q := by
  have h1 := eta_lt_one' hq
  have h2 := SLab.h_merge_ge hq X (toGate e) hab
  simp only [toGate] at h2
  have h3 : 0 < pPrime q := by
    unfold pPrime
    have : 0 < q - 1 := by linarith
    positivity
  have h4 := (mul_pos h3 hX).trans_le h2
  exact (mul_pos_iff_of_pos_left (by linarith)).1 h4

/-- A function that is zero on the states with one part is at most the number of parts minus one times its change at a
merger. -/
theorem MergeLip.abs_le (hq : 1 < q) {G : SLab n → ℝ} {c : ℝ} (hG : MergeLip q G c)
    (h1 : ∀ Y : SLab n, Y.parts = 1 → G Y = 0) : ∀ (m : ℕ) (X : SLab n), X.parts = m + 1 → 0 < X.h q →
      |G X / X.h q| ≤ m * c := by
  intro m
  induction m with
  | zero =>
    intro X hX _
    rw [h1 X hX]
    simp
  | succ m ih =>
    intro X hX hpos
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < (univ.image X.l).card by
      change 1 < X.parts
      omega)
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    have hne : (X.fib (X.l i) ∪ X.fib (X.l j)).Nonempty := ⟨i, mem_union_left _ (SLab.mem_fib.2 rfl)⟩
    have hp := parts_merge_edge X ⟨(i, j), hij⟩ hab
    have h2 := ih (X.merge (X.l i) (X.l j)) (by simp only at hp; omega) (h_merge_pos hq X ⟨(i, j), hij⟩ hab hpos)
    have h3 := hG X (X.l i) (X.l j) hab hne hpos
    have h4 := abs_sub_abs_le_abs_sub (G X / X.h q) (G (X.merge (X.l i) (X.l j)) / (X.merge (X.l i) (X.l j)).h q)
    push_cast
    linarith

/-- **The correction at the start.** -/
theorem abs_corr_le (hq : 2 ≤ q) (hθ : 0 ≤ θ) (W : List (Edge n)) {Ws : List (List (Edge n))}
    (hW : ∀ W ∈ Ws, IsWindow W) {m : ℕ} {X : SLab n} (hX : X.parts = m + 1) (hpos : 0 < X.h q) :
    |corr q θ (W :: Ws) X / X.h q| ≤ m * corrLip q θ Ws.length :=
  MergeLip.abs_le (by linarith) (mergeLip_corrAt hq hθ W hW) (fun _ hY => corr_of_parts_eq_one q θ (W :: Ws) hY) m X hX
    hpos

end StrongDesign.SharpWindows
