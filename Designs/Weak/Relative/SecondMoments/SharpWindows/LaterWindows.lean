import Designs.Weak.Relative.SecondMoments.SharpWindows.GateForms

/-!
# The later windows: exponential moments and the mean number of parts

Two bounds for the process on signed partitions, `N` the number of parts, `γ = ((q-1)/(q+1))²`, `η = 2q/(q²+1)`.

## Main results

* `tilt_pow_parts_le`: `s` windows change the mean of `(1 + a)^(N - 1)` to at most `(1 + (1-γ)^s a)^(m - 1)`, `m` the
  initial number of parts.
* `tilt_partCost_le`: every window lowers the mean of `4^N (N - 1)` by a factor `η`. Here the mean is taken with the
  weight `fibW` (the product of 2 over the parts) in place of `h`; the two weights differ by at most a factor `4^N`
  (`h_le_fibW`, `fibW_le`).
-/

open private tilt tilt_append tilt_mono tilt_const_mul from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ} {q : ℝ}

/-! ## Exponential moments -/

/-- `x^(N-c) y^(c-1)` increases in `c` if `1 ≤ x ≤ y`. -/
private theorem pow_mix_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {N c c' : ℕ} (hc' : 1 ≤ c') (h : c' ≤ c)
    (hN : c ≤ N) : x ^ (N - c') * y ^ (c' - 1) ≤ x ^ (N - c) * y ^ (c - 1) := by
  have h1 : N - c' = (N - c) + (c - c') := by omega
  have h2 : c - 1 = (c - c') + (c' - 1) := by omega
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  rw [h1, h2, pow_add, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxy _) (pow_nonneg hy0 _)) (pow_nonneg hx0 _)

/-- **A part of a window.** With `m` parts and `c` components after the gates of `L`, the mean of `(1 + a)^(N - 1)` is
at most `(1 + (1-γ) a)^(m - c) (1 + a)^(c - 1)`. -/
private theorem tilt_pow_parts_comps_le (hq : 1 < q) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (L : List (Edge n)) :
    ∀ X : SLab n, tilt q (fun Y => (1 + a) ^ (Y.parts - 1) * Y.h q) L X ≤
      (1 + (1 - pPrime q) * a) ^ (X.parts - comps L X) * (1 + a) ^ (comps L X - 1) * X.h q := by
  have hη0 := zero_lt_eta hq
  have hη1 := eta_lt_one' hq
  have hγ0 : 0 ≤ pPrime q := by unfold pPrime; positivity
  have hγ1 := pPrime_le_one hq
  have hr0 : 0 ≤ (1 - pPrime q) * a := mul_nonneg (by linarith) ha
  have hra : (1 - pPrime q) * a ≤ a := mul_le_of_le_one_left ha (by linarith)
  induction L with
  | nil =>
    intro X
    rw [comps_nil]
    simp [tilt]
  | cons e L ih =>
    intro X
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · rw [comps_cons_same L hab]
      simp only [tilt, hab, ite_true]
      exact ih X
    have hsplit := SLab.h_split hq X (toGate e) hab
    have hmerge := SLab.h_merge_ge hq X (toGate e) hab
    have hpm := parts_merge_edge X e hab
    have hcI := parts_comps_move_fst L X e hab
    have hcJ := parts_comps_move_snd L X e hab
    have hcM := comps_merge L X e
    have hcM' := comps_le_parts L (X.merge (X.l e.1.1) (X.l e.1.2))
    have hhI := (X.move e.1.1 (X.l e.1.2)).h_nonneg hq
    have hhJ := (X.move e.1.2 (X.l e.1.1)).h_nonneg hq
    have hMih := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hIih := ih (X.move e.1.1 (X.l e.1.2))
    have hJih := ih (X.move e.1.2 (X.l e.1.1))
    have hc1 := one_le_comps hn (e :: L) X
    have hcI1 := one_le_comps hn L (X.move e.1.1 (X.l e.1.2))
    have hcJ1 := one_le_comps hn L (X.move e.1.2 (X.l e.1.1))
    simp only [toGate] at hsplit hmerge
    rw [hcM] at hMih hcM'
    simp only [tilt, hab, ite_false]
    obtain ⟨c, hc⟩ : ∃ c, comps (e :: L) X = c + 1 := ⟨comps (e :: L) X - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, X.parts = c + 1 + d + 1 := ⟨X.parts - (c + 2), by omega⟩
    have hx1 : 1 ≤ 1 + (1 - pPrime q) * a := by linarith
    have hxy : 1 + (1 - pPrime q) * a ≤ 1 + a := by linarith
    have hmv : ∀ Y : SLab n, 1 ≤ comps L Y → (Y.parts = X.parts ∧ comps L Y ≤ comps (e :: L) X + 1 ∨
        Y.parts + 1 = X.parts ∧ comps L Y ≤ comps (e :: L) X) →
        (1 + (1 - pPrime q) * a) ^ (Y.parts - comps L Y) * (1 + a) ^ (comps L Y - 1) ≤
          (1 + (1 - pPrime q) * a) ^ d * (1 + a) ^ (c + 1) := by
      intro Y hY1 hY
      rw [hc, hd] at hY
      have hmain : ∀ N, N ≤ c + 1 + d + 1 → comps L Y ≤ N → comps L Y ≤ c + 2 →
          (1 + (1 - pPrime q) * a) ^ (N - comps L Y) * (1 + a) ^ (comps L Y - 1) ≤
            (1 + (1 - pPrime q) * a) ^ d * (1 + a) ^ (c + 1) := by
        intro N hN hYN hY2
        have h1 := pow_mix_mono hx1 hxy hY1 hY2 (show c + 2 ≤ c + 1 + d + 1 by omega)
        rw [show c + 1 + d + 1 - (c + 2) = d by omega, show c + 2 - 1 = c + 1 by omega] at h1
        refine le_trans ?_ h1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) (pow_nonneg (by linarith) _)
      have hYp := comps_le_parts L Y
      rcases hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hmain _ (by omega) hYp (by omega)
      · exact hmain _ (by omega) hYp (by omega)
    replace hIih := hIih.trans (mul_le_mul_of_nonneg_right (hmv _ hcI1 hcI) hhI)
    replace hJih := hJih.trans (mul_le_mul_of_nonneg_right (hmv _ hcJ1 hcJ) hhJ)
    have eM : (X.merge (X.l e.1.1) (X.l e.1.2)).parts - comps (e :: L) X = d := by omega
    rw [eM, hc, show c + 1 - 1 = c by omega] at hMih
    rw [hc, hd, show c + 1 + d + 1 - (c + 1) = d + 1 by omega, show c + 1 - 1 = c by omega]
    have hP : 0 ≤ (1 + (1 - pPrime q) * a) ^ d * (1 + a) ^ c := by positivity
    have t1 := mul_le_mul_of_nonneg_left hMih (show 0 ≤ (1 - eta q) / 2 by linarith)
    have t2 := mul_le_mul_of_nonneg_left hIih (show 0 ≤ eta q / 2 by linarith)
    have t3 := mul_le_mul_of_nonneg_left hJih (show 0 ≤ eta q / 2 by linarith)
    have t4 := mul_le_mul_of_nonneg_left hmerge (mul_nonneg hP ha)
    have t5 := congrArg (fun z => (1 + (1 - pPrime q) * a) ^ d * (1 + a) ^ c * (1 + a) * z) hsplit
    rw [pow_succ (1 + a) c] at t2 t3
    rw [pow_succ (1 + (1 - pPrime q) * a) d]
    generalize (1 + (1 - pPrime q) * a) ^ d = u at *
    generalize (1 + a) ^ c = v at *
    linarith

/-- **Exponential moments.** `s` windows lower `a` by the factor `(1 - γ)^s`. -/
theorem tilt_pow_parts_le (hq : 1 < q) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) : ∀ {Ws : List (List (Edge n))},
    (∀ W ∈ Ws, IsWindow W) → ∀ X : SLab n,
      tilt q (fun Y => (1 + a) ^ (Y.parts - 1) * Y.h q) Ws.flatten X ≤
        (1 + (1 - pPrime q) ^ Ws.length * a) ^ (X.parts - 1) * X.h q := by
  have hγ1 := pPrime_le_one hq
  intro Ws
  induction Ws with
  | nil =>
    intro _ X
    simp [tilt]
  | cons W Ws ih =>
    intro hW X
    rw [List.flatten_cons, tilt_append]
    refine (tilt_mono hq W X fun Y _ => ih (fun W' h => hW W' (List.mem_cons_of_mem W h)) Y).trans ?_
    refine (tilt_pow_parts_comps_le hq hn (mul_nonneg (pow_nonneg (by linarith) _) ha) W X).trans (le_of_eq ?_)
    rw [comps_window hn (hW W List.mem_cons_self), Nat.sub_self, pow_zero, mul_one, List.length_cons, ← mul_assoc,
      ← pow_succ']

/-! ## The weight `fibW` -/

/-- The factor of one label: `2` for a part and `1 + t` for a label without sites. -/
def fibF (t : Bool) (F : Finset (Fin n)) : ℝ := if F.Nonempty then 2 else 1 + spin t

theorem fibF_nonempty (t : Bool) {F : Finset (Fin n)} (hF : F.Nonempty) : fibF t F = 2 := by
  rw [fibF, ite_eq_left hF]

theorem fibF_empty (t : Bool) : fibF t (∅ : Finset (Fin n)) = 1 + spin t := by simp [fibF]

/-- The product of `fibF` over the labels. -/
def fibW (X : SLab n) : ℝ := labelProd fibF X

private theorem fibF_mem (t : Bool) (F : Finset (Fin n)) : 0 ≤ fibF t F ∧ fibF t F ≤ 2 := by
  unfold fibF
  split_ifs
  · norm_num
  · rcases spin_cases t with h | h <;> rw [h] <;> norm_num

theorem fibW_nonneg (X : SLab n) : 0 ≤ fibW X := by
  unfold fibW labelProd
  exact prod_nonneg fun k _ => (fibF_mem _ _).1

theorem h_le_fibW (hq : 1 < q) (X : SLab n) : X.h q ≤ fibW X := by
  have h0 : 0 < q⁻¹ := by positivity
  have h1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  unfold SLab.h fibW labelProd
  refine prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_
  · have h2 : q⁻¹ ^ (X.fib k).card ≤ 1 := pow_le_one₀ h0.le h1
    have h3 : 0 ≤ q⁻¹ ^ (X.fib k).card := pow_nonneg h0.le _
    rcases spin_cases (X.t k) with h | h <;> rw [h] <;> linarith
  · have h2 : q⁻¹ ^ (X.fib k).card ≤ 1 := pow_le_one₀ h0.le h1
    have h3 : 0 ≤ q⁻¹ ^ (X.fib k).card := pow_nonneg h0.le _
    rcases (X.fib k).eq_empty_or_nonempty with hk | hk
    · rw [hk, fibF_empty]
      simp
    · rw [fibF_nonempty _ hk]
      rcases spin_cases (X.t k) with h | h <;> rw [h] <;> linarith

theorem fibW_le (hq : 2 ≤ q) (X : SLab n) : fibW X ≤ 4 ^ X.parts * X.h q := by
  have h0 : 0 < q⁻¹ := by positivity
  have h1 : q⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hpart : (∏ k : Fin n, if (X.fib k).Nonempty then (4 : ℝ) else 1) = 4 ^ X.parts := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 1
    unfold SLab.parts
    congr 1
    ext k
    simp [SLab.fib, Finset.Nonempty]
  rw [← hpart, SLab.h, ← prod_mul_distrib, fibW, labelProd]
  refine prod_le_prod₀ (fun k _ => (fibF_mem _ _).1) fun k _ => ?_
  rcases (X.fib k).eq_empty_or_nonempty with hk | hk
  · rw [hk, fibF_empty]
    simp
  · rw [fibF_nonempty _ hk, ite_eq_left hk]
    have h2 : q⁻¹ ^ (X.fib k).card ≤ 1 / 2 :=
      (pow_le_pow_of_le_one h0.le (by linarith) (card_pos.2 hk)).trans (by rw [pow_one]; exact h1)
    have h3 : 0 ≤ q⁻¹ ^ (X.fib k).card := pow_nonneg h0.le _
    rcases spin_cases (X.t k) with h | h <;> rw [h] <;> linarith

/-- The merge keeps `fibW`, and the moves do not increase it. -/
private theorem fibW_gate (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    fibW (X.merge (X.l e.1.1) (X.l e.1.2)) ≤ fibW X ∧ fibW (X.move e.1.1 (X.l e.1.2)) ≤ fibW X ∧
      fibW (X.move e.1.2 (X.l e.1.1)) ≤ fibW X := by
  obtain ⟨A, B, -, -, -, -, -, -, -, hf⟩ := gate_forms X e hab
  obtain ⟨h1, h2, h3, h4⟩ := hf fibF
  have hR : 0 ≤ labelRest fibF X (X.l e.1.1) (X.l e.1.2) := by
    unfold labelRest
    exact prod_nonneg fun k _ => (fibF_mem _ _).1
  have b1 := (fibF_mem (X.t (X.l e.1.1)) A).2
  have b2 := (fibF_mem (X.t (X.l e.1.2)) B).2
  have b3 := (fibF_mem true (∅ : Finset (Fin n))).2
  unfold fibW
  rw [h1, h2, h3, h4]
  simp only [fibF_nonempty _ (insert_nonempty _ _)]
  refine ⟨?_, ?_, ?_⟩ <;> exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ‹_› (by norm_num)) hR

/-! ## The mean number of parts -/

/-- `4^N (N - 1)` times the weight `fibW`. -/
def partCost (Y : SLab n) : ℝ := 4 ^ Y.parts * ((Y.parts : ℝ) - 1) * fibW Y

/-- **A part of a window.** -/
private theorem tilt_partCost_comps_le (hq : 1 < q) (hn : 1 ≤ n) (L : List (Edge n)) : ∀ X : SLab n,
    tilt q partCost L X ≤ 4 ^ X.parts * fibW X *
      (eta q * ((X.parts : ℝ) - 1) + (1 - eta q) * ((comps L X : ℝ) - 1)) := by
  have hη0 := zero_lt_eta hq
  have hη1 := eta_lt_one' hq
  induction L with
  | nil =>
    intro X
    rw [comps_nil, tilt, partCost]
    refine le_of_eq ?_
    ring
  | cons e L ih =>
    intro X
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · rw [comps_cons_same L hab]
      simp only [tilt, hab, ite_true]
      exact ih X
    have hpm := parts_merge_edge X e hab
    have hcI := parts_comps_move_fst L X e hab
    have hcJ := parts_comps_move_snd L X e hab
    have hcM := comps_merge L X e
    obtain ⟨wM, wI, wJ⟩ := fibW_gate X e hab
    have hMih := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hIih := ih (X.move e.1.1 (X.l e.1.2))
    have hJih := ih (X.move e.1.2 (X.l e.1.1))
    have hM1 := (X.merge (X.l e.1.1) (X.l e.1.2)).one_le_parts hn
    have hc1 : (1 : ℝ) ≤ comps (e :: L) X := by exact_mod_cast one_le_comps hn (e :: L) X
    rw [hcM] at hMih
    simp only [tilt, hab, ite_false]
    obtain ⟨m, hm⟩ : ∃ m, X.parts = m + 2 := ⟨X.parts - 2, by omega⟩
    have hmM : (X.merge (X.l e.1.1) (X.l e.1.2)).parts = m + 1 := by omega
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hW := fibW_nonneg X
    -- the bound for the two moves
    set F : ℝ := eta q * ((m : ℝ) + 1) + (1 - eta q) * ((comps (e :: L) X : ℝ) - 1) with hF
    have hc2 : 0 ≤ (1 - eta q) * ((comps (e :: L) X : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    have hFη : eta q ≤ F := by
      have : 0 ≤ eta q * m := mul_nonneg hη0.le hm0
      linarith
    have hmv : ∀ Y : SLab n, fibW Y ≤ fibW X → (Y.parts = X.parts ∧ comps L Y ≤ comps (e :: L) X + 1 ∨
        Y.parts + 1 = X.parts ∧ comps L Y ≤ comps (e :: L) X) →
        4 ^ Y.parts * fibW Y * (eta q * ((Y.parts : ℝ) - 1) + (1 - eta q) * ((comps L Y : ℝ) - 1)) ≤
          4 ^ (m + 2) * fibW X * (F + (1 - eta q)) := by
      intro Y hYW hY
      have hYp : Y.parts ≤ m + 2 := by omega
      have hY1 := Y.one_le_parts hn
      have hcY1 : (1 : ℝ) ≤ comps L Y := by exact_mod_cast one_le_comps hn L Y
      have hcY2 : (comps L Y : ℝ) ≤ comps (e :: L) X + 1 := by
        exact_mod_cast (show comps L Y ≤ comps (e :: L) X + 1 by omega)
      have hYp' : (Y.parts : ℝ) ≤ m + 2 := by exact_mod_cast hYp
      have hY1' : (1 : ℝ) ≤ Y.parts := by exact_mod_cast hY1
      have g1 : eta q * ((Y.parts : ℝ) - 1) + (1 - eta q) * ((comps L Y : ℝ) - 1) ≤ F + (1 - eta q) := by
        have a1 := mul_le_mul_of_nonneg_left hYp' hη0.le
        have a2 := mul_le_mul_of_nonneg_left hcY2 (show 0 ≤ 1 - eta q by linarith)
        rw [hF]
        linarith
      have g2 : 0 ≤ eta q * ((Y.parts : ℝ) - 1) + (1 - eta q) * ((comps L Y : ℝ) - 1) :=
        add_nonneg (mul_nonneg hη0.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
      have g3 : (4 : ℝ) ^ Y.parts * fibW Y ≤ 4 ^ (m + 2) * fibW X :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hYp) hYW (fibW_nonneg Y) (by positivity)
      exact mul_le_mul g3 g1 g2 (by positivity)
    replace hIih := hIih.trans (hmv _ wI hcI)
    replace hJih := hJih.trans (hmv _ wJ hcJ)
    have hMb : tilt q partCost L (X.merge (X.l e.1.1) (X.l e.1.2)) ≤ 4 ^ (m + 1) * fibW X * (F - eta q) := by
      refine hMih.trans ?_
      rw [hmM]
      have e1 : eta q * (((m + 1 : ℕ) : ℝ) - 1) + (1 - eta q) * ((comps (e :: L) X : ℝ) - 1) = F - eta q := by
        rw [hF]
        push_cast
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wM (by positivity)) (by linarith)
    have t1 := mul_le_mul_of_nonneg_left hMb (show 0 ≤ (1 - eta q) / 2 by linarith)
    have t2 := mul_le_mul_of_nonneg_left hIih (show 0 ≤ eta q / 2 by linarith)
    have t3 := mul_le_mul_of_nonneg_left hJih (show 0 ≤ eta q / 2 by linarith)
    have eF : eta q * (((m + 2 : ℕ) : ℝ) - 1) + (1 - eta q) * ((comps (e :: L) X : ℝ) - 1) = F := by
      rw [hF]
      push_cast
      ring
    rw [hm, eF]
    have hZ : 0 ≤ (4 : ℝ) ^ (m + 1) * fibW X := by positivity
    have e4 : (4 : ℝ) ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
    rw [e4] at t2 t3 ⊢
    -- what remains is `(7/2) (1 - η) (F - η) ≥ 0`
    have t4 := mul_nonneg hZ (mul_nonneg (show 0 ≤ 1 - eta q by linarith) (sub_nonneg.2 hFη))
    have e5 : 4 * (4 : ℝ) ^ (m + 1) * fibW X * F - ((1 - eta q) / 2 * (4 ^ (m + 1) * fibW X * (F - eta q)) +
        eta q / 2 * (4 * 4 ^ (m + 1) * fibW X * (F + (1 - eta q))) +
        eta q / 2 * (4 * 4 ^ (m + 1) * fibW X * (F + (1 - eta q)))) =
        7 / 2 * (4 ^ (m + 1) * fibW X * ((1 - eta q) * (F - eta q))) := by ring
    linarith

/-- **The mean number of parts.** `s` windows lower the mean of `4^N (N - 1)` by the factor `η^s`. -/
theorem tilt_partCost_le (hq : 1 < q) (hn : 1 ≤ n) : ∀ {Ws : List (List (Edge n))}, (∀ W ∈ Ws, IsWindow W) →
    ∀ X : SLab n, tilt q partCost Ws.flatten X ≤ eta q ^ Ws.length * partCost X := by
  intro Ws
  induction Ws with
  | nil =>
    intro _ X
    simp [tilt]
  | cons W Ws ih =>
    intro hW X
    rw [List.flatten_cons, tilt_append]
    refine (tilt_mono hq W X fun Y _ => ih (fun W' h => hW W' (List.mem_cons_of_mem W h)) Y).trans ?_
    rw [tilt_const_mul, List.length_cons, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_lt_eta hq).le _)
    refine (tilt_partCost_comps_le hq hn W X).trans (le_of_eq ?_)
    rw [comps_window hn (hW W List.mem_cons_self), partCost]
    push_cast
    ring

/-- `4^N (N - 1) fibW ≤ 16 · 32^(N - 1) h`. -/
theorem partCost_le (hq : 2 ≤ q) (hn : 1 ≤ n) (X : SLab n) : partCost X ≤ 16 * (1 + 31) ^ (X.parts - 1) * X.h q := by
  have h1 := X.one_le_parts hn
  obtain ⟨m, hm⟩ : ∃ m, X.parts = m + 1 := ⟨X.parts - 1, by omega⟩
  have h2 := fibW_le hq X
  have hh := X.h_nonneg (show 1 < q by linarith)
  have h3 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  unfold partCost
  rw [hm] at h2 ⊢
  have e1 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [e1, Nat.add_sub_cancel]
  calc (4 : ℝ) ^ (m + 1) * m * fibW X ≤ 4 ^ (m + 1) * 2 ^ m * (4 ^ (m + 1) * X.h q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 (fibW_nonneg X) (by positivity)
    _ = 16 * ((4 * 2 * 4 : ℝ) ^ m) * X.h q := by
        rw [mul_pow, mul_pow]
        ring
    _ = _ := by norm_num

end StrongDesign.SharpWindows
