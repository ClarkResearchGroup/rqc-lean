import Designs.TwoCopies.VoterReduction.Coins
import Misc.Designs.StrongDesign.Coins
import Misc.Designs.StrongDesign.DepthStatement

/-!
# Theorem 3a: the voter model absorbs after `R` windows

Proof A of `Designs/TwoCopies/note/depth_proofs.md`, Section 3, with the Lyapunov function `g(V) = q^{-|V|}` on
non-absorbed sets and `g = 0` on absorbed sets.

## Main results

* `theorem3a : Theorem3a`: `alpha(S, V) ≤ q^{n-1-|V|} η^R` for `R` windows.
* `corollary3a : Corollary3a`: `alpha_y(S) ≤ tol` once `R ≥ ((n-2) log q + log(1/tol))/log(1/η)`.
* `corollary3aNumeric : Corollary3aNumeric`: `R ≥ 3.11 (n-2) + 4.49 log(1/tol)` suffices.

Helpers: `lyap` (the Lyapunov function), `gate_lyap_conflict` (one gate contracts by `η` at a conflict),
`ex_lyap_le`, `ex_lyap_le_eta`, `ex_lyap_window` (Lemmas 3a.2 to 3a.4).
-/

open Finset

noncomputable section

namespace StrongDesign.Coins

variable {n : ℕ}

/-- The Lyapunov function `q^{-|V|}` on non-absorbed sets, `0` on absorbed sets. -/
def lyap (q : ℕ) (D : Finset (Fin n)) : ℝ := if Absorbed D then 0 else ((q : ℝ) ^ D.card)⁻¹

theorem lyap_nonneg (q : ℕ) (D : Finset (Fin n)) : 0 ≤ lyap q D := by
  unfold lyap; split_ifs <;> positivity

theorem lyap_le_inv (q : ℕ) (D : Finset (Fin n)) : lyap q D ≤ ((q : ℝ) ^ D.card)⁻¹ := by
  unfold lyap; split_ifs <;> first | positivity | exact le_refl _

theorem coefEta_nonneg (q : ℕ) : 0 ≤ coefEta q := by unfold coefEta; positivity

theorem coefEta_lt_one (q : ℕ) (hq : 2 ≤ q) : coefEta q < 1 := by
  unfold coefEta
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_lt_one (by positivity)]
  nlinarith

theorem coefEta_pos (q : ℕ) (hq : 2 ≤ q) : 0 < coefEta q := by
  unfold coefEta
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  positivity

theorem card_step_true {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    (step V e true).card = V.card + 1 := by
  rw [step_true h]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1), Finset.card_insert_of_notMem h2]
  · rw [Finset.insert_eq_of_mem (a := e.1.2) h2, Finset.card_insert_of_notMem h1]

theorem card_step_false {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    (step V e false).card + 1 = V.card := by
  rw [step_false h]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.erase_eq_of_notMem (by simp [h2])]
    exact Finset.card_erase_add_one h1
  · rw [Finset.erase_eq_of_notMem h1]
    exact Finset.card_erase_add_one h2

/-- Lemma 3a.1 at a conflict: one gate contracts the Lyapunov function by `η`. -/
theorem gate_lyap_conflict {q : ℕ} (hq : 0 < q) {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    coefP q * lyap q (step V e true) + (1 - coefP q) * lyap q (step V e false) ≤
      coefEta q * lyap q V := by
  have hVa : ¬ Absorbed V := fun hV => not_isConflict_of_absorbed hV e h
  have h1 := card_step_true h
  have h2 := card_step_false h
  obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 := by
    refine ⟨V.card - 1, ?_⟩
    have := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h2.le)
    omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : lyap q (step V e true) ≤ ((q : ℝ) ^ (m + 2))⁻¹ := by
    have := lyap_le_inv q (step V e true); rwa [h1, hm] at this
  have hb : lyap q (step V e false) ≤ ((q : ℝ) ^ m)⁻¹ := by
    have := lyap_le_inv q (step V e false)
    have hc : (step V e false).card = m := by omega
    rwa [hc] at this
  have hV : lyap q V = ((q : ℝ) ^ (m + 1))⁻¹ := by simp [lyap, hVa, hm]
  calc _ ≤ coefP q * ((q : ℝ) ^ (m + 2))⁻¹ + (1 - coefP q) * ((q : ℝ) ^ m)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left ha (coefP_nonneg q))
          (mul_le_mul_of_nonneg_left hb (one_sub_coefP_nonneg q))
    _ = coefEta q * lyap q V := by
        rw [hV]; unfold coefP coefEta
        field_simp
        ring

/-- A gate that is not a conflict leaves the Lyapunov function unchanged. -/
theorem gate_lyap_le {q : ℕ} (hq : 2 ≤ q) (V : Finset (Fin n)) (e : Edge n) :
    coefP q * lyap q (step V e true) + (1 - coefP q) * lyap q (step V e false) ≤ lyap q V := by
  by_cases h : IsConflict V e
  · refine (gate_lyap_conflict (by omega) h).trans ?_
    calc coefEta q * lyap q V ≤ 1 * lyap q V :=
          mul_le_mul_of_nonneg_right (coefEta_lt_one q hq).le (lyap_nonneg q V)
      _ = lyap q V := one_mul _
  · rw [step_of_not_conflict h, step_of_not_conflict h]; ring_nf; exact le_refl _

/-- Lemma 3a.2. -/
theorem ex_lyap_le {q : ℕ} (hq : 2 ≤ q) (B : List (Edge n)) (V : Finset (Fin n)) :
    ex q B V (lyap q) ≤ lyap q V := by
  induction B generalizing V with
  | nil => exact le_refl _
  | cons e B ih =>
    rw [ex_cons]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih _) (one_sub_coefP_nonneg q))).trans (gate_lyap_le hq V e)

/-- Lemma 3a.3. -/
theorem ex_lyap_le_eta {q : ℕ} (hq : 2 ≤ q) (B : List (Edge n)) (V : Finset (Fin n))
    (h : ∃ e ∈ B, IsConflict V e) : ex q B V (lyap q) ≤ coefEta q * lyap q V := by
  induction B generalizing V with
  | nil => simp at h
  | cons e B ih =>
    by_cases hc : IsConflict V e
    · rw [ex_cons]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ex_lyap_le hq B _) (coefP_nonneg q))
        (mul_le_mul_of_nonneg_left (ex_lyap_le hq B _) (one_sub_coefP_nonneg q))).trans
          (gate_lyap_conflict (by omega) hc)
    · rw [ex_cons, step_of_not_conflict hc, step_of_not_conflict hc]
      have h' : ∃ e' ∈ B, IsConflict V e' := by
        obtain ⟨e', he', hce'⟩ := h
        rcases List.mem_cons.1 he' with rfl | he'
        · exact absurd hce' hc
        · exact ⟨e', he', hce'⟩
      have := ih V h'
      calc _ = ex q B V (lyap q) := by ring
        _ ≤ _ := this

/-- Lemma 3a.4. -/
theorem ex_lyap_window {q : ℕ} (hq : 2 ≤ q) {B : List (Edge n)} (hB : IsWindow B) (V : Finset (Fin n)) :
    ex q B V (lyap q) ≤ coefEta q * lyap q V := by
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed q B hV]; simp [lyap, hV]
  · exact ex_lyap_le_eta hq B V (exists_conflict_of_isWindow hB hV)

theorem card_lt_of_not_absorbed {V : Finset (Fin n)} (hV : ¬ Absorbed V) : V.card + 1 ≤ n := by
  have : V ≠ Finset.univ := fun h => hV (Or.inr h)
  have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 this)
  simpa using this

theorem notAbs_le_lyap {q : ℕ} (hq : 2 ≤ q) (D : Finset (Fin n)) :
    notAbs D ≤ (q : ℝ) ^ (n - 1) * lyap q D := by
  by_cases hD : Absorbed D
  · simp [notAbs, lyap, hD]
  · have hc := card_lt_of_not_absorbed hD
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hqp : (0 : ℝ) < q := by linarith
    simp only [notAbs, lyap, hD, ↓reduceIte]
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ hq1 (by omega)

end StrongDesign.Coins

namespace StrongDesign

open Coins

theorem theorem3a : Theorem3a := by
  intro n q L R S V hq hS hV
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hle : alphaFrom q S V ≤ ex q (List.ofFn S) V (fun D => (q : ℝ) ^ (n - 1) * lyap q D) := by
    rw [alphaFrom_eq_ex]
    exact ex_mono q _ V (fun D => notAbs_le_lyap hq D)
  rw [ex_smul] at hle
  have hw := ex_windows (q := q) hS (g := lyap q) (coefEta_nonneg q) (fun W V' => ex_lyap_le hq W V')
    (fun B hB V' => ex_lyap_window hq hB V') V
  have hc := card_lt_of_not_absorbed hV
  have hlV : lyap q V = ((q : ℝ) ^ V.card)⁻¹ := by simp [lyap, hV]
  have hpow : (q : ℝ) ^ (n - 1 - V.card) = (q : ℝ) ^ (n - 1) * ((q : ℝ) ^ V.card)⁻¹ := by
    rw [pow_sub₀ _ hqr.ne' (by omega)]
  calc alphaFrom q S V ≤ (q : ℝ) ^ (n - 1) * ex q (List.ofFn S) V (lyap q) := hle
    _ ≤ (q : ℝ) ^ (n - 1) * (coefEta q ^ R * lyap q V) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (q : ℝ) ^ (n - 1 - V.card) * coefEta q ^ R := by rw [hpow, hlV]; ring


/-- `log(1/η) > 0`. -/
theorem log_inv_coefEta_pos (q : ℕ) (hq : 2 ≤ q) : 0 < Real.log (1 / coefEta q) := by
  apply Real.log_pos
  rw [one_div]
  exact one_lt_inv_iff₀.2 ⟨coefEta_pos q hq, coefEta_lt_one q hq⟩

theorem corollary3a : Corollary3a := by
  intro n q L R S y tol hq hn htol htol1 hS hR
  have hℓ := log_inv_coefEta_pos q hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [alphaAt_eq_alphaFrom]
  have hVa : ¬ Absorbed ({y} : Finset (Fin n)) := by
    rintro (h | h)
    · simp at h
    · have := congrArg Finset.card h
      simp at this; omega
  have h3 := theorem3a n q L R S {y} hq hS hVa
  rw [Finset.card_singleton] at h3
  refine h3.trans ?_
  rw [div_le_iff₀ hℓ] at hR
  have hpos : 0 < (q : ℝ) ^ (n - 1 - 1) * coefEta q ^ R := by
    have := coefEta_pos q hq
    positivity
  rw [← Real.log_le_log_iff hpos htol, Real.log_mul (pow_pos hqr _).ne' (pow_pos (coefEta_pos q hq) R).ne', Real.log_pow,
    Real.log_pow]
  have hn2 : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub hn]; norm_num
  have hlogη : Real.log (coefEta q) = - Real.log (1 / coefEta q) := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlt : Real.log (1 / tol) = - Real.log tol := by rw [one_div, Real.log_inv]
  rw [hn2, hlogη]
  rw [hlt] at hR
  nlinarith

/-! ## Numeric form -/

theorem log_five_four_ge : (0.2231 : ℝ) ≤ Real.log (5 / 4) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := (1 / 9 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have h2 := sum_le_hasSum (Finset.range 2) (by intro i _; positivity) h
  have h3 : Real.log (1 + 1 / 9) - Real.log (1 - 1 / 9) = Real.log (5 / 4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h3] at h2
  simp [Finset.sum_range_succ] at h2
  norm_num at h2 ⊢
  linarith

theorem log_inv_coefEta_ge (q : ℕ) (hq : 2 ≤ q) : Real.log (5 / 4) ≤ Real.log (1 / coefEta q) := by
  apply Real.log_le_log (by norm_num)
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefEta
  rw [one_div_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem log_le_numeric (q : ℕ) (hq : 2 ≤ q) : Real.log q ≤ 3.11 * Real.log (1 / coefEta q) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hge := log_inv_coefEta_ge q hq
  have hf := log_five_four_ge
  rcases Nat.lt_or_ge q 3 with h | h
  · have : q = 2 := by omega
    subst this
    have h54 : (1 / coefEta 2 : ℝ) = 5 / 4 := by unfold coefEta; norm_num
    rw [h54]
    have := Real.log_two_lt_d9
    push_cast
    nlinarith
  · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast h
    have hr : (q : ℝ) ≤ (1 / coefEta q) ^ 3 := by
      unfold coefEta
      rw [one_div_div, div_pow, le_div_iff₀ (by positivity)]
      have ht : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      set t : ℝ := (q : ℝ) ^ 2 with htdef
      have : (q : ℝ) * (2 * q) ^ 3 = 8 * t ^ 2 := by rw [htdef]; ring
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 (by linarith : (5 : ℝ) ≤ t))]
    have hl := Real.log_le_log (by positivity) hr
    rw [Real.log_pow] at hl
    have hpos : 0 ≤ Real.log (1 / coefEta q) := le_trans (Real.log_nonneg (by norm_num)) hge
    push_cast at hl
    nlinarith

theorem one_le_numeric (q : ℕ) (hq : 2 ≤ q) : 1 ≤ 4.49 * Real.log (1 / coefEta q) := by
  have := log_inv_coefEta_ge q hq
  have := log_five_four_ge
  linarith

theorem corollary3aNumeric : Corollary3aNumeric := by
  intro n q L R S y tol hq hn htol htol1 hS hR
  refine corollary3a n q L R S y tol hq hn htol htol1 hS ?_
  have hℓ := log_inv_coefEta_pos q hq
  rw [div_le_iff₀ hℓ]
  have h1 := log_le_numeric q hq
  have h2 := one_le_numeric q hq
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 ≤ Real.log (1 / tol) := Real.log_nonneg (by rw [le_div_iff₀ htol]; linarith)
  have hmul := mul_le_mul_of_nonneg_left h1 hn2
  have hmul2 := mul_le_mul_of_nonneg_left h2 hL
  have hR' := mul_le_mul_of_nonneg_right hR hℓ.le
  nlinarith

end StrongDesign
