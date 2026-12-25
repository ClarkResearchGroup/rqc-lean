import Misc.Designs.BlockEquilibration.BrickworkLower.Modes

/-!
# The lower bound for the label chain

* `brickworkReturnLower : BrickworkReturnLower`, from `wInner_bessel` applied to the point mass at `wallState`
  and to the constants and the modes `wallMode n M q (2jπ/n)`, `j` odd.
* `one_add_wallSum_le_of_le`: an upper bound `P(σ, τ) ≤ c π_s(τ)` at any depth `T` forces
  `1 + wallSum n q (2 ⌊T/2⌋) ≤ c` (for even `T` add one more layer, which cannot increase `c`).
* `brickworkRelErrorLower : BrickworkRelErrorLower`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- The angle `jπ/n`. -/
private def ang (n j : ℕ) : ℝ := j * Real.pi / n

private theorem ang_cos {M j : ℕ} (hn : n = 2 * (M + 1)) (hj : Odd j) :
    Real.cos ((M + 1 : ℕ) * (2 * ang n j)) = -1 := by
  have h : ((M + 1 : ℕ) : ℝ) * (2 * ang n j) = j * Real.pi := by
    rw [ang, hn]; push_cast; field_simp
  rw [h, Real.cos_nat_mul_pi, hj.neg_one_pow]

private theorem ang_mem {M j : ℕ} (hn : n = 2 * (M + 1)) (hj : Odd j) (hjM : j < M + 1) :
    0 < ang n j ∧ ang n j < Real.pi / 2 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.pos
  have hj1 : (j : ℝ) < M + 1 := by exact_mod_cast hjM
  have hM : (0 : ℝ) < M + 1 := by positivity
  have hpi := Real.pi_pos
  rw [ang, hn]
  push_cast
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

private theorem wallMode_value {q : ℝ} (hq : 1 < q) {t : ℝ} (hs : Real.sin t ≠ 0) :
    wallShift q (2 * t) - Real.cos t / Real.sin t =
      -(Real.cos t / Real.sin t * (((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * Real.cos (2 * t)) /
        (q ^ 4 - 2 * q ^ 2 * Real.cos (2 * t) + 1))) := by
  have hD := (wallDen_pos hq (2 * t)).ne'
  have hsq := Real.sin_sq_add_cos_sq t
  have hc2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by rw [Real.cos_two_mul]; linarith
  rw [wallShift, Real.sin_two_mul]
  rw [div_sub_div _ _ hD hs, div_mul_div_comm, ← neg_div, div_eq_div_iff (mul_ne_zero hD hs) (mul_ne_zero hs hD)]
  rw [hc2]
  ring

/-- The amplitude `A_j` is `Z u(b)² / ⟨u, u⟩`. -/
private theorem wallAmp_eq {M j : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) (hj : Odd j)
    (hjM : j < M + 1) :
    0 < wInner (evenW q) (wallMode n M q (2 * ang n j)) (wallMode n M q (2 * ang n j)) ∧
    wallAmp n j q = (1 + q⁻¹ ^ n) / 2 * (wallMode n M q (2 * ang n j) (wallState n) ^ 2 /
      wInner (evenW q) (wallMode n M q (2 * ang n j)) (wallMode n M q (2 * ang n j))) := by
  obtain ⟨h0, h1⟩ := ang_mem hn hj hjM
  have hc := ang_cos hn hj
  have hpi := Real.pi_pos
  have hs : Real.sin (ang n j) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have hs2 : Real.sin (2 * ang n j) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hN := wallMode_norm hq hn hc hs2
  have hv := wallMode_wallState (q := q) hn hc hs
  rw [wallMode_value hq hs] at hv
  have hD := wallDen_pos hq (2 * ang n j)
  set N := wInner (evenW q) (wallMode n M q (2 * ang n j)) (wallMode n M q (2 * ang n j)) with hNdef
  have hamp : wallAmp n j q = 4 / n * (Real.cos (ang n j) / Real.sin (ang n j)) ^ 2 *
      (((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * Real.cos (2 * ang n j)) ^ 2 /
        ((q ^ 4 - 1) * (q ^ 4 - 2 * q ^ 2 * Real.cos (2 * ang n j) + 1))) *
      ((q ^ n + 1) / (q ^ n - 1)) := rfl
  rw [hamp, hv]
  set D := q ^ 4 - 2 * q ^ 2 * Real.cos (2 * ang n j) + 1 with hDdef
  set V := (q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * Real.cos (2 * ang n j)
  set T := Real.cos (ang n j) / Real.sin (ang n j)
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < q ^ n := one_lt_pow₀ hq (by omega)
  have hq4 : 1 < q ^ 4 := one_lt_pow₀ hq (by norm_num)
  have hM : (0 : ℝ) < M + 1 := by positivity
  have hn' : (n : ℝ) = 2 * (M + 1) := by rw [hn]; push_cast; ring
  have hpow : (q⁻¹ ^ 2) ^ (M + 1) = (q ^ n)⁻¹ := by rw [← pow_mul, ← hn, inv_pow]
  have hNeq : N = (M + 1) * ((q ^ 4 - 1) * (q ^ n - 1)) / (4 * D * q ^ n) := by
    rw [hpow] at hN
    have hD' : 1 + (q⁻¹ ^ 2) ^ 2 - 2 * q⁻¹ ^ 2 * Real.cos (2 * ang n j) = D / q ^ 4 := by
      rw [hDdef]; field_simp; ring
    rw [hD'] at hN
    have hp0 : q ^ n ≠ 0 := by positivity
    generalize q ^ n = p at hN hp0 ⊢
    rw [eq_div_iff (by positivity)]
    field_simp at hN
    linear_combination hN
  have hp0 : 0 < q ^ n := by positivity
  have hpp : 0 < q ^ n - 1 := by linarith
  have hqq : 0 < q ^ 4 - 1 := by linarith
  refine ⟨by rw [hNeq]; positivity, ?_⟩
  rw [hNeq, hn', inv_pow]
  generalize q ^ n = p at hp0 hpp ⊢
  generalize q ^ 4 - 1 = w at hqq ⊢
  field_simp
  try ring

private theorem wallRate_sq (n j : ℕ) (q : ℝ) :
    beta q ^ 2 * (2 + 2 * Real.cos (2 * ang n j)) = wallRate n j q ^ 2 := by
  rw [wallRate, Real.cos_two_mul, ang]; ring

/-- The family of eigenfunctions: the constant (`j = 0`) and the modes. -/
private def fam (n M : ℕ) (q : ℝ) (j : ℕ) : Config n → ℝ :=
  if j = 0 then pX n 0 else wallMode n M q (2 * ang n j)

private def famVal (n : ℕ) (q : ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else wallRate n j q ^ 2

private theorem fam_ABA {M j : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) (hj : j = 0 ∨ Odd j) :
    (schedKernel q (brickLayer n 0) * schedKernel q (brickLayer n 1) *
      schedKernel q (brickLayer n 0)).mulVec (fam n M q j) = famVal n q j • fam n M q j := by
  unfold fam famVal
  split_ifs with h
  · exact one_ABA hq
  · rw [wallMode_ABA hq hn (ang_cos hn (hj.resolve_left h)), wallRate_sq]

private theorem fam_K {M j : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) (hj : j = 0 ∨ Odd j) (P : ℕ) :
    (schedKernel q (brickwork n (2 * P + 1))).mulVec (fam n M q j) =
      famVal n q j ^ P • fam n M q j := by
  have hA : (schedKernel q (brickLayer n 0)).mulVec (fam n M q j) = fam n M q j := by
    unfold fam
    split_ifs with h
    · exact layer_pX_fix hq (Or.inr (Or.inl rfl))
    · exact wallMode_A hq _
  have hAB : (schedKernel q (brickLayer n 0) * schedKernel q (brickLayer n 1)).mulVec (fam n M q j) =
      famVal n q j • fam n M q j := by
    rw [← fam_ABA hq hn hj]
    conv_rhs => rw [← Matrix.mulVec_mulVec, hA]
  rw [schedKernel_brickwork_odd, ← mul_pow_mul, ← Matrix.mulVec_mulVec, hA]
  induction P with
  | zero => simp
  | succ P ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hAB, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

private theorem famVal_inj {M i j : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1))
    (hi : i = 0 ∨ (Odd i ∧ i < M + 1)) (hj : j = 0 ∨ (Odd j ∧ j < M + 1)) (hij : i ≠ j) :
    famVal n q i ≠ famVal n q j := by
  unfold famVal
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hij
  · rw [← wallRate_sq]; exact (beta_sq_lt hq _).ne'
  · rw [← wallRate_sq]; exact (beta_sq_lt hq _).ne
  · obtain ⟨a0, a1⟩ := ang_mem hn (hi.resolve_left h1).1 (hi.resolve_left h1).2
    obtain ⟨b0, b1⟩ := ang_mem hn (hj.resolve_left h2).1 (hj.resolve_left h2).2
    rw [← wallRate_sq, ← wallRate_sq]
    intro h
    have hb : beta q ^ 2 ≠ 0 := by
      have : 0 < beta q := div_pos (by linarith) (by positivity)
      positivity
    have h3 := mul_left_cancel₀ hb h
    have h4 : 2 * ang n i = 2 * ang n j :=
      Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hn0 : (n : ℝ) ≠ 0 := by rw [hn]; positivity
    have h5 : ang n i = ang n j := by linarith
    rw [ang, ang, div_left_inj' hn0, mul_left_inj' Real.pi_ne_zero] at h5
    exact hij (by exact_mod_cast h5)

private theorem evenW_wallState (hn : 2 ≤ n) (q : ℝ) : evenW q (wallState n) = piWeight q (wallState n) := by
  rw [evenW, parity_wallState hn]; ring

private theorem wInner_one (q : ℝ) (hn : 2 ≤ n) :
    wInner (evenW q) (pX n 0) (pX n 0) = sectorZ q (wallState n) := by
  unfold sectorZ
  rw [Finset.sum_filter, parity_wallState hn, wInner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pX_zero, evenW]
  rcases wc_parity_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num

theorem brickworkReturnLower : BrickworkReturnLower := by
  intro n q P hev hn4 hq
  obtain ⟨M, hn⟩ : ∃ M, n = 2 * (M + 1) := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  have hn2 : 2 ≤ n := by omega
  set b := wallState n with hb
  set K := schedKernel q (brickwork n (2 * P + 1)) with hKdef
  set W := piWeight q b with hW
  have hW0 : 0 < W := piWeight_pos hq b
  set s := (range (n / 2)).filter Odd with hsdef
  have hs : ∀ j ∈ s, Odd j ∧ j < M + 1 := by
    intro j hj
    rw [hsdef, mem_filter, mem_range] at hj
    exact ⟨hj.2, by omega⟩
  have hs0 : 0 ∉ s := fun h => by simpa using (hs 0 h).1
  have hs' : ∀ j ∈ insert 0 s, j = 0 ∨ (Odd j ∧ j < M + 1) := fun j hj =>
    (mem_insert.1 hj).imp id (hs j)
  have hZ : wInner (evenW q) (pX n 0) (pX n 0) = (1 + q⁻¹ ^ n) / 2 := by
    rw [evenW_pX hq le_rfl (Nat.zero_le _)]; simp
  have hZ0 : 0 < (1 + q⁻¹ ^ n) / 2 := by positivity
  have hsw : sectorWeight q b = W / ((1 + q⁻¹ ^ n) / 2) := by
    rw [wc_sectorWeight_eq, ← hZ, wInner_one q hn2]
  have hpair : ∀ g : Config n → ℝ, wInner (evenW q) (Pi.single b 1) g = W * g b := by
    intro g
    rw [wInner, Finset.sum_eq_single b]
    · rw [hb, evenW_wallState hn2, ← hb, ← hW, Pi.single_eq_same, mul_one]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (mem_univ b) h
  have hKadj : WAdj (evenW q) K := by
    rw [hKdef, schedKernel_brickwork_odd]
    exact wAdj_alt P (evenW_adj hq 0) (evenW_adj hq 1)
  have hKpos : ∀ f, 0 ≤ wInner (evenW q) f (K.mulVec f) := by
    rw [hKdef, schedKernel_brickwork_odd]
    exact wInner_alt_nonneg (evenW_nonneg hq) P (evenW_adj hq 0) (evenW_adj hq 1)
      (schedKernel_brickLayer_mul_self hq 0) (schedKernel_brickLayer_mul_self hq 1)
  have key := wInner_bessel hKadj hKpos (fam n M q) (fun j => famVal n q j ^ P) (insert 0 s)
    (fun j hj => fam_K hq hn ((hs' j hj).imp id And.left) P)
    (fun i hi j hj hij => wInner_eq_zero_of_eigen (ABA_adj hq)
      (fam_ABA hq hn ((hs' i hi).imp id And.left)) (fam_ABA hq hn ((hs' j hj).imp id And.left))
      (famVal_inj hq hn (hs' i hi) (hs' j hj) hij))
    (fun j hj => by
      unfold fam
      split_ifs with h
      · rw [hZ]; exact hZ0
      · obtain ⟨h1, h2⟩ := (hs' j hj).resolve_left h
        exact (wallAmp_eq hq hn h1 h2).1)
    (Pi.single b 1)
  have hKb : K.mulVec (Pi.single b 1) b = K b b := by simp
  rw [Finset.sum_insert hs0, hpair, hpair, hKb] at key
  have h0 : famVal n q 0 ^ P * ((W * fam n M q 0 b) ^ 2 /
      wInner (evenW q) (fam n M q 0) (fam n M q 0)) = W ^ 2 / ((1 + q⁻¹ ^ n) / 2) := by
    have : fam n M q 0 = pX n 0 := by simp [fam]
    rw [this, hZ, pX_zero]
    simp [famVal]
  have h1 : ∑ j ∈ s, famVal n q j ^ P * (wInner (evenW q) (Pi.single b 1) (fam n M q j) ^ 2 /
      wInner (evenW q) (fam n M q j) (fam n M q j)) =
      W ^ 2 / ((1 + q⁻¹ ^ n) / 2) * wallSum n q (2 * P) := by
    rw [wallSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h2, h3⟩ := hs j hj
    have hj0 : j ≠ 0 := fun h => hs0 (h ▸ hj)
    have h4 : fam n M q j = wallMode n M q (2 * ang n j) := by simp [fam, hj0]
    have h5 : famVal n q j = wallRate n j q ^ 2 := by simp [famVal, hj0]
    obtain ⟨hNpos, hA⟩ := wallAmp_eq hq hn h2 h3
    rw [hpair, h4, h5, hA, ← hb, ← pow_mul]
    field_simp
  rw [h0, h1] at key
  rw [hsw, div_div_eq_mul_div, le_div_iff₀ hW0]
  have h2 : W ^ 2 / ((1 + q⁻¹ ^ n) / 2) + W ^ 2 / ((1 + q⁻¹ ^ n) / 2) * wallSum n q (2 * P) =
      W * (W * (1 + wallSum n q (2 * P))) / ((1 + q⁻¹ ^ n) / 2) := by ring
  rw [h2, div_le_iff₀ hZ0, mul_assoc] at key
  linarith [le_of_mul_le_mul_left key hW0]

/-! ## All depths -/

private theorem schedKernel_nonneg {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (x y : Config n) :
    0 ≤ schedKernel q S x y := by
  induction S generalizing x with
  | nil => rw [wc_schedKernel_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons e S ih =>
    rw [wc_schedKernel_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ (ih z)
    have h1 := piWeight_pos hq x
    have h2 := piWeight_pos hq (e.flip x)
    unfold gateKernel
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- An upper bound on the label chain at depth `T` is at least the wall sum. -/
theorem one_add_wallSum_le_of_le {q c : ℝ} {T : ℕ} (hev : Even n) (hn : 4 ≤ n) (hq : 1 < q)
    (h : ∀ τ, parity (wallState n) = parity τ →
      schedKernel q (brickwork n T) (wallState n) τ ≤ c * sectorWeight q τ) :
    1 + wallSum n q (2 * (T / 2)) ≤ c := by
  have hpos : 0 < sectorWeight q (wallState n) := by
    rw [wc_sectorWeight_eq]; exact div_pos (piWeight_pos hq _) (sectorZ_pos hq _)
  have hret := brickworkReturnLower n q (T / 2) hev hn hq
  refine hret.trans ?_
  rw [div_le_iff₀ hpos]
  rcases Nat.even_or_odd' T with ⟨P, hT | hT⟩
  · have hT2 : 2 * (T / 2) + 1 = T + 1 := by omega
    rw [hT2, brickwork_succ, wc_schedKernel_append, Matrix.mul_apply]
    have hproj := congrFun (congrFun (wc_projPi_mul_sched hq (brickLayer n T)) (wallState n)) (wallState n)
    rw [Matrix.mul_apply] at hproj
    have hpp : projPi q (wallState n) (wallState n) = sectorWeight q (wallState n) := by simp [projPi]
    rw [← hpp, ← hproj, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (schedKernel_nonneg hq _ _ _)
    by_cases hτ : parity (wallState n) = parity τ
    · simpa [projPi, hτ] using h τ hτ
    · rw [sched_parity hq _ hτ]; simp [projPi, hτ]
  · have hT2 : 2 * (T / 2) + 1 = T := by omega
    rw [hT2]
    exact h _ rfl

theorem brickworkRelErrorLower : BrickworkRelErrorLower := by
  intro n q T hev hn hq
  have key : 1 + wallSum n q (2 * (T / 2)) ≤ 1 + relError q (brickwork n T) := by
    refine one_add_wallSum_le_of_le hev hn hq fun τ hτ => ?_
    have hpos : 0 < sectorWeight q τ := by
      rw [wc_sectorWeight_eq]; exact div_pos (piWeight_pos hq _) (sectorZ_pos hq _)
    have h1 := le_ciSup (f := fun p : {p : Config n × Config n // parity p.1 = parity p.2} =>
      |schedKernel q (brickwork n T) p.1.1 p.1.2 / sectorWeight q p.1.2 - 1|)
      (Set.finite_range _).bddAbove ⟨(wallState n, τ), hτ⟩
    have h2 := (le_abs_self _).trans h1
    rw [← div_le_iff₀ hpos]
    change _ ≤ 1 + ⨆ p : {p : Config n × Config n // parity p.1 = parity p.2},
      |schedKernel q (brickwork n T) p.1.1 p.1.2 / sectorWeight q p.1.2 - 1|
    linarith
  linarith

end BlockEquilibration
