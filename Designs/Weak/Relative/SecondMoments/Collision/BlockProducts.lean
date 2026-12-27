import Designs.Weak.Relative.SecondMoments.Collision.BlockRules

/-!
# Signs cost a constant factor per block

`abs_act_blockProd_le`: after any schedule, the value of a product of `k` coloured blocks at any label is at most
`((q+1)/(q-1))^k` times its value at `plus`. A gate maps such a product to a combination, with nonnegative coefficients,
of products with at most as many blocks (rules R1 to R5 of `r2_conjI_prove.md`, proved in `BlockRules.lean`).

`BlockCone.act` extends this from one gate to a schedule, `BlockCone.abs_le` is the bound for one combination, and
`exists_signedProd` writes a product of coloured blocks as a signed product.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

namespace BlockRules

/-! ## Schedules -/

/-- A schedule maps the cone to itself. -/
theorem BlockCone.act (hq : 1 < q) {k : ℕ} (S : List (Gate n)) :
    ∀ {f : Config n → ℝ}, BlockCone q k f → BlockCone q k (Collision.act q S f) := by
  induction S with
  | nil =>
    intro f h
    exact h
  | cons e S ih =>
    intro f h
    have h1 : Collision.act q (e :: S) f = Collision.act q S (gateAvg q e f) := rfl
    rw [h1]
    exact ih (BlockCone.gate hq e h)

/-! ## The value at one label against the value at `plus` -/

theorem abs_charF (R : Finset (Fin n)) (b : Config n) : |charF R b| = 1 := by
  have h1 : |charF R b| * |charF R b| = 1 := by
    rw [abs_mul_abs_self]
    exact charF_mul_self R b
  have h2 : 0 ≤ |charF R b| := abs_nonneg _
  have h3 : (|charF R b| - 1) * (|charF R b| + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · linarith only [h]
  · linarith only [h, h2]

theorem charF_at_plus (R : Finset (Fin n)) : charF R (plus : Config n) = 1 := by
  unfold charF
  refine Finset.prod_eq_one fun i _ => ?_
  simp [plus, spin]

theorem signCost_ge_one (hq : 1 < q) : 1 ≤ signCost q := by
  have h0 : 0 < q - 1 := by linarith
  unfold signCost
  rw [le_div_iff₀ h0]
  linarith

theorem xFactor_empty (q : ℝ) (b : Config n) : xFactor q (∅ : Finset (Fin n)) b = 0 := by
  simp [xFactor, charF]

private theorem ratio_alg {P c : ℝ} (hq : 1 < q) (hP0 : 0 ≤ P) (hP : q * P ≤ 1) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    |c - P| ≤ signCost q * (1 - P) := by
  have h1 : 0 < q - 1 := by linarith only [hq]
  have h4 : |c - P| ≤ 1 + P := abs_le.2 ⟨by linarith only [hc1], by linarith only [hc2, hP0]⟩
  have h5 : 1 + P ≤ signCost q * (1 - P) := by
    unfold signCost
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    have h6 : (q + 1) * (1 - P) - (1 + P) * (q - 1) = 2 * (1 - q * P) := by ring
    linarith only [h6, hP]
  exact h4.trans h5

theorem abs_xFactor_le (hq : 1 < q) (R : Finset (Fin n)) (b : Config n) :
    |xFactor q R b| ≤ signCost q * xFactor q R plus ∧ 0 ≤ xFactor q R (plus : Config n) := by
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, xFactor_empty q b, xFactor_empty q plus, abs_zero, mul_zero]
    exact ⟨le_refl 0, le_refl 0⟩
  · have h0 : 0 < q := by linarith only [hq]
    have hP0 : 0 ≤ q⁻¹ ^ R.card := pow_nonneg (inv_nonneg' hq) _
    have hP1 : q⁻¹ ^ R.card ≤ q⁻¹ :=
      pow_le_of_le_one (inv_nonneg' hq) (inv_le_one' hq) (Finset.card_pos.2 hR).ne'
    have hP2 : q⁻¹ ^ R.card ≤ 1 := hP1.trans (inv_le_one' hq)
    have hP3 : q * q⁻¹ ^ R.card ≤ 1 := by
      have h2 : q * q⁻¹ ^ R.card ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left hP1 h0.le
      have h3 : q * q⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
      exact h2.trans h3.le
    have hplus : xFactor q R (plus : Config n) = 1 - q⁻¹ ^ R.card := by
      unfold xFactor
      rw [charF_at_plus]
    have hb : xFactor q R b = charF R b - q⁻¹ ^ R.card := rfl
    have hc := abs_le.1 (abs_charF R b).le
    rw [hplus, hb]
    exact ⟨ratio_alg hq hP0 hP3 hc.1 hc.2, sub_nonneg.2 hP2⟩

theorem abs_xProd_le (hq : 1 < q) (b : Config n) (L : List (Finset (Fin n))) :
    |xProd q L b| ≤ signCost q ^ L.length * xProd q L plus ∧ 0 ≤ xProd q L (plus : Config n) := by
  have hr : 0 ≤ signCost q := zero_le_one.trans (signCost_ge_one hq)
  induction L with
  | nil =>
    have h : ∀ y : Config n, xProd q [] y = 1 := fun y => by simp [xProd]
    rw [h b, h plus, abs_one, List.length_nil, pow_zero, mul_one]
    exact ⟨le_refl 1, zero_le_one⟩
  | cons R L ih =>
    obtain ⟨h1, h2⟩ := abs_xFactor_le hq R b
    obtain ⟨h3, h4⟩ := ih
    rw [xProd_cons R L b, xProd_cons R L plus, abs_mul, List.length_cons, pow_succ]
    refine ⟨?_, mul_nonneg h2 h4⟩
    calc |xFactor q R b| * |xProd q L b|
        ≤ (signCost q * xFactor q R plus) * (signCost q ^ L.length * xProd q L plus) :=
          mul_le_mul h1 h3 (abs_nonneg _) (mul_nonneg hr h2)
      _ = signCost q ^ L.length * signCost q * (xFactor q R plus * xProd q L plus) := by ring

/-- The value of a combination of products of at most `k` blocks at any label is at most `((q+1)/(q-1))^k` times its
value at `plus`. -/
theorem BlockCone.abs_le (hq : 1 < q) {k : ℕ} {f : Config n → ℝ} (h : BlockCone q k f) (b : Config n) :
    |f b| ≤ signCost q ^ k * f plus := by
  induction h with
  | mk C L hL hk =>
    obtain ⟨h1, h2⟩ := abs_xProd_le hq b L
    have h3 : signCost q ^ L.length ≤ signCost q ^ k := pow_le_pow_right₀ (signCost_ge_one hq) hk
    rw [signedProd_eq C L b, signedProd_eq C L plus, abs_mul, abs_charF, charF_at_plus, one_mul, one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 h2)
  | @add f g _ _ ihf ihg =>
    rw [Pi.add_apply, Pi.add_apply, mul_add]
    exact (abs_add_le (f b) (g b)).trans (add_le_add ihf ihg)
  | @smul c hc f _ ihf =>
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    calc c * |f b| ≤ c * (signCost q ^ k * f plus) := mul_le_mul_of_nonneg_left ihf hc
      _ = signCost q ^ k * (c * f plus) := by ring

/-! ## Coloured blocks -/

theorem blockProd_cons (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n))) (x : Config n) :
    blockProd q (p :: L) x = factor q p.1 p.2 x * blockProd q L x := by
  simp only [blockProd, List.map_cons, List.prod_cons]

/-- `1 - q^{-|R|} χ_R = χ_R (χ_R - q^{-|R|})`. -/
theorem zFactor_eq (R : Finset (Fin n)) (x : Config n) : zFactor q R x = charF R x * xFactor q R x := by
  have h := charF_mul_self R x
  unfold zFactor xFactor
  linear_combination (-1 : ℝ) * h

/-- A product of coloured blocks is the product of the factors `χ_R - q^{-|R|}` of all blocks times the character of the
union of the blocks of colour `false`. -/
theorem exists_signedProd (L : List (Bool × Finset (Fin n))) (hd : L.Pairwise fun p p' => Disjoint p.2 p'.2) :
    ∃ C : Finset (Fin n), (∀ i ∈ C, ∃ p ∈ L, i ∈ p.2) ∧
      ∀ x, blockProd q L x = signedProd q C (L.map Prod.snd) x := by
  induction L with
  | nil =>
    refine ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i), fun x => ?_⟩
    simp [blockProd, signedProd, xProd, charF]
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hd
    obtain ⟨C, hC, hf⟩ := ih h2
    obtain ⟨c, R⟩ := p
    have hs : ∀ (D : Finset (Fin n)) (x : Config n), signedProd q D (((c, R) :: L).map Prod.snd) x =
        charF D x * (xFactor q R x * xProd q (L.map Prod.snd) x) := fun D x => by
      rw [List.map_cons]
      exact signedProd_cons D R (L.map Prod.snd) x
    cases c with
    | true =>
      refine ⟨C, fun i hi => ?_, fun x => ?_⟩
      · obtain ⟨p', hp', hi'⟩ := hC i hi
        exact ⟨p', List.mem_cons.2 (Or.inr hp'), hi'⟩
      · have h3 : factor q true R x = xFactor q R x := by simp [factor]
        have h4 : blockProd q ((true, R) :: L) x = factor q true R x * blockProd q L x := blockProd_cons (true, R) L x
        rw [hs C x, h4, h3, hf x, signedProd_eq]
        ring
    | false =>
      have hdis : Disjoint R C := Finset.disjoint_left.2 fun i hi hiC => by
        obtain ⟨p', hp', hi'⟩ := hC i hiC
        exact Finset.disjoint_left.1 (h1 p' hp') hi hi'
      refine ⟨R ∪ C, fun i hi => ?_, fun x => ?_⟩
      · rcases Finset.mem_union.1 hi with h | h
        · exact ⟨(false, R), List.mem_cons.2 (Or.inl rfl), h⟩
        · obtain ⟨p', hp', hi'⟩ := hC i h
          exact ⟨p', List.mem_cons.2 (Or.inr hp'), hi'⟩
      · have h3 : factor q false R x = zFactor q R x := by simp [factor]
        have h4 : blockProd q ((false, R) :: L) x = factor q false R x * blockProd q L x :=
          blockProd_cons (false, R) L x
        have h5 : charF (R ∪ C) x = charF R x * charF C x := Finset.prod_union hdis
        rw [hs (R ∪ C) x, h4, h3, hf x, signedProd_eq, zFactor_eq, h5]
        ring

end BlockRules

open BlockRules in
/-- Theorem 1 of `r2_conjI_prove.md`. The blocks may be empty and need not cover all sites. -/
theorem abs_act_blockProd_le (hq : 1 < q) (S : List (Gate n)) (L : List (Bool × Finset (Fin n)))
    (hd : L.Pairwise fun p p' => Disjoint p.2 p'.2) (b : Config n) :
    |act q S (blockProd q L) b| ≤ signCost q ^ L.length * act q S (blockProd q L) plus := by
  obtain ⟨C, -, hf⟩ := exists_signedProd (q := q) L hd
  have hf' : blockProd q L = signedProd q C (L.map Prod.snd) := funext hf
  have hp : (L.map Prod.snd).Pairwise Disjoint := List.pairwise_map.2 hd
  have hk : (L.map Prod.snd).length ≤ L.length := by rw [List.length_map]
  have h : BlockCone q L.length (blockProd q L) := by
    rw [hf']
    exact BlockCone.mk C (L.map Prod.snd) hp hk
  exact BlockCone.abs_le hq (BlockCone.act hq S h) b

end BlockEquilibration.Collision

end
