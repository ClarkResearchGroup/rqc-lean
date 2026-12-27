import Misc.Designs.Sharpenings.SlowestGraphWeak.CharMean

/-!
# One gate: the loss of blocks, and the weight of single sites

Two inequalities for one gate on a random edge, `g = 1 - eta q`.

* Blocks. A gate between two blocks lowers the mean number of blocks by at least `g`, up to a term that is the change of
  the function `siteSum`. So the total correction over many gates telescopes.
* Sets. `siteInd x` is the indicator of the sets of sites that contain `x` and are not the set of all sites. Under the
  chain on sets its values decay with the factor `1 - g/E` per gate, if one sums over the starting sets `{y}`.

The two halves of this file are independent of each other; the second half does not use `CharMean.lean`.

## Main results

* `edgeMean_parts_le`: the mean number of blocks after one gate.
* `singleSum_siteInd_le`: the decay of `siteInd x`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (gateAct)

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## The loss of blocks -/

/-- The coefficient `q / (q + 1)²` of the correction. -/
def lossConst (q : ℝ) : ℝ := q / (q + 1) ^ 2

theorem lossConst_nonneg (hq : 1 < q) : 0 ≤ lossConst q := by
  unfold lossConst
  exact div_nonneg (by linarith only [hq]) (sq_nonneg (q + 1))

/-- The two relations between the coefficients, with `r = 1/q`. -/
private theorem coeff_relations {q r η c : ℝ} (hD : (q + 1) ^ 2 ≠ 0) (hi : q * r = 1) (hη : η * (q ^ 2 + 1) = 2 * q)
    (hc : c * (q + 1) ^ 2 = q) :
    η * (1 + r ^ 2) = 2 * r ∧ c * (1 + r ^ 2 - 2 * η * r) = (1 - η) * r := by
  constructor
  · linear_combination r ^ 2 * hη + (2 * r - η * (q * r + 1)) * hi
  · refine mul_right_cancel₀ hD ?_
    linear_combination (1 + r ^ 2 - 2 * η * r) * hc + r * hη + (r - q) * hi

/-- The identity behind `merge_loss`. The two blocks have the factors `1 + s r A` and `1 + t r B`. -/
private theorem loss_algebra {r η c : ℝ} (H1 : η * (1 + r ^ 2) = 2 * r)
    (H2 : c * (1 + r ^ 2 - 2 * η * r) = (1 - η) * r) (A B R s t : ℝ) :
    (1 - η) * ((1 + s * (r * A)) * (1 + t * (r * B)) * R) =
      (1 - η) / 2 * ((1 + 1) * (1 + s * t * (r * A * (r * B))) * R) +
        c * ((r + s * A) * (1 + t * (r * B)) * R + (1 + s * (r * A)) * (r + t * B) * R -
          η * ((1 + s * (r * A)) * (1 + t * (r * B)) * R + (r + s * A) * (r + t * B) * R)) := by
  linear_combination c * (1 + s * A * (t * B)) * R * H1 - (s * A + t * B) * R * H2

private theorem card_sdiff_inter (S F : Finset (Fin n)) : (F \ S).card + (S ∩ F).card = F.card := by
  rw [Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter F S

/-- The factor of a block that contains one site of `S`. -/
private theorem factor_one (q s : ℝ) {S F : Finset (Fin n)} {m : ℕ} (h : (S ∩ F).card = 1) (hF : F.card = m + 1) :
    q⁻¹ ^ (S ∩ F).card + s * q⁻¹ ^ (F \ S).card = q⁻¹ + s * q⁻¹ ^ m := by
  have h1 := card_sdiff_inter S F
  have h2 : (F \ S).card = m := by omega
  rw [h, h2, pow_one]

/-- The factor of a block that contains no site of `S`. -/
private theorem factor_zero (q s : ℝ) {S F : Finset (Fin n)} {m : ℕ} (h : (S ∩ F).card = 0) (hF : F.card = m) :
    q⁻¹ ^ (S ∩ F).card + s * q⁻¹ ^ (F \ S).card = 1 + s * q⁻¹ ^ m := by
  have h1 := card_sdiff_inter S F
  have h2 : (F \ S).card = m := by omega
  rw [h, h2, pow_zero]

/-- `charMean` for a set inside two blocks: the factors of the two blocks and the rest, which is the rest of `h`. -/
private theorem charMean_split (q : ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) (S : Finset (Fin n))
    (hS : ∀ s ∈ S, X.l s = a ∨ X.l s = b) :
    charMean q S X = (q⁻¹ ^ (S ∩ X.fib a).card + spin (X.t a) * q⁻¹ ^ (X.fib a \ S).card) *
      (q⁻¹ ^ (S ∩ X.fib b).card + spin (X.t b) * q⁻¹ ^ (X.fib b \ S).card) *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X a b := by
  unfold charMean SLab.Pr
  rw [WeakRelativeLower.prod_univ_split_two _ hab]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hk
  have h3 : k ≠ a := (Finset.mem_erase.1 h2).1
  have hd : S ∩ X.fib k = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_inter.1 hs
    have h4 : X.l s = k := SLab.mem_fib.1 hs2
    rcases hS s hs1 with h5 | h5
    · exact h3 (h4.symm.trans h5)
    · exact h1 (h4.symm.trans h5)
  have hc : (S ∩ X.fib k).card = 0 := by rw [hd, Finset.card_empty]
  exact factor_zero q (spin (X.t k)) hc rfl

/-- `charMean` for the two ends `u`, `v` of a gate between two blocks, and for the pair. -/
private theorem charMean_ends (q : ℝ) (X : SLab n) {u v : Fin n} (h : X.l u ≠ X.l v) {m m' : ℕ}
    (ha : (X.fib (X.l u)).card = m + 1) (hb : (X.fib (X.l v)).card = m' + 1) :
    charMean q {u} X = (q⁻¹ + spin (X.t (X.l u)) * q⁻¹ ^ m) * (1 + spin (X.t (X.l v)) * q⁻¹ ^ (m' + 1)) *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X (X.l u) (X.l v) ∧
      charMean q {v} X = (1 + spin (X.t (X.l u)) * q⁻¹ ^ (m + 1)) * (q⁻¹ + spin (X.t (X.l v)) * q⁻¹ ^ m') *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X (X.l u) (X.l v) ∧
      charMean q {u, v} X = (q⁻¹ + spin (X.t (X.l u)) * q⁻¹ ^ m) * (q⁻¹ + spin (X.t (X.l v)) * q⁻¹ ^ m') *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X (X.l u) (X.l v) := by
  have hu : u ∈ X.fib (X.l u) := SLab.mem_fib.2 rfl
  have hv : v ∈ X.fib (X.l v) := SLab.mem_fib.2 rfl
  have huv : u ∉ X.fib (X.l v) := fun h' => h (SLab.mem_fib.1 h')
  have hvu : v ∉ X.fib (X.l u) := fun h' => h (SLab.mem_fib.1 h').symm
  have i1 : ({u} : Finset (Fin n)) ∩ X.fib (X.l u) = {u} := by
    ext s
    rw [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, by rw [h1]; exact hu⟩⟩
  have i2 : ({u} : Finset (Fin n)) ∩ X.fib (X.l v) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton_left.2 huv)
  have i3 : ({v} : Finset (Fin n)) ∩ X.fib (X.l u) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton_left.2 hvu)
  have i4 : ({v} : Finset (Fin n)) ∩ X.fib (X.l v) = {v} := by
    ext s
    rw [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, by rw [h1]; exact hv⟩⟩
  have i5 : ({u, v} : Finset (Fin n)) ∩ X.fib (X.l u) = {u} := by
    ext s
    constructor
    · intro h0
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h0
      rcases Finset.mem_insert.1 h1 with h3 | h3
      · exact Finset.mem_singleton.2 h3
      · rw [Finset.mem_singleton.1 h3] at h2
        exact absurd h2 hvu
    · intro h0
      rw [Finset.mem_singleton.1 h0]
      exact Finset.mem_inter.2 ⟨Finset.mem_insert_self u {v}, hu⟩
  have i6 : ({u, v} : Finset (Fin n)) ∩ X.fib (X.l v) = {v} := by
    ext s
    constructor
    · intro h0
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h0
      rcases Finset.mem_insert.1 h1 with h3 | h3
      · rw [h3] at h2
        exact absurd h2 huv
      · exact h3
    · intro h0
      rw [Finset.mem_singleton.1 h0]
      exact Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hv⟩
  have k1 : (({u} : Finset (Fin n)) ∩ X.fib (X.l u)).card = 1 := by rw [i1, Finset.card_singleton]
  have k2 : (({u} : Finset (Fin n)) ∩ X.fib (X.l v)).card = 0 := by rw [i2, Finset.card_empty]
  have k3 : (({v} : Finset (Fin n)) ∩ X.fib (X.l u)).card = 0 := by rw [i3, Finset.card_empty]
  have k4 : (({v} : Finset (Fin n)) ∩ X.fib (X.l v)).card = 1 := by rw [i4, Finset.card_singleton]
  have k5 : (({u, v} : Finset (Fin n)) ∩ X.fib (X.l u)).card = 1 := by rw [i5, Finset.card_singleton]
  have k6 : (({u, v} : Finset (Fin n)) ∩ X.fib (X.l v)).card = 1 := by rw [i6, Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rw [charMean_split q X h {u} fun s hs => Or.inl (congrArg X.l (Finset.mem_singleton.1 hs)),
      factor_one q (spin (X.t (X.l u))) k1 ha, factor_zero q (spin (X.t (X.l v))) k2 hb]
  · rw [charMean_split q X h {v} fun s hs => Or.inr (congrArg X.l (Finset.mem_singleton.1 hs)),
      factor_zero q (spin (X.t (X.l u))) k3 ha, factor_one q (spin (X.t (X.l v))) k4 hb]
  · have hS : ∀ s ∈ ({u, v} : Finset (Fin n)), X.l s = X.l u ∨ X.l s = X.l v := fun s hs =>
      (Finset.mem_insert.1 hs).imp (fun h1 => congrArg X.l h1) fun h1 => congrArg X.l (Finset.mem_singleton.1 h1)
    rw [charMean_split q X h {u, v} hS, factor_one q (spin (X.t (X.l u))) k5 ha,
      factor_one q (spin (X.t (X.l v))) k6 hb]

/-- The weight of the merged state, up to the change of `siteSum`. -/
private theorem merge_loss (hq : 1 < q) (e : Edge n) (X : SLab n) (h : X.l e.1.1 ≠ X.l e.1.2) :
    (1 - eta q) * X.h q = (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q +
      lossConst q * (siteSum q X - gateMean q (siteSum q) e X) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q + 1 := by linarith only [hq]
  have hD : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq1.ne'
  have hD' : q ^ 2 + 1 ≠ 0 := by positivity
  have hη : eta q * (q ^ 2 + 1) = 2 * q := by
    unfold eta
    exact div_mul_cancel₀ _ hD'
  have hc : lossConst q * (q + 1) ^ 2 = q := by
    unfold lossConst
    exact div_mul_cancel₀ _ hD
  obtain ⟨H1, H2⟩ := coeff_relations hD (mul_inv_cancel₀ hq0.ne') hη hc
  obtain ⟨m, m', -, hca, hcb, hX, hM, -, -⟩ :=
    SLab.h_forms (q := q) X (toGate e) (a := X.l e.1.1) (b := X.l e.1.2) rfl rfl h
  obtain ⟨hu, hv, huv⟩ := charMean_ends q X h hca hcb
  have p1 : q⁻¹ ^ (m + 1) = q⁻¹ * q⁻¹ ^ m := pow_succ' _ _
  have p1' : q⁻¹ ^ (m' + 1) = q⁻¹ * q⁻¹ ^ m' := pow_succ' _ _
  have p2 : q⁻¹ ^ (m + 1 + (m' + 1)) = q⁻¹ * q⁻¹ ^ m * (q⁻¹ * q⁻¹ ^ m') := by
    rw [pow_add q⁻¹ (m + 1) (m' + 1), p1, p1']
  have hs : spin true = 1 := by simp [spin]
  have hX' : X.h q = (1 + spin (X.t (X.l e.1.1)) * (q⁻¹ * q⁻¹ ^ m)) *
      (1 + spin (X.t (X.l e.1.2)) * (q⁻¹ * q⁻¹ ^ m')) *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X (X.l e.1.1) (X.l e.1.2) := by
    rw [← p1, ← p1']
    exact hX
  have hM' : (X.merge (X.l e.1.1) (X.l e.1.2)).h q = (1 + 1) *
      (1 + spin (X.t (X.l e.1.1)) * spin (X.t (X.l e.1.2)) * (q⁻¹ * q⁻¹ ^ m * (q⁻¹ * q⁻¹ ^ m'))) *
        SLab.Pr (fun F => q⁻¹ ^ F.card) X (X.l e.1.1) (X.l e.1.2) := by
    rw [hM, SLab.spin_beq, p2, pow_zero, hs, mul_one]
  rw [siteSum_sub_gateMean hq e X, hu, hv, huv, p1, p1', hX', hM']
  exact loss_algebra H1 H2 _ _ _ _ _

private theorem parts_move_le (X : SLab n) (i j : Fin n) : (X.move i (X.l j)).parts ≤ X.parts := by
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk
  by_cases h : s = i
  · simp [SLab.move, h]
  · simp [SLab.move, h]

/-- **The loss of blocks at one gate** between two different blocks. A merge lowers the number of blocks by one and a
move does not raise it, so the mean number of blocks falls by at least the weight of the merge. By `merge_loss` this
weight is `1 - eta q` up to the change of `siteSum`. -/
theorem gateMean_parts_le (hq : 2 ≤ q) (e : Edge n) (X : SLab n) (h : X.l e.1.1 ≠ X.l e.1.2) :
    gateMean q (fun Y => (Y.parts : ℝ) * Y.h q) e X ≤
      ((X.parts : ℝ) - (1 - eta q)) * X.h q + lossConst q * (siteSum q X - gateMean q (siteSum q) e X) := by
  have hq1 : 1 < q := by linarith only [hq]
  have hη : 0 ≤ eta q / 2 := (half_pos (zero_lt_eta hq1)).le
  have hG : gateMean q (fun Y : SLab n => (Y.parts : ℝ) * Y.h q) e X =
      (1 - eta q) / 2 * (((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) * (X.merge (X.l e.1.1) (X.l e.1.2)).h q) +
        eta q / 2 * (((X.move e.1.1 (X.l e.1.2)).parts : ℝ) * (X.move e.1.1 (X.l e.1.2)).h q) +
        eta q / 2 * (((X.move e.1.2 (X.l e.1.1)).parts : ℝ) * (X.move e.1.2 (X.l e.1.1)).h q) := by
    unfold gateMean
    exact ite_eq_right h
  have p1 : (X.merge (X.l e.1.1) (X.l e.1.2)).parts + 1 = X.parts := SLab.parts_merge X (toGate e) h
  have p1R : ((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) + 1 = X.parts := by exact_mod_cast p1
  have p2 : ((X.move e.1.1 (X.l e.1.2)).parts : ℝ) ≤ X.parts := Nat.cast_le.2 (parts_move_le X e.1.1 e.1.2)
  have p3 : ((X.move e.1.2 (X.l e.1.1)).parts : ℝ) ≤ X.parts := Nat.cast_le.2 (parts_move_le X e.1.2 e.1.1)
  have s1 : (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q +
      eta q / 2 * (X.move e.1.1 (X.l e.1.2)).h q + eta q / 2 * (X.move e.1.2 (X.l e.1.1)).h q = X.h q :=
    SLab.h_split hq1 X (toGate e) h
  have w2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right p2 (SLab.h_nonneg hq1 (X.move e.1.1 (X.l e.1.2)))) hη
  have w3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right p3 (SLab.h_nonneg hq1 (X.move e.1.2 (X.l e.1.1)))) hη
  have hid := merge_loss hq1 e X h
  rw [hG]
  generalize (X.merge (X.l e.1.1) (X.l e.1.2)).h q = hm at *
  generalize (X.move e.1.1 (X.l e.1.2)).h q = h2 at *
  generalize (X.move e.1.2 (X.l e.1.1)).h q = h3 at *
  generalize lossConst q * (siteSum q X - gateMean q (siteSum q) e X) = D at *
  have e1 : (1 - eta q) / 2 * (((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) * hm) =
      (1 - eta q) / 2 * ((X.parts : ℝ) * hm) - (1 - eta q) / 2 * hm := by
    linear_combination (1 - eta q) / 2 * hm * p1R
  have e2 : (1 - eta q) / 2 * ((X.parts : ℝ) * hm) + eta q / 2 * ((X.parts : ℝ) * h2) +
      eta q / 2 * ((X.parts : ℝ) * h3) = (X.parts : ℝ) * X.h q := by
    linear_combination (X.parts : ℝ) * s1
  have e3 : ((X.parts : ℝ) - (1 - eta q)) * X.h q = (X.parts : ℝ) * X.h q - (1 - eta q) * X.h q := sub_mul _ _ _
  rw [e1, e3]
  linarith only [w2, w3, e2, hid]

/-- **The loss of blocks at a random gate.** Average of `gateMean_parts_le`; for a gate inside a block both sides are
equal, without the term `1 - eta q`. Only `0 ≤ w` and `∑ e, w e = 1` are used. -/
theorem edgeMean_parts_le (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (X : SLab n) :
    edgeMean q w (fun Y => (Y.parts : ℝ) * Y.h q) X ≤
      ((X.parts : ℝ) - (1 - eta q) * crossWeight w X.l) * X.h q +
        lossConst q * (siteSum q X - edgeMean q w (siteSum q) X) := by
  have hgate : ∀ e : Edge n, gateMean q (fun Y : SLab n => (Y.parts : ℝ) * Y.h q) e X ≤
      ((X.parts : ℝ) - (1 - eta q) * (if X.l e.1.1 = X.l e.1.2 then 0 else 1)) * X.h q +
        lossConst q * (siteSum q X - gateMean q (siteSum q) e X) := by
    intro e
    by_cases h : X.l e.1.1 = X.l e.1.2
    · have hG : gateMean q (fun Y : SLab n => (Y.parts : ℝ) * Y.h q) e X = (X.parts : ℝ) * X.h q := by
        unfold gateMean
        exact ite_eq_left h
      have hS : gateMean q (siteSum q) e X = siteSum q X := by
        unfold gateMean
        exact ite_eq_left h
      rw [hG, hS, ite_eq_left h]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h, mul_one]
      exact gateMean_parts_le hq e X h
  have h2 : edgeMean q w (fun Y => (Y.parts : ℝ) * Y.h q) X ≤
      ∑ e, w e * (((X.parts : ℝ) - (1 - eta q) * (if X.l e.1.1 = X.l e.1.2 then 0 else 1)) * X.h q +
        lossConst q * (siteSum q X - gateMean q (siteSum q) e X)) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hgate e) (h0 e)
  have h3 : ∑ e, w e * (((X.parts : ℝ) - (1 - eta q) * (if X.l e.1.1 = X.l e.1.2 then 0 else 1)) * X.h q +
        lossConst q * (siteSum q X - gateMean q (siteSum q) e X)) =
      ((X.parts : ℝ) * X.h q + lossConst q * siteSum q X) * ∑ e, w e -
        (1 - eta q) * X.h q * ∑ e, (w e * if X.l e.1.1 = X.l e.1.2 then 0 else 1) -
          lossConst q * ∑ e, w e * gateMean q (siteSum q) e X := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have h4 : edgeMean q w (siteSum q) X = ∑ e, w e * gateMean q (siteSum q) e X := rfl
  have h5 : crossWeight w X.l = ∑ e, (w e * if X.l e.1.1 = X.l e.1.2 then 0 else 1) := rfl
  refine h2.trans (le_of_eq ?_)
  rw [h3, h1, ← h4, ← h5]
  ring

/-! ## The weight of single sites -/

/-- The indicator of the sets that contain `x` and are not the set of all sites. -/
def siteInd (x : Fin n) (S : Finset (Fin n)) : ℝ := if x ∈ S ∧ S ≠ univ then 1 else 0

/-- The total weight of the edges with ends `x` and `y`, in both directions. -/
def pairWeight (w : Edge n → ℝ) (x y : Fin n) : ℝ :=
  ∑ e, w e * if (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) then 1 else 0

/-- The sum over the single sites `y` of the value at `{y}` after `j` gates of the chain on sets. -/
def singleSum (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (f : Finset (Fin n) → ℝ) : ℝ := ∑ y, (setMean q w)^[j] f {y}

private theorem siteInd_mem {x : Fin n} {S : Finset (Fin n)} (h : x ∈ S) (hS : S ≠ univ) : siteInd x S = 1 :=
  ite_eq_left ⟨h, hS⟩

private theorem siteInd_notMem {x : Fin n} {S : Finset (Fin n)} (h : x ∉ S) : siteInd x S = 0 :=
  ite_eq_right fun h' => h h'.1

private theorem siteInd_nonneg (x : Fin n) (S : Finset (Fin n)) : 0 ≤ siteInd x S := by
  unfold siteInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem siteInd_le_one (x : Fin n) (S : Finset (Fin n)) : siteInd x S ≤ 1 := by
  unfold siteInd
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-! ### Sums over the single sites -/

private theorem iterate_setMean_mono (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) (j : ℕ) :
    ∀ f f' : Finset (Fin n) → ℝ, (∀ S, f S ≤ f' S) → ∀ S, (setMean q w)^[j] f S ≤ (setMean q w)^[j] f' S := by
  induction j with
  | zero => exact fun _ _ h S => h S
  | succ j ih =>
    intro f f' h S
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (setMean q w f) (setMean q w f') (fun B => setMean_mono hq h0 h B) S

private theorem iterate_setMean_sum (q : ℝ) (w : Edge n → ℝ) (j : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ∀ (F : ι → Finset (Fin n) → ℝ) (S : Finset (Fin n)),
      (setMean q w)^[j] (fun B => ∑ i ∈ s, c i * F i B) S = ∑ i ∈ s, c i * (setMean q w)^[j] (F i) S := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro F S
    have h1 : setMean q w (fun B => ∑ i ∈ s, c i * F i B) = fun B => ∑ i ∈ s, c i * setMean q w (F i) B :=
      funext fun B => setMean_sum q w s c F B
    have h2 : (setMean q w)^[j] (fun B => ∑ i ∈ s, c i * setMean q w (F i) B) S =
        ∑ i ∈ s, c i * (setMean q w)^[j] (setMean q w (F i)) S := ih (fun i => setMean q w (F i)) S
    have h3 : ∑ i ∈ s, c i * (setMean q w)^[j + 1] (F i) S =
        ∑ i ∈ s, c i * (setMean q w)^[j] (setMean q w (F i)) S :=
      sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply]
    rw [h3, ← h2, ← h1, Function.iterate_succ_apply]

/-- `singleSum` is monotone in the function, because one gate is. -/
theorem singleSum_mono (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) (j : ℕ) {f f' : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ f' S) :
    singleSum q w j f ≤ singleSum q w j f' := by
  unfold singleSum
  exact sum_le_sum fun y _ => iterate_setMean_mono hq h0 j f f' h {y}

/-- `singleSum` of a finite linear combination. -/
theorem singleSum_sum (q : ℝ) (w : Edge n → ℝ) (j : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) :
    singleSum q w j (fun B => ∑ i ∈ s, c i * F i B) = ∑ i ∈ s, c i * singleSum q w j (F i) := by
  unfold singleSum
  calc ∑ y : Fin n, (setMean q w)^[j] (fun B => ∑ i ∈ s, c i * F i B) {y}
      = ∑ y : Fin n, ∑ i ∈ s, c i * (setMean q w)^[j] (F i) {y} :=
        sum_congr rfl fun y _ => iterate_setMean_sum q w j s c F {y}
    _ = ∑ i ∈ s, ∑ y : Fin n, c i * (setMean q w)^[j] (F i) {y} := sum_comm
    _ = ∑ i ∈ s, c i * ∑ y : Fin n, (setMean q w)^[j] (F i) {y} := sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-! ### The other end of an edge -/

/-- `1` if the ends of `e` are `x` and `y`, otherwise `0`. -/
private def pairInd (e : Edge n) (x y : Fin n) : ℝ :=
  if (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) then 1 else 0

/-- The value of `F` at the other end of `e` if `x` is an end of `e`, otherwise `0`. -/
private def endSum (e : Edge n) (x : Fin n) (F : Fin n → ℝ) : ℝ := ∑ y, pairInd e x y * F y

private theorem pairInd_nonneg (e : Edge n) (x y : Fin n) : 0 ≤ pairInd e x y := by
  unfold pairInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem endSum_nonneg (e : Edge n) (x : Fin n) {F : Fin n → ℝ} (hF : ∀ y, 0 ≤ F y) : 0 ≤ endSum e x F := by
  unfold endSum
  exact sum_nonneg fun y _ => mul_nonneg (pairInd_nonneg e x y) (hF y)

private theorem endSum_fst {e : Edge n} {x : Fin n} (h : e.1.1 = x) (F : Fin n → ℝ) : endSum e x F = F e.1.2 := by
  have h0 : ∀ y, y ≠ e.1.2 → pairInd e x y = 0 := by
    intro y hy
    unfold pairInd
    refine ite_eq_right ?_
    rintro (⟨-, h2⟩ | ⟨-, h2⟩)
    · exact hy h2.symm
    · exact e.2 (h.trans h2.symm)
  have h1 : pairInd e x e.1.2 = 1 := ite_eq_left (Or.inl ⟨h, rfl⟩)
  have h2 : ∑ y, pairInd e x y * F y = pairInd e x e.1.2 * F e.1.2 :=
    Finset.sum_eq_single e.1.2 (fun y _ hy => by rw [h0 y hy, zero_mul]) fun h' => absurd (Finset.mem_univ _) h'
  unfold endSum
  rw [h2, h1, one_mul]

private theorem endSum_snd {e : Edge n} {x : Fin n} (h : e.1.2 = x) (F : Fin n → ℝ) : endSum e x F = F e.1.1 := by
  have h0 : ∀ y, y ≠ e.1.1 → pairInd e x y = 0 := by
    intro y hy
    unfold pairInd
    refine ite_eq_right ?_
    rintro (⟨h2, -⟩ | ⟨h2, -⟩)
    · exact e.2 (h2.trans h.symm)
    · exact hy h2.symm
  have h1 : pairInd e x e.1.1 = 1 := ite_eq_left (Or.inr ⟨rfl, h⟩)
  have h2 : ∑ y, pairInd e x y * F y = pairInd e x e.1.1 * F e.1.1 :=
    Finset.sum_eq_single e.1.1 (fun y _ hy => by rw [h0 y hy, zero_mul]) fun h' => absurd (Finset.mem_univ _) h'
  unfold endSum
  rw [h2, h1, one_mul]

private theorem endSum_none {e : Edge n} {x : Fin n} (h1 : e.1.1 ≠ x) (h2 : e.1.2 ≠ x) (F : Fin n → ℝ) :
    endSum e x F = 0 := by
  have h0 : ∀ y, pairInd e x y = 0 := by
    intro y
    unfold pairInd
    refine ite_eq_right ?_
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h1 h
    · exact h2 h
  unfold endSum
  exact sum_eq_zero fun y _ => by rw [h0 y, zero_mul]

private theorem sum_pairWeight_mul (w : Edge n → ℝ) (x : Fin n) (F : Fin n → ℝ) :
    ∑ y, pairWeight w x y * F y = ∑ e, w e * endSum e x F := by
  have h1 : ∀ y, pairWeight w x y * F y = ∑ e, w e * (pairInd e x y * F y) := by
    intro y
    have h2 : pairWeight w x y = ∑ e, w e * pairInd e x y := rfl
    rw [h2, sum_mul]
    exact sum_congr rfl fun e _ => mul_assoc _ _ _
  have h3 : ∀ e : Edge n, w e * endSum e x F = ∑ y, w e * (pairInd e x y * F y) := by
    intro e
    unfold endSum
    exact mul_sum _ _ _
  calc ∑ y, pairWeight w x y * F y = ∑ y, ∑ e, w e * (pairInd e x y * F y) := sum_congr rfl fun y _ => h1 y
    _ = ∑ e, ∑ y, w e * (pairInd e x y * F y) := sum_comm
    _ = ∑ e, w e * endSum e x F := sum_congr rfl fun e _ => (h3 e).symm

private theorem sum_pairWeight (w : Edge n → ℝ) (x : Fin n) :
    ∑ y, pairWeight w x y = ∑ e, w e * endSum e x (fun _ => 1) := by
  rw [← sum_pairWeight_mul w x (fun _ => 1)]
  exact sum_congr rfl fun y _ => (mul_one _).symm

private theorem pairWeight_nonneg (h0 : ∀ e, 0 ≤ w e) (x y : Fin n) : 0 ≤ pairWeight w x y := by
  have h2 : pairWeight w x y = ∑ e, w e * pairInd e x y := rfl
  rw [h2]
  exact sum_nonneg fun e _ => mul_nonneg (h0 e) (pairInd_nonneg e x y)

/-- For each edge at most one `y` counts, and only if `x` is an end. -/
theorem sum_pairWeight_le (h : IsEdgeLaw w E) (x : Fin n) : ∑ y, pairWeight w x y ≤ 1 := by
  have h1 : ∀ e : Edge n, endSum e x (fun _ => 1) ≤ 1 := by
    intro e
    by_cases a : e.1.1 = x
    · exact (endSum_fst a fun _ => 1).le
    · by_cases b : e.1.2 = x
      · exact (endSum_snd b fun _ => 1).le
      · exact (endSum_none a b fun _ => 1).le.trans zero_le_one
  rw [sum_pairWeight w x]
  calc ∑ e, w e * endSum e x (fun _ => 1) ≤ ∑ e, w e :=
        sum_le_sum fun e _ => mul_le_of_le_one_right (h.nonneg e) (h1 e)
    _ = 1 := h.sum_eq_one

/-! ### One gate on a set -/

private theorem mem_pullback_iff (A : Finset (Fin n)) (u v x : Fin n) : x ∈ pullback A u v ↔ relabel u v x ∈ A :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

private theorem pullback_of_mem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∈ A) : pullback A u v = insert u A := by
  ext x
  rw [mem_pullback_iff, Finset.mem_insert, relabel]
  by_cases hx : x = u
  · rw [hx, Function.update_self]
    exact iff_of_true hv (Or.inl rfl)
  · rw [Function.update_of_ne hx, id]
    exact (or_iff_right hx).symm

private theorem pullback_of_notMem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∉ A) : pullback A u v = A.erase u := by
  ext x
  rw [mem_pullback_iff, Finset.mem_erase, relabel]
  by_cases hx : x = u
  · rw [hx, Function.update_self]
    exact iff_of_false hv fun h => h.1 rfl
  · rw [Function.update_of_ne hx, id]
    exact (and_iff_right hx).symm

/-- One gate with exactly one end in `S`: the other end is added, or the end is removed. -/
private theorem gateAct_cross (q : ℝ) {e : Edge n} {S : Finset (Fin n)} (hc : Crosses S (e.1.1, e.1.2))
    (f : Finset (Fin n) → ℝ) :
    gateAct q e f S = eta q / 2 * (f (insert e.1.1 (insert e.1.2 S)) + f ((S.erase e.1.1).erase e.1.2)) := by
  by_cases hi : e.1.1 ∈ S
  · have hj : e.1.2 ∉ S := fun h' => hc (iff_of_true hi h')
    have h1 : insert e.1.1 (insert e.1.2 S) = insert e.1.2 S :=
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hi)
    have h2 : (S.erase e.1.1).erase e.1.2 = S.erase e.1.1 :=
      Finset.erase_eq_of_notMem fun h' => hj (Finset.mem_of_mem_erase h')
    rw [h1, h2, gateAct, ite_eq_left hc, pullback_of_notMem hj, pullback_of_mem hi]
    ring
  · have hj : e.1.2 ∈ S := by
      by_contra h'
      exact hc (iff_of_false hi h')
    have h1 : insert e.1.1 (insert e.1.2 S) = insert e.1.1 S := by rw [Finset.insert_eq_of_mem hj]
    have h2 : (S.erase e.1.1).erase e.1.2 = S.erase e.1.2 := by rw [Finset.erase_eq_of_notMem hi]
    rw [h1, h2, gateAct, ite_eq_left hc, pullback_of_mem hj, pullback_of_notMem hi]
    ring

/-- One gate with both ends or no end in `S`. -/
private theorem gateAct_same (q : ℝ) {e : Edge n} {S : Finset (Fin n)} (hc : ¬ Crosses S (e.1.1, e.1.2))
    (f : Finset (Fin n) → ℝ) : gateAct q e f S = f S := by
  by_cases hi : e.1.1 ∈ S <;> by_cases hj : e.1.2 ∈ S
  · rw [gateAct, ite_eq_right hc, pullback_of_mem hj, pullback_of_mem hi, Finset.insert_eq_of_mem hi,
      Finset.insert_eq_of_mem hj]
    ring
  · have h1 : Crosses S (e.1.1, e.1.2) := fun h' => hj (h'.1 hi)
    exact (hc h1).elim
  · have h1 : Crosses S (e.1.1, e.1.2) := fun h' => hi (h'.2 hj)
    exact (hc h1).elim
  · rw [gateAct, ite_eq_right hc, pullback_of_notMem hj, pullback_of_notMem hi, Finset.erase_eq_of_notMem hi,
      Finset.erase_eq_of_notMem hj]
    ring

/-- If `x` is an end of `e` and the other end is in `S`, then `endSum` of the indicators is `1`. -/
private theorem endSum_siteInd {e : Edge n} {x : Fin n} {S : Finset (Fin n)} (hS : S ≠ univ)
    (h : (e.1.1 = x ∧ e.1.2 ∈ S) ∨ (e.1.2 = x ∧ e.1.1 ∈ S)) : endSum e x (fun y => siteInd y S) = 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (endSum_fst h1 fun y => siteInd y S).trans (siteInd_mem h2 hS)
  · exact (endSum_snd h1 fun y => siteInd y S).trans (siteInd_mem h2 hS)

/-- A gate with exactly one end in `S`, on `siteInd x`. -/
private theorem gateAct_siteInd_cross (hq : 1 < q) {e : Edge n} (x : Fin n) {S : Finset (Fin n)}
    (hc : Crosses S (e.1.1, e.1.2)) :
    gateAct q e (siteInd x) S ≤ (1 - (1 - eta q) - eta q / 2 * endSum e x (fun _ => 1)) * siteInd x S +
      eta q / 2 * endSum e x (fun y => siteInd y S) := by
  have hη : 0 ≤ eta q / 2 := (half_pos (zero_lt_eta hq)).le
  have hM := mul_nonneg hη (endSum_nonneg e x fun y => siteInd_nonneg y S)
  have hU : S ≠ univ := by
    intro h'
    have hm : ∀ i, i ∈ S := fun i => by
      rw [h']
      exact Finset.mem_univ i
    exact hc (iff_of_true (hm e.1.1) (hm e.1.2))
  have t1 := mul_le_mul_of_nonneg_left (siteInd_le_one x (insert e.1.1 (insert e.1.2 S))) hη
  have t2 := mul_le_mul_of_nonneg_left (siteInd_le_one x ((S.erase e.1.1).erase e.1.2)) hη
  rw [gateAct_cross q hc]
  by_cases h1 : e.1.1 = x ∨ e.1.2 = x
  · -- `x` is an end of the gate
    have t3 : siteInd x ((S.erase e.1.1).erase e.1.2) = 0 := by
      refine siteInd_notMem fun h' => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 h'
      have a3 : x ≠ e.1.1 := (Finset.mem_erase.1 a2).1
      rcases h1 with b | b
      · exact a3 b.symm
      · exact a1 b.symm
    have hD : endSum e x (fun _ => 1) = 1 := by
      rcases h1 with b | b
      · exact endSum_fst b fun _ => 1
      · exact endSum_snd b fun _ => 1
    by_cases hx : x ∈ S
    · rw [t3, hD, siteInd_mem hx hU]
      linarith only [t1, hM]
    · have hM1 : endSum e x (fun y => siteInd y S) = 1 := by
        refine endSum_siteInd hU ?_
        rcases h1 with b | b
        · have hb : e.1.1 ∉ S := by
            rw [b]
            exact hx
          refine Or.inl ⟨b, ?_⟩
          by_contra h'
          exact hc (iff_of_false hb h')
        · have hb : e.1.2 ∉ S := by
            rw [b]
            exact hx
          refine Or.inr ⟨b, ?_⟩
          by_contra h'
          exact hc (iff_of_false h' hb)
      rw [t3, hM1, siteInd_notMem hx, mul_zero, zero_add, add_zero]
      exact t1
  · -- `x` is not an end of the gate
    obtain ⟨n1, n2⟩ := not_or.1 h1
    by_cases hx : x ∈ S
    · rw [endSum_none n1 n2 (fun _ => 1), siteInd_mem hx hU]
      linarith only [t1, t2, hM]
    · have t4 : siteInd x (insert e.1.1 (insert e.1.2 S)) = 0 := by
        refine siteInd_notMem fun h' => ?_
        rcases Finset.mem_insert.1 h' with a | a
        · exact n1 a.symm
        · rcases Finset.mem_insert.1 a with b | b
          · exact n2 b.symm
          · exact hx b
      have t5 : siteInd x ((S.erase e.1.1).erase e.1.2) = 0 :=
        siteInd_notMem fun h' => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
      rw [t4, t5, siteInd_notMem hx, add_zero, mul_zero, mul_zero, zero_add]
      exact hM

/-- A gate with both ends or no end in `S`, on `siteInd x`. -/
private theorem gateAct_siteInd_same (hq : 1 < q) {e : Edge n} (x : Fin n) {S : Finset (Fin n)}
    (hc : ¬ Crosses S (e.1.1, e.1.2)) :
    gateAct q e (siteInd x) S ≤ (1 - eta q / 2 * endSum e x (fun _ => 1)) * siteInd x S +
      eta q / 2 * endSum e x (fun y => siteInd y S) := by
  have hη : 0 ≤ eta q / 2 := (half_pos (zero_lt_eta hq)).le
  have hM := mul_nonneg hη (endSum_nonneg e x fun y => siteInd_nonneg y S)
  rw [gateAct_same q hc]
  by_cases hx : x ∈ S ∧ S ≠ univ
  · have hDM : endSum e x (fun _ => 1) = endSum e x (fun y => siteInd y S) := by
      by_cases b : e.1.1 = x
      · have hb : e.1.1 ∈ S := by
          rw [b]
          exact hx.1
        have hy : e.1.2 ∈ S := by
          by_contra h'
          have h1 : Crosses S (e.1.1, e.1.2) := fun h2 => h' (h2.1 hb)
          exact hc h1
        rw [endSum_siteInd hx.2 (Or.inl ⟨b, hy⟩)]
        exact endSum_fst b fun _ => 1
      · by_cases b' : e.1.2 = x
        · have hb : e.1.2 ∈ S := by
            rw [b']
            exact hx.1
          have hy : e.1.1 ∈ S := by
            by_contra h'
            have h1 : Crosses S (e.1.1, e.1.2) := fun h2 => h' (h2.2 hb)
            exact hc h1
          rw [endSum_siteInd hx.2 (Or.inr ⟨b', hy⟩)]
          exact endSum_snd b' fun _ => 1
        · rw [endSum_none b b' (fun _ => 1), endSum_none b b' (fun y => siteInd y S)]
    rw [siteInd_mem hx.1 hx.2, hDM]
    exact le_of_eq (by ring)
  · have f0 : siteInd x S = 0 := ite_eq_right hx
    rw [f0, mul_zero, zero_add]
    exact hM

/-- One gate on `siteInd x`. The indicator of a crossing carries the loss `1 - eta q`. -/
private theorem gateAct_siteInd_le (hq : 1 < q) (e : Edge n) (x : Fin n) (S : Finset (Fin n)) :
    gateAct q e (siteInd x) S ≤
      (1 - (1 - eta q) * (if Crosses S (e.1.1, e.1.2) then 1 else 0) - eta q / 2 * endSum e x (fun _ => 1)) *
        siteInd x S + eta q / 2 * endSum e x (fun y => siteInd y S) := by
  by_cases hc : Crosses S (e.1.1, e.1.2)
  · rw [ite_eq_left hc, mul_one]
    exact gateAct_siteInd_cross hq x hc
  · rw [ite_eq_right hc, mul_zero, sub_zero]
    exact gateAct_siteInd_same hq x hc

/-- **One gate on `siteInd x`.** For `S = ∅` or `S = univ` no edge crosses `S` and both sides are `0`. If
`x ∉ S ≠ univ`, only an edge from `x` to a site of `S` contributes on the left, with weight at most `eta q / 2`. If
`x ∈ S ≠ univ`: a crossing edge without `x` contributes at most `eta q`, one with `x` at most `eta q / 2`, and the
crossing weight is at least `1/E` (`IsEdgeLaw.one_div_le_cut`). -/
theorem setMean_siteInd_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (x : Fin n) (S : Finset (Fin n)) :
    setMean q w (siteInd x) S ≤
      (1 - (1 - eta q) / E - eta q / 2 * ∑ y, pairWeight w x y) * siteInd x S +
        ∑ y, eta q / 2 * pairWeight w x y * siteInd y S := by
  have hq1 : 1 < q := by linarith only [hq]
  have hg : 0 ≤ 1 - eta q := by linarith only [eta_lt_one' hq1]
  have s1 : setMean q w (siteInd x) S ≤ ∑ e : Edge n, w e *
      ((1 - (1 - eta q) * (if Crosses S (e.1.1, e.1.2) then 1 else 0) - eta q / 2 * endSum e x (fun _ => 1)) *
        siteInd x S + eta q / 2 * endSum e x (fun y => siteInd y S)) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateAct_siteInd_le hq1 e x S) (h.nonneg e)
  have s2 : ∑ e : Edge n, w e *
      ((1 - (1 - eta q) * (if Crosses S (e.1.1, e.1.2) then 1 else 0) - eta q / 2 * endSum e x (fun _ => 1)) *
        siteInd x S + eta q / 2 * endSum e x (fun y => siteInd y S)) =
      siteInd x S * ∑ e, w e -
        (1 - eta q) * siteInd x S * ∑ e : Edge n, (w e * if Crosses S (e.1.1, e.1.2) then 1 else 0) -
        eta q / 2 * siteInd x S * ∑ e, w e * endSum e x (fun _ => 1) +
        eta q / 2 * ∑ e, w e * endSum e x (fun y => siteInd y S) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have s3 : siteInd x S * (1 / E) ≤
      siteInd x S * ∑ e : Edge n, (w e * if Crosses S (e.1.1, e.1.2) then 1 else 0) := by
    by_cases hx : x ∈ S ∧ S ≠ univ
    · exact mul_le_mul_of_nonneg_left (h.one_div_le_cut hn (Finset.ne_empty_of_mem hx.1) hx.2) (siteInd_nonneg x S)
    · have f0 : siteInd x S = 0 := ite_eq_right hx
      exact le_of_eq (by rw [f0, zero_mul, zero_mul])
  have s4 := mul_le_mul_of_nonneg_left s3 hg
  have e1 : ∑ y, eta q / 2 * pairWeight w x y * siteInd y S =
      eta q / 2 * ∑ e, w e * endSum e x (fun y => siteInd y S) := by
    rw [← sum_pairWeight_mul w x (fun y => siteInd y S), mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _
  have e2 : (1 - eta q) / E = (1 - eta q) * (1 / E) := div_eq_mul_one_div _ _
  rw [s2, h.sum_eq_one] at s1
  rw [e1, e2, sum_pairWeight w x]
  generalize 1 / E = i at *
  linarith only [s1, s4]

/-! ### The decay -/

private theorem sum_add_ite_mul (c : Fin n → ℝ) (c0 : ℝ) (x : Fin n) (G : Fin n → ℝ) :
    ∑ y, (c y + if y = x then c0 else 0) * G y = c0 * G x + ∑ y, c y * G y := by
  have h1 : ∀ y, (c y + if y = x then c0 else 0) * G y = (if y = x then c0 else 0) * G y + c y * G y :=
    fun y => by ring
  have h2 : ∑ y, (if y = x then c0 else 0) * G y = (if x = x then c0 else 0) * G x :=
    Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy, zero_mul]) fun h' => absurd (Finset.mem_univ x) h'
  have h3 : (if x = x then c0 else 0) = c0 := ite_eq_left rfl
  rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib, h2, h3]

/-- One more gate: a common bound `t` for all sites becomes `(1 - (1 - eta q)/E) t`. -/
private theorem singleSum_siteInd_succ (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (j : ℕ) {t : ℝ}
    (ht : ∀ x, singleSum q w j (siteInd x) ≤ t) (x : Fin n) :
    singleSum q w (j + 1) (siteInd x) ≤ (1 - (1 - eta q) / E) * t := by
  have hq1 : 1 < q := by linarith only [hq]
  have hη := zero_lt_eta hq1
  have hη2 : 0 ≤ eta q / 2 := (half_pos hη).le
  have hg : 0 ≤ 1 - eta q := by linarith only [eta_lt_one' hq1]
  have a1 : singleSum q w (j + 1) (siteInd x) = singleSum q w j (setMean q w (siteInd x)) := by
    unfold singleSum
    exact sum_congr rfl fun y _ => by rw [Function.iterate_succ_apply]
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 1 - (1 - eta q) / E - eta q / 2 * ∑ y, pairWeight w x y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ y, c y = eta q / 2 * pairWeight w x y :=
    ⟨fun y => eta q / 2 * pairWeight w x y, fun _ => rfl⟩
  have a2 : ∀ S, setMean q w (siteInd x) S ≤ ∑ y, (c y + if y = x then c0 else 0) * siteInd y S := by
    intro S
    have a3 : ∑ y, (c y + if y = x then c0 else 0) * siteInd y S = c0 * siteInd x S + ∑ y, c y * siteInd y S :=
      sum_add_ite_mul c c0 x fun y => siteInd y S
    have a4 : ∑ y, c y * siteInd y S = ∑ y, eta q / 2 * pairWeight w x y * siteInd y S :=
      sum_congr rfl fun y _ => by rw [hc y]
    rw [a3, a4, hc0]
    exact setMean_siteInd_le hn hq h x S
  have a5 : singleSum q w j (fun S => ∑ y, (c y + if y = x then c0 else 0) * siteInd y S) =
      ∑ y, (c y + if y = x then c0 else 0) * singleSum q w j (siteInd y) :=
    singleSum_sum q w j univ (fun y => c y + if y = x then c0 else 0) siteInd
  have a6 : ∑ y, (c y + if y = x then c0 else 0) * singleSum q w j (siteInd y) =
      c0 * singleSum q w j (siteInd x) + ∑ y, c y * singleSum q w j (siteInd y) :=
    sum_add_ite_mul c c0 x fun y => singleSum q w j (siteInd y)
  have d1 : (1 - eta q) / E ≤ 1 - eta q := div_le_self hg (h.one_le hn)
  have d2 : eta q / 2 * ∑ y, pairWeight w x y ≤ eta q / 2 := mul_le_of_le_one_right hη2 (sum_pairWeight_le h x)
  have hc00 : 0 ≤ c0 := by
    rw [hc0]
    linarith only [d1, d2, hη]
  have b1 : c0 * singleSum q w j (siteInd x) ≤ c0 * t := mul_le_mul_of_nonneg_left (ht x) hc00
  have b2 : ∑ y, c y * singleSum q w j (siteInd y) ≤ eta q / 2 * (∑ y, pairWeight w x y) * t := by
    have hs : ∑ y, c y = eta q / 2 * ∑ y, pairWeight w x y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => hc y
    have hc' : ∀ y, 0 ≤ c y := fun y => by
      rw [hc y]
      exact mul_nonneg hη2 (pairWeight_nonneg h.nonneg x y)
    calc ∑ y, c y * singleSum q w j (siteInd y) ≤ ∑ y, c y * t :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ht y) (hc' y)
      _ = (∑ y, c y) * t := (sum_mul _ _ _).symm
      _ = eta q / 2 * (∑ y, pairWeight w x y) * t := by rw [hs]
  have b3 : c0 * t + eta q / 2 * (∑ y, pairWeight w x y) * t = (1 - (1 - eta q) / E) * t := by
    rw [hc0]
    ring
  rw [a1]
  refine (singleSum_mono hq1 h.nonneg j a2).trans ?_
  rw [a5, a6]
  exact (add_le_add b1 b2).trans (le_of_eq b3)

/-- **Decay of the weight of a single site.** Induction on the number of gates, for all sites at the same time, with
`setMean_siteInd_le`. -/
theorem singleSum_siteInd_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (j : ℕ) (x : Fin n) :
    singleSum q w j (siteInd x) ≤ (1 - (1 - eta q) / E) ^ j := by
  induction j generalizing x with
  | zero =>
    have h1 : ∀ y : Fin n, siteInd x {y} ≤ if y = x then (1 : ℝ) else 0 := by
      intro y
      by_cases hy : y = x
      · rw [ite_eq_left hy]
        exact siteInd_le_one x {y}
      · rw [ite_eq_right hy]
        have h2 : siteInd x {y} = 0 := siteInd_notMem fun h' => hy (Finset.mem_singleton.1 h').symm
        exact h2.le
    rw [pow_zero]
    calc singleSum q w 0 (siteInd x) = ∑ y : Fin n, siteInd x {y} := rfl
      _ ≤ ∑ y : Fin n, (if y = x then (1 : ℝ) else 0) := sum_le_sum fun y _ => h1 y
      _ = 1 := by simp
  | succ j ih =>
    rw [pow_succ']
    exact singleSum_siteInd_succ hn hq h j ih x

end StrongDesign.SlowestGraphWeak

end
