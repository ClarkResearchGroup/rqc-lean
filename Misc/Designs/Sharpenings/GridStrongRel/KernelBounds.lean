import Designs.TwoCopies.VoterReduction.SupportChain
import Designs.TwoCopies.VoterReduction.VoterCoupling
import Misc.Designs.Sharpenings.GridStrongRel.RowSum
import Misc.Designs.Sharpenings.GridWeak.Local

/-!
# Pointwise kernel bounds from row sums

If the row sums of the two-copy process are at most `w` (`RowLe q S w`), then both kernels of the circuit `S` are close
to their stationary laws, entry by entry, with a loss of the factor `q ^ (2 n)`. This holds for every circuit.

## Main results

* `suppKernel_low`: duality. For `lowWeight q A C = 1[A ⊆ C] q ^ (-|C|)`, the support chain applied to
  `T ↦ lowWeight q T B` is the action `schedAct` on `lowWeight q A`, taken at `B`.
* `abs_suppKernel_sub_le`: `|k_S(A, B) - π(B)| ≤ q ^ (2 n) w π(B)` for the support chain `k_S` and the law `π = pihat`.
* `abs_schedKernel_sub_le`: `|P_S(σ, τ) - π_σ(τ)| ≤ 2 q ^ (2 n) w π_σ(τ)` for the sign kernel `P_S` and the law
  `π_σ = sectorWeight` of the sector of `σ`.

The first bound follows from the duality by inclusion and exclusion over the subsets of `B`, the second from the action
of `P_S` on the characters.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration
open WeakRelativeLower (gateAct schedAct schedAct_cons mulVec_charF)
open private sectorMass_pos sectorMass_le_one abs_sub_avg_le from Misc.Designs.Sharpenings.GridWeak.Local

variable {n : ℕ}

/-- `1[A ⊆ C] q ^ (-|C|)`. -/
def lowWeight (q : ℝ) (A C : Finset (Fin n)) : ℝ := if A ⊆ C then (q ^ C.card)⁻¹ else 0

theorem lowWeight_of {q : ℝ} {A C : Finset (Fin n)} (h : A ⊆ C) : lowWeight q A C = (q ^ C.card)⁻¹ := ite_eq_left h

theorem lowWeight_of_not {q : ℝ} {A C : Finset (Fin n)} (h : ¬ A ⊆ C) : lowWeight q A C = 0 := ite_eq_right h

theorem lowWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (A C : Finset (Fin n)) : 0 ≤ lowWeight q A C := by
  by_cases h : A ⊆ C
  · rw [lowWeight_of h]
    exact inv_nonneg.2 (pow_nonneg hq _)
  · exact (lowWeight_of_not h).symm.le

theorem lowWeight_le_one {q : ℝ} (hq : 1 ≤ q) (A C : Finset (Fin n)) : lowWeight q A C ≤ 1 := by
  by_cases h : A ⊆ C
  · rw [lowWeight_of h]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq)
  · rw [lowWeight_of_not h]
    exact zero_le_one

/-! ## Duality for one gate -/

private theorem subset_iff_rest (e : Edge n) (A B : Finset (Fin n)) :
    A ⊆ B ↔ Graphical.rest e A ⊆ Graphical.rest e B ∧ (e.1.1 ∈ A → e.1.1 ∈ B) ∧ (e.1.2 ∈ A → e.1.2 ∈ B) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun h1 => h h1, fun h2 => h h2⟩
    have hx' := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h hx'.1, hx'.2⟩
  · rintro ⟨h, h1, h2⟩ x hx
    by_cases hx1 : x = e.1.1
    · rw [hx1] at hx ⊢
      exact h1 hx
    by_cases hx2 : x = e.1.2
    · rw [hx2] at hx ⊢
      exact h2 hx
    have hx3 : x ∈ Graphical.rest e A := Finset.mem_filter.2 ⟨hx, hx1, hx2⟩
    exact (Finset.mem_filter.1 (h hx3)).1

private theorem setPair_subset_iff (e : Edge n) (u v : Bool) (A B : Finset (Fin n)) :
    Graphical.setPair e u v A ⊆ B ↔
      Graphical.rest e A ⊆ Graphical.rest e B ∧ (u = true → e.1.1 ∈ B) ∧ (v = true → e.1.2 ∈ B) := by
  rw [subset_iff_rest e (Graphical.setPair e u v A) B, Graphical.rest_setPair, Graphical.mem_setPair_fst,
    Graphical.mem_setPair_snd]

private theorem subset_setPair_iff (e : Edge n) (u v : Bool) (A B : Finset (Fin n)) :
    A ⊆ Graphical.setPair e u v B ↔
      Graphical.rest e A ⊆ Graphical.rest e B ∧ (e.1.1 ∈ A → u = true) ∧ (e.1.2 ∈ A → v = true) := by
  rw [subset_iff_rest e A (Graphical.setPair e u v B), Graphical.rest_setPair, Graphical.mem_setPair_fst,
    Graphical.mem_setPair_snd]

/-- The three outcomes of a gate of the support chain, tested for being contained in `B`. -/
private theorem gateS_subset_iff (e : Edge n) (A B : Finset (Fin n)) :
    (Graphical.gateS e 0 A ⊆ B ↔
      Graphical.rest e A ⊆ Graphical.rest e B ∧ (e.1.1 ∈ A ∨ e.1.2 ∈ A → e.1.1 ∈ B ∧ e.1.2 ∈ B)) ∧
    (Graphical.gateS e 1 A ⊆ B ↔
      Graphical.rest e A ⊆ Graphical.rest e B ∧ (e.1.1 ∈ A ∨ e.1.2 ∈ A → e.1.1 ∈ B)) ∧
    (Graphical.gateS e 2 A ⊆ B ↔
      Graphical.rest e A ⊆ Graphical.rest e B ∧ (e.1.1 ∈ A ∨ e.1.2 ∈ A → e.1.2 ∈ B)) := by
  unfold Graphical.gateS
  rw [setPair_subset_iff, setPair_subset_iff, setPair_subset_iff]
  by_cases hi : e.1.1 ∈ A <;> by_cases hj : e.1.2 ∈ A <;> simp [Graphical.suppOut, Graphical.bits, hi, hj]

private theorem pair_aux {R a b c d : Prop} (h : c ↔ d) :
    ((R ∧ (a ∨ b → c ∧ d)) ↔ R ∧ (a → c) ∧ (b → d)) ∧ ((R ∧ (a ∨ b → c)) ↔ R ∧ (a → c) ∧ (b → d)) ∧
      ((R ∧ (a ∨ b → d)) ↔ R ∧ (a → c) ∧ (b → d)) := by
  rw [← h]
  refine ⟨?_, ?_, ?_⟩ <;> tauto

private theorem low_alg {x i d y : ℝ} (h1 : x * i = 1) (h2 : (x ^ 2 + 1) * d = 1) :
    d * (y * i) = x * d * (y * i * i) ∧ y * i = x * d * (y * i * i + y) :=
  ⟨by linear_combination (-(d * y * i)) * h1, by linear_combination (x * d * y - y * i * d) * h1 - y * i * h2⟩

/-- The two identities behind the duality at a conflict. -/
private theorem inv_pow_alg {x : ℝ} (hx : 0 < x) (m : ℕ) :
    1 / (x ^ 2 + 1) * (x ^ (m + 1))⁻¹ = eta x / 2 * (x ^ (m + 1 + 1))⁻¹ ∧
      (x ^ (m + 1))⁻¹ = eta x / 2 * ((x ^ (m + 1 + 1))⁻¹ + (x ^ m)⁻¹) := by
  have hD : x ^ 2 + 1 ≠ 0 := by positivity
  have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have h2 : (x ^ 2 + 1) * (x ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ hD
  have e1 : (x ^ (m + 1))⁻¹ = (x ^ m)⁻¹ * x⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (x ^ (m + 1 + 1))⁻¹ = (x ^ m)⁻¹ * x⁻¹ * x⁻¹ := by rw [pow_succ, mul_inv, e1]
  have e3 : eta x / 2 = x * (x ^ 2 + 1)⁻¹ := by
    unfold eta
    ring
  rw [e2, e1, e3, one_div]
  exact low_alg h1 h2

/-- **Duality for one gate.** -/
private theorem suppGate_low {q : ℕ} (hq : 1 ≤ q) (e : Edge n) (A B : Finset (Fin n)) :
    ∑ T, suppGate q e A T * lowWeight (q : ℝ) T B = gateAct (q : ℝ) e (lowWeight (q : ℝ) A) B := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hsum := Graphical.coefA_add_two_coefB q
  obtain ⟨h0, h1, h2⟩ := gateS_subset_iff e A B
  refine (Graphical.suppGate_sum q e A fun T => lowWeight (q : ℝ) T B).trans ?_
  rw [Fin.sum_univ_three]
  change coefA q * lowWeight (q : ℝ) (Graphical.gateS e 0 A) B +
    coefB q * lowWeight (q : ℝ) (Graphical.gateS e 1 A) B +
      coefB q * lowWeight (q : ℝ) (Graphical.gateS e 2 A) B = _
  by_cases hc : IsConflict B e
  · rw [gateAct_of_conflict (q : ℝ) hc]
    obtain ⟨c1, c2⟩ := card_of_conflict hc
    have hP : A ⊆ insert e.1.1 (insert e.1.2 B) ↔ Graphical.rest e A ⊆ Graphical.rest e B := by
      rw [Graphical.insert_insert_eq, subset_setPair_iff]
      simp
    have hM : A ⊆ (B.erase e.1.1).erase e.1.2 ↔
        Graphical.rest e A ⊆ Graphical.rest e B ∧ ¬ (e.1.1 ∈ A ∨ e.1.2 ∈ A) := by
      rw [Graphical.erase_erase_eq, subset_setPair_iff]
      simp
    by_cases hR : Graphical.rest e A ⊆ Graphical.rest e B
    · have vB : ∀ T, T ⊆ B → lowWeight (q : ℝ) T B = ((q : ℝ) ^ (((B.erase e.1.1).erase e.1.2).card + 1))⁻¹ :=
        fun T h => by rw [lowWeight_of h, c2]
      have vP : lowWeight (q : ℝ) A (insert e.1.1 (insert e.1.2 B)) =
          ((q : ℝ) ^ (((B.erase e.1.1).erase e.1.2).card + 1 + 1))⁻¹ := by
        rw [lowWeight_of (hP.2 hR), c1, c2]
      obtain ⟨a1, a2⟩ := inv_pow_alg hq0 ((B.erase e.1.1).erase e.1.2).card
      by_cases hs : e.1.1 ∈ A ∨ e.1.2 ∈ A
      · have vM : lowWeight (q : ℝ) A ((B.erase e.1.1).erase e.1.2) = 0 := lowWeight_of_not fun h => (hM.1 h).2 hs
        have a1' : coefB q * ((q : ℝ) ^ (((B.erase e.1.1).erase e.1.2).card + 1))⁻¹ =
          eta (q : ℝ) / 2 * ((q : ℝ) ^ (((B.erase e.1.1).erase e.1.2).card + 1 + 1))⁻¹ := a1
        rcases hc with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · have v0 : lowWeight (q : ℝ) (Graphical.gateS e 0 A) B = 0 :=
            lowWeight_of_not fun h => b2 ((h0.1 h).2 hs).2
          have v2 : lowWeight (q : ℝ) (Graphical.gateS e 2 A) B = 0 :=
            lowWeight_of_not fun h => b2 ((h2.1 h).2 hs)
          rw [v0, vB _ (h1.2 ⟨hR, fun _ => b1⟩), v2, vP, vM]
          linear_combination a1'
        · have v0 : lowWeight (q : ℝ) (Graphical.gateS e 0 A) B = 0 :=
            lowWeight_of_not fun h => b1 ((h0.1 h).2 hs).1
          have v1 : lowWeight (q : ℝ) (Graphical.gateS e 1 A) B = 0 :=
            lowWeight_of_not fun h => b1 ((h1.1 h).2 hs)
          rw [v0, v1, vB _ (h2.2 ⟨hR, fun _ => b2⟩), vP, vM]
          linear_combination a1'
      · have vM : lowWeight (q : ℝ) A ((B.erase e.1.1).erase e.1.2) =
            ((q : ℝ) ^ ((B.erase e.1.1).erase e.1.2).card)⁻¹ := lowWeight_of (hM.2 ⟨hR, hs⟩)
        rw [vB _ (h0.2 ⟨hR, fun h => absurd h hs⟩), vB _ (h1.2 ⟨hR, fun h => absurd h hs⟩),
          vB _ (h2.2 ⟨hR, fun h => absurd h hs⟩), vP, vM]
        linear_combination ((q : ℝ) ^ (((B.erase e.1.1).erase e.1.2).card + 1))⁻¹ * hsum + a2
    · have v0 : lowWeight (q : ℝ) (Graphical.gateS e 0 A) B = 0 := lowWeight_of_not fun h => hR (h0.1 h).1
      have v1 : lowWeight (q : ℝ) (Graphical.gateS e 1 A) B = 0 := lowWeight_of_not fun h => hR (h1.1 h).1
      have v2 : lowWeight (q : ℝ) (Graphical.gateS e 2 A) B = 0 := lowWeight_of_not fun h => hR (h2.1 h).1
      have vP : lowWeight (q : ℝ) A (insert e.1.1 (insert e.1.2 B)) = 0 := lowWeight_of_not fun h => hR (hP.1 h)
      have vM : lowWeight (q : ℝ) A ((B.erase e.1.1).erase e.1.2) = 0 := lowWeight_of_not fun h => hR (hM.1 h).1
      rw [v0, v1, v2, vP, vM]
      ring
  · rw [gateAct_of_not_conflict (q : ℝ) hc]
    have hb : e.1.1 ∈ B ↔ e.1.2 ∈ B :=
      ⟨fun b1 => not_not.1 fun b2 => hc (Or.inl ⟨b1, b2⟩), fun b2 => not_not.1 fun b1 => hc (Or.inr ⟨b1, b2⟩)⟩
    have k : ∀ T, (T ⊆ B ↔ A ⊆ B) → lowWeight (q : ℝ) T B = lowWeight (q : ℝ) A B := by
      intro T h
      unfold lowWeight
      exact if_congr h rfl rfl
    have hA := (subset_iff_rest e A B).symm
    rw [k _ (h0.trans ((pair_aux hb).1.trans hA)), k _ (h1.trans ((pair_aux hb).2.1.trans hA)),
      k _ (h2.trans ((pair_aux hb).2.2.trans hA))]
    linear_combination lowWeight (q : ℝ) A B * hsum

/-! ## Duality for a circuit -/

private theorem suppKernel_cons_aux (q : ℕ) (e : Edge n) (S : List (Edge n)) :
    suppKernel q (e :: S).get = suppKernel q S.get * suppGate q e :=
  Graphical.suppKernel_succ q (L := S.length) (e :: S).get

/-- **Duality.** The support chain on `T ↦ lowWeight q T B` is the two-copy process on `lowWeight q A`. -/
theorem suppKernel_low {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (A B : Finset (Fin n)) :
    ∑ T, suppKernel q S.get A T * lowWeight (q : ℝ) T B = schedAct (q : ℝ) S (lowWeight (q : ℝ) A) B := by
  induction S generalizing B with
  | nil =>
    have h : suppKernel q ([] : List (Edge n)).get = 1 := suppKernel_zero _
    have h0 : ∑ T, (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) A T * lowWeight (q : ℝ) T B =
        lowWeight (q : ℝ) A B := by simp [Matrix.one_apply]
    exact (Finset.sum_congr rfl fun T _ => by rw [h]).trans h0
  | cons e S ih =>
    calc ∑ T, suppKernel q (e :: S).get A T * lowWeight (q : ℝ) T B
        = ∑ T, ∑ U, suppKernel q S.get A U * suppGate q e U T * lowWeight (q : ℝ) T B := by
          rw [suppKernel_cons_aux]
          exact Finset.sum_congr rfl fun T _ => by rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ U, ∑ T, suppKernel q S.get A U * suppGate q e U T * lowWeight (q : ℝ) T B := Finset.sum_comm
      _ = ∑ U, suppKernel q S.get A U * gateAct (q : ℝ) e (lowWeight (q : ℝ) U) B :=
          Finset.sum_congr rfl fun U _ => by
            rw [← suppGate_low hq e U B, Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ => mul_assoc _ _ _
      _ = gateAct (q : ℝ) e (fun C => ∑ U, suppKernel q S.get A U * lowWeight (q : ℝ) U C) B :=
          (gateAct_sum (q : ℝ) e univ (fun U => suppKernel q S.get A U) (fun U => lowWeight (q : ℝ) U) B).symm
      _ = schedAct (q : ℝ) (e :: S) (lowWeight (q : ℝ) A) B := by
          have h : (fun C => ∑ U, suppKernel q S.get A U * lowWeight (q : ℝ) U C) =
              schedAct (q : ℝ) S (lowWeight (q : ℝ) A) := funext ih
          rw [h, schedAct_cons]

/-! ## The stationary law of the support chain -/

/-- The mean of `T ↦ lowWeight q T C` over the law `pihat`. -/
private def haarLow (q : ℕ) (C : Finset (Fin n)) : ℝ := ∑ T, pihat q n T * lowWeight (q : ℝ) T C

private theorem schedAct_haarLow {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (B : Finset (Fin n)) :
    schedAct (q : ℝ) S (haarLow q) B = haarLow q B := by
  calc schedAct (q : ℝ) S (haarLow q) B
      = ∑ T, pihat q n T * schedAct (q : ℝ) S (lowWeight (q : ℝ) T) B :=
        schedAct_sum (q : ℝ) S univ (fun T => pihat q n T) (fun T => lowWeight (q : ℝ) T) B
    _ = ∑ T, ∑ U, pihat q n T * suppKernel q S.get T U * lowWeight (q : ℝ) U B :=
        Finset.sum_congr rfl fun T _ => by
          rw [← suppKernel_low hq S T B, Finset.mul_sum]
          exact Finset.sum_congr rfl fun U _ => (mul_assoc _ _ _).symm
    _ = ∑ U, ∑ T, pihat q n T * suppKernel q S.get T U * lowWeight (q : ℝ) U B := Finset.sum_comm
    _ = haarLow q B := Finset.sum_congr rfl fun U _ => by rw [← Finset.sum_mul, Graphical.pihat_stationary]

private theorem haarLow_empty (q : ℕ) : haarLow q (∅ : Finset (Fin n)) = 0 := by
  unfold haarLow
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T = ∅
  · rw [pihat, ite_eq_left hT, zero_mul]
  · have h : ¬ T ⊆ ∅ := fun h => hT (Finset.subset_empty.1 h)
    rw [lowWeight_of_not h, mul_zero]

private theorem haarLow_univ {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    haarLow q (univ : Finset (Fin n)) = ((q : ℝ) ^ (univ : Finset (Fin n)).card)⁻¹ := by
  have h : ∀ T : Finset (Fin n), lowWeight (q : ℝ) T univ = ((q : ℝ) ^ (univ : Finset (Fin n)).card)⁻¹ :=
    fun T => lowWeight_of (Finset.subset_univ T)
  unfold haarLow
  simp only [h]
  rw [← Finset.sum_mul, Graphical.sum_pihat hq hn, one_mul]

private theorem haarLow_nonneg {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (C : Finset (Fin n)) : 0 ≤ haarLow q C :=
  Finset.sum_nonneg fun T _ => mul_nonneg (Graphical.pihat_nonneg hq hn T) (lowWeight_nonneg q.cast_nonneg T C)

private theorem haarLow_le_one {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (C : Finset (Fin n)) : haarLow q C ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (by omega)
  have h : ∑ T, pihat q n T * lowWeight (q : ℝ) T C ≤ ∑ T : Finset (Fin n), pihat q n T :=
    Finset.sum_le_sum fun T _ => mul_le_of_le_one_right (Graphical.pihat_nonneg hq hn T) (lowWeight_le_one hq1 T C)
  rw [Graphical.sum_pihat hq hn] at h
  exact h

/-- The support chain and its stationary law, tested on the subsets of `C`. -/
private theorem abs_sum_low_le {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)} {w : ℝ}
    (hw : RowLe (q : ℝ) S w) {A : Finset (Fin n)} (hA : A.Nonempty) (C : Finset (Fin n)) :
    |∑ U, (suppKernel q S.get A U - pihat q n U) * lowWeight (q : ℝ) U C| ≤ w := by
  have hq' : 1 ≤ q := by omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h : ∑ U, (suppKernel q S.get A U - pihat q n U) * lowWeight (q : ℝ) U C =
      schedAct (q : ℝ) S (fun E => lowWeight (q : ℝ) A E - haarLow q E) C := by
    rw [schedAct_sub (q : ℝ) S (lowWeight (q : ℝ) A) (haarLow q) C, schedAct_haarLow hq', ← suppKernel_low hq',
      haarLow, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun U _ => sub_mul _ _ _
  have hb : ∀ E : Finset (Fin n), |lowWeight (q : ℝ) A E - haarLow q E| ≤ 1 * nontriv E := by
    intro E
    by_cases hE : E = ∅ ∨ E = univ
    · have h0 : lowWeight (q : ℝ) A E = haarLow q E := by
        rcases hE with rfl | rfl
        · have h1 : ¬ A ⊆ ∅ := fun h => hA.ne_empty (Finset.subset_empty.1 h)
          rw [haarLow_empty, lowWeight_of_not h1]
        · rw [haarLow_univ hq hn, lowWeight_of (Finset.subset_univ A)]
      calc |lowWeight (q : ℝ) A E - haarLow q E| = 0 := by rw [h0, sub_self, abs_zero]
        _ ≤ 1 * nontriv E := mul_nonneg zero_le_one (nontriv_nonneg E)
    · rw [nontriv_of_not hE, mul_one]
      have h1 := lowWeight_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) A E
      have h2 := lowWeight_le_one hq1.le A E
      have h3 := haarLow_nonneg hq hn E
      have h4 := haarLow_le_one hq hn E
      exact abs_le.2 ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
  rw [h]
  have h1 := abs_schedAct_le hq1 S hb C
  rw [one_mul] at h1
  exact h1.trans (hw C)

/-! ## Inclusion and exclusion -/

private theorem sum_powerset_neg_one_ite (U B : Finset (Fin n)) :
    ∑ E ∈ B.powerset, (-1 : ℝ) ^ E.card * (if U ⊆ B \ E then 1 else 0) = if U = B then 1 else 0 := by
  have hpow := Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 (B \ U)
  simp only [one_pow, mul_one, neg_add_cancel] at hpow
  by_cases hU : U ⊆ B
  · have hfil : (B.powerset.filter fun E => U ⊆ B \ E) = (B \ U).powerset := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact Finset.mem_sdiff.2 ⟨h1 hx, fun hxU => (Finset.mem_sdiff.1 (h2 hxU)).2 hx⟩
      · intro h
        exact ⟨fun x hx => (Finset.mem_sdiff.1 (h hx)).1,
          fun x hx => Finset.mem_sdiff.2 ⟨hU hx, fun hxE => (Finset.mem_sdiff.1 (h hxE)).2 hx⟩⟩
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hfil, hpow]
    by_cases h : U = B
    · rw [ite_eq_left h, h, Finset.sdiff_eq_empty_iff_subset.2 (Finset.Subset.refl B), Finset.card_empty, pow_zero]
    · rw [ite_eq_right h]
      refine zero_pow fun h0 => h (Finset.Subset.antisymm hU ?_)
      exact Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
  · have h1 : ¬ U = B := by
      rintro rfl
      exact hU (Finset.Subset.refl _)
    rw [ite_eq_right h1]
    refine Finset.sum_eq_zero fun E _ => ?_
    have h2 : ¬ U ⊆ B \ E := fun h => hU (Finset.Subset.trans h Finset.sdiff_subset)
    rw [ite_eq_right h2, mul_zero]

private theorem eq_sum_low {q : ℝ} (hq : 0 < q) (d : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    d B = ∑ E ∈ B.powerset,
      (-1 : ℝ) ^ E.card * (q ^ (B.card - E.card) * ∑ U, d U * lowWeight q U (B \ E)) := by
  have h1 : ∀ E ∈ B.powerset, ∀ U, q ^ (B.card - E.card) * lowWeight q U (B \ E) =
      if U ⊆ B \ E then 1 else 0 := by
    intro E hE U
    have hcard : (B \ E).card = B.card - E.card := Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hE)
    by_cases h : U ⊆ B \ E
    · rw [lowWeight_of h, ite_eq_left h, hcard]
      exact mul_inv_cancel₀ (pow_pos hq _).ne'
    · rw [lowWeight_of_not h, ite_eq_right h, mul_zero]
  calc d B = ∑ U, d U * (if U = B then 1 else 0) := by simp
    _ = ∑ U, ∑ E ∈ B.powerset, (-1 : ℝ) ^ E.card * (d U * (q ^ (B.card - E.card) * lowWeight q U (B \ E))) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← sum_powerset_neg_one_ite U B, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [h1 E hE U]
        exact mul_left_comm _ _ _
    _ = ∑ E ∈ B.powerset, ∑ U, (-1 : ℝ) ^ E.card * (d U * (q ^ (B.card - E.card) * lowWeight q U (B \ E))) :=
        Finset.sum_comm
    _ = ∑ E ∈ B.powerset, (-1 : ℝ) ^ E.card * (q ^ (B.card - E.card) * ∑ U, d U * lowWeight q U (B \ E)) := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ => by ring

private theorem abs_le_of_low {q : ℝ} (hq : 0 < q) {d : Finset (Fin n) → ℝ} {w : ℝ}
    (h : ∀ C, |∑ U, d U * lowWeight q U C| ≤ w) (B : Finset (Fin n)) : |d B| ≤ (1 + q) ^ B.card * w := by
  have hpow := Finset.sum_pow_mul_eq_add_pow (1 : ℝ) q B
  simp only [one_pow, one_mul] at hpow
  rw [eq_sum_low hq d B, ← hpow, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
  have hE : 0 < q ^ (B.card - E.card) := pow_pos hq _
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left (h (B \ E)) hE.le

/-- **The support chain, entry by entry.** -/
theorem abs_suppKernel_sub_le {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)} {w : ℝ}
    (hw : RowLe (q : ℝ) S w) {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty) :
    |suppKernel q S.get A B - pihat q n B| ≤ (q : ℝ) ^ (2 * n) * w * pihat q n B := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have h1 : |suppKernel q S.get A B - pihat q n B| ≤ (1 + (q : ℝ)) ^ B.card * w :=
    abs_le_of_low (d := fun U => suppKernel q S.get A U - pihat q n U) hq0 (abs_sum_low_le hq hn hw hA) B
  have h2 : (1 + (q : ℝ)) ^ B.card ≤ (q : ℝ) ^ (2 * n) * pihat q n B := by
    have h3 : 1 + (q : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by
      have h := mul_nonneg (sub_nonneg.2 hq2) (by linarith only [hq0] : (0 : ℝ) ≤ q + 1)
      nlinarith only [h]
    have h4 := pow_le_pow_left₀ (by linarith only [hq0] : (0 : ℝ) ≤ 1 + q) h3 B.card
    have hZ : (1 : ℝ) < (q : ℝ) ^ (2 * n) := one_lt_pow₀ hq1 (by omega)
    have h5 : pihat q n B * ((q : ℝ) ^ (2 * n) - 1) = ((q : ℝ) ^ 2 - 1) ^ B.card := by
      rw [pihat, ite_eq_right hB.ne_empty]
      exact div_mul_cancel₀ _ (sub_pos.2 hZ).ne'
    have h6 := Graphical.pihat_nonneg hq hn B
    calc (1 + (q : ℝ)) ^ B.card ≤ ((q : ℝ) ^ 2 - 1) ^ B.card := h4
      _ = pihat q n B * ((q : ℝ) ^ (2 * n) - 1) := h5.symm
      _ ≤ (q : ℝ) ^ (2 * n) * pihat q n B := by
          rw [mul_sub, mul_one, mul_comm (pihat q n B)]
          exact sub_le_self _ h6
  calc |suppKernel q S.get A B - pihat q n B| ≤ (1 + (q : ℝ)) ^ B.card * w := h1
    _ ≤ (q : ℝ) ^ (2 * n) * pihat q n B * w := mul_le_mul_of_nonneg_right h2 hw.nonneg
    _ = (q : ℝ) ^ (2 * n) * w * pihat q n B := mul_right_comm _ _ _

/-! ## The sign kernel -/

/-- A circuit takes a character to its mean over the sector, up to twice the row sum. -/
private theorem abs_app_sub_avg_le {q : ℝ} (hq : 1 < q) {S : List (Edge n)} {w : ℝ} (hw : RowLe q S w)
    (σ : Config n) (A : Finset (Fin n)) :
    |GridWeak.app q S (charF A) σ - GridWeak.avg q σ (charF A)| ≤ 2 * w := by
  have happ : ∀ (B : Finset (Fin n)) (x : Config n),
      GridWeak.app q S (charF B) x = schedAct q S (fun C => charF C x) B := fun B x => by
    rw [← mulVec_charF hq, toGateList_get, GridWeak.app]
  have havg : schedAct q S (fun B => GridWeak.avg q σ (charF B)) A = GridWeak.avg q σ (charF A) := by
    rw [← GridWeak.avg_app hq S (charF A) σ]
    refine (schedAct_sum q S (univ.filter fun y : Config n => parity y = parity σ) (fun y => sectorWeight q y)
      (fun y B => charF B y) A).trans ?_
    exact Finset.sum_congr rfl fun y _ => congrArg (fun t => sectorWeight q y * t) (happ A y).symm
  have hb : ∀ B : Finset (Fin n), |charF B σ - GridWeak.avg q σ (charF B)| ≤ 2 * nontriv B := by
    intro B
    refine abs_sub_avg_le hq fun y hy => ?_
    by_cases hB : B = ∅ ∨ B = univ
    · have h0 : charF B σ = charF B y := by
        rcases hB with rfl | rfl
        · simp [charF]
        · exact hy.symm
      rw [h0, sub_self, abs_zero]
      exact mul_nonneg zero_le_two (nontriv_nonneg B)
    · rw [nontriv_of_not hB, mul_one]
      rcases charF_cases B σ with h | h <;> rcases charF_cases B y with h' | h' <;> rw [h, h'] <;> norm_num
  rw [happ, ← havg, ← schedAct_sub q S (fun C => charF C σ) (fun B => GridWeak.avg q σ (charF B)) A]
  exact (abs_schedAct_le hq S hb A).trans (mul_le_mul_of_nonneg_left (hw A) zero_le_two)

/-- A function on the configurations is at most as large as its largest character sum. -/
private theorem abs_le_of_charF {ω : Config n → ℝ} {c : ℝ} (h : ∀ A, |∑ y, ω y * charF A y| ≤ c) (τ : Config n) :
    |ω τ| ≤ c := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (2 : ℝ) ^ n * ω τ = ∑ A : Finset (Fin n), charF A τ * ∑ y, ω y * charF A y := by
    calc (2 : ℝ) ^ n * ω τ = ∑ y, ω y * ((2 : ℝ) ^ n * if y = τ then 1 else 0) := by
          rw [Finset.sum_eq_single τ]
          · rw [ite_eq_left rfl, mul_one, mul_comm]
          · intro y _ hy
            rw [ite_eq_right hy, mul_zero, mul_zero]
          · exact fun h => absurd (Finset.mem_univ _) h
      _ = ∑ y, ∑ A : Finset (Fin n), ω y * (charF A τ * charF A y) := Finset.sum_congr rfl fun y _ => by
          rw [indicator_expansion τ y, Finset.mul_sum]
      _ = ∑ A : Finset (Fin n), ∑ y, ω y * (charF A τ * charF A y) := Finset.sum_comm
      _ = ∑ A : Finset (Fin n), charF A τ * ∑ y, ω y * charF A y := Finset.sum_congr rfl fun A _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  have h3 : (2 : ℝ) ^ n * |ω τ| ≤ 2 ^ n * c := by
    calc (2 : ℝ) ^ n * |ω τ| = |(2 : ℝ) ^ n * ω τ| := by rw [abs_mul, abs_of_pos h2]
      _ ≤ ∑ A : Finset (Fin n), |charF A τ * ∑ y, ω y * charF A y| := by
          rw [h1]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A : Finset (Fin n), c := Finset.sum_le_sum fun A _ => by
          rcases charF_cases A τ with h' | h'
          · rw [h', one_mul]
            exact h A
          · rw [h', neg_one_mul, abs_neg]
            exact h A
      _ = 2 ^ n * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  exact le_of_mul_le_mul_left h3 h2

/-- The stationary weight of a configuration in its sector is at least `q ^ (-2 n)`. -/
private theorem one_le_pow_mul_sectorWeight {q : ℝ} (hq : 2 ≤ q) (τ : Config n) :
    1 ≤ q ^ (2 * n) * sectorWeight q τ := by
  have hq1 : 1 < q := by linarith only [hq]
  have hq0 : 0 < q := by linarith only [hq]
  have h1 : ∀ b, 1 ≤ q ^ 2 * siteW q b := by
    intro b
    have h := mul_nonneg (mul_nonneg hq0.le (sub_nonneg.2 hq)) (by linarith only [hq0] : (0 : ℝ) ≤ q + 1)
    cases b
    · rw [siteW_false hq1, ← mul_div_assoc, le_div_iff₀ (by linarith only [hq0])]
      nlinarith only [h]
    · rw [siteW_true hq1, ← mul_div_assoc, le_div_iff₀ (by linarith only [hq0])]
      nlinarith only [h, sq_nonneg q]
  have h2 : 1 ≤ q ^ (2 * n) * piWeight q τ := by
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ i, q ^ 2 * siteW q (τ i) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h1 (τ i)
      _ = q ^ (2 * n) * ∏ i, siteW q (τ i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ = q ^ (2 * n) * piWeight q τ := rfl
  have h3 : piWeight q τ ≤ sectorWeight q τ := by
    rw [sectorWeight_eq]
    exact le_div_self (piWeight_pos hq1 τ).le (sectorMass_pos hq1 τ) (sectorMass_le_one hq1 _)
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (pow_pos hq0 _).le)

/-- **The sign kernel, entry by entry.** -/
theorem abs_schedKernel_sub_le {q : ℕ} (hq : 2 ≤ q) {S : List (Edge n)} {w : ℝ} (hw : RowLe (q : ℝ) S w)
    {σ τ : Config n} (h : parity σ = parity τ) :
    |schedKernel (q : ℝ) (toGateList S.get) σ τ - sectorWeight (q : ℝ) τ| ≤
      2 * (q : ℝ) ^ (2 * n) * w * sectorWeight (q : ℝ) τ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have hω : ∀ A : Finset (Fin n), ∑ y, (schedKernel (q : ℝ) (S.map toGate).reverse σ y -
      (if parity y = parity σ then sectorWeight (q : ℝ) y else 0)) * charF A y =
        GridWeak.app (q : ℝ) S (charF A) σ - GridWeak.avg (q : ℝ) σ (charF A) := fun A => by
    rw [GridWeak.app_apply, GridWeak.avg, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [sub_mul, ite_mul, zero_mul]
  have h3 : |schedKernel (q : ℝ) (S.map toGate).reverse σ τ -
      (if parity τ = parity σ then sectorWeight (q : ℝ) τ else 0)| ≤ 2 * w :=
    abs_le_of_charF (ω := fun y => schedKernel (q : ℝ) (S.map toGate).reverse σ y -
      (if parity y = parity σ then sectorWeight (q : ℝ) y else 0))
      (fun A => (congrArg abs (hω A)).le.trans (abs_app_sub_avg_le hq1 hw σ A)) τ
  rw [ite_eq_left h.symm] at h3
  rw [toGateList_get]
  calc |schedKernel (q : ℝ) (S.map toGate).reverse σ τ - sectorWeight (q : ℝ) τ| ≤ 2 * w := h3
    _ ≤ 2 * w * ((q : ℝ) ^ (2 * n) * sectorWeight (q : ℝ) τ) :=
        le_mul_of_one_le_right (mul_nonneg zero_le_two hw.nonneg) (one_le_pow_mul_sectorWeight hq2 τ)
    _ = 2 * (q : ℝ) ^ (2 * n) * w * sectorWeight (q : ℝ) τ := by ring

end StrongDesign.GridSharp

end
