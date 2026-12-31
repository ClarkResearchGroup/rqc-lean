import Designs.KCopies.Averages.RandomEdge
import Designs.Model.AllToAllStatement
import Designs.Model.RandomEdgeUniform
import Designs.Operational.Graph
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OneGate
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairRecursion

/-!
# One gate on a uniformly random pair acts on the components by the pair recursion

`supComp π N Z w` is the largest norm of a component of `π Z` on a set of `w` sites, in units of `N`.

## Main results

* `compNorm_avgGate_le`: the component on `B` after one gate on a uniformly random ordered pair, in terms of the largest
  components on `|B| - 1`, `|B|` and `|B| + 1` sites before it;
* **`pairRec_supComp`**: the numbers `supComp π N (Φ^T Z) w`, where `Φ` is the channel of one gate on a random pair, satisfy
  the recursion `PairRec` with `r = 1 - 2/(q² + 1)` and `a = (q² + 1)^(-1/2)`, on sets of fewer than `J ≤ n` sites.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak

variable {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The largest component -/

/-- The largest component on a set of `w` sites, in units of `N` (zero if there is no such set). -/
def supComp (π : Equiv.Perm (Fin t)) (N : ℝ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (w : ℕ) : ℝ :=
  (Finset.univ.powersetCard w).fold max 0 fun B : Finset (Fin n) => compNorm π B Z / N

theorem supComp_nonneg (π : Equiv.Perm (Fin t)) (N : ℝ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (w : ℕ) :
    0 ≤ supComp π N Z w :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem compNorm_le_supComp (π : Equiv.Perm (Fin t)) {N : ℝ} (hN : 0 < N)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (B : Finset (Fin n)) :
    compNorm π B Z ≤ supComp π N Z B.card * N := by
  rw [← div_le_iff₀ hN]
  exact (Finset.le_fold_max _).2 (Or.inr ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, le_rfl⟩)

theorem supComp_le {π : Equiv.Perm (Fin t)} {N c : ℝ} (hN : 0 < N)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} {w : ℕ} (hc : 0 ≤ c)
    (h : ∀ B : Finset (Fin n), B.card = w → compNorm π B Z ≤ c * N) : supComp π N Z w ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun B hB => (div_le_iff₀ hN).2 (h B (Finset.mem_powersetCard.1 hB).2)⟩

/-! ## The number of pairs that meet a set -/

/-- The probability that a random ordered pair has a property is the number of such pairs over `n (n - 1)`. -/
theorem sum_unifW_ite (P : Fin n × Fin n → Prop) [DecidablePred P] (s : Finset (Fin n × Fin n))
    (hs : ∀ x, x ∈ s ↔ x.1 ≠ x.2 ∧ P x) (v : ℝ) :
    ∑ e : Edge n, unifW n e * (if P e.1 then v else 0) = (s.card : ℝ) / ((n : ℝ) * (n - 1)) * v := by
  have h : (Finset.univ.filter fun e : Edge n => P e.1).card = s.card := by
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) fun x hx => ?_
    · exact (hs _).2 ⟨e.2, (Finset.mem_filter.1 he).2⟩
    · have hx' := (hs x).1 hx
      exact ⟨⟨x, hx'.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'.2⟩, rfl⟩
  simp only [unifW, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, h, nsmul_eq_mul]
  ring

/-- A random pair has exactly one site in `B` with probability `pairOne n |B|`. -/
theorem sum_unifW_one (B : Finset (Fin n)) (v : ℝ) :
    ∑ e : Edge n, unifW n e * (if (e.1.1 ∈ B ∧ e.1.2 ∉ B) ∨ (e.1.1 ∉ B ∧ e.1.2 ∈ B) then v else 0) =
      pairOne n B.card * v := by
  rw [sum_unifW_ite (fun x => (x.1 ∈ B ∧ x.2 ∉ B) ∨ (x.1 ∉ B ∧ x.2 ∈ B)) (B ×ˢ Bᶜ ∪ Bᶜ ×ˢ B)]
  · have hd : Disjoint (B ×ˢ Bᶜ) (Bᶜ ×ˢ B) :=
      Finset.disjoint_product.2 (Or.inl disjoint_compl_right)
    have hle : B.card ≤ n := by simpa using Finset.card_le_univ B
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product, Finset.card_compl, Fintype.card_fin,
      pairOne, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
    ring
  · intro x
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_compl]
    constructor
    · intro h
      refine ⟨fun e => ?_, h⟩
      rw [e] at h
      rcases h with h | h
      · exact h.2 h.1
      · exact h.1 h.2
    · exact fun h => h.2

/-- A random pair lies inside `B` with probability `pairTwo n |B|`. -/
theorem sum_unifW_two (B : Finset (Fin n)) (v : ℝ) :
    ∑ e : Edge n, unifW n e * (if e.1.1 ∈ B ∧ e.1.2 ∈ B then v else 0) = pairTwo n B.card * v := by
  rw [sum_unifW_ite (fun x => x.1 ∈ B ∧ x.2 ∈ B) B.offDiag]
  · have hle : B.card ≤ B.card * B.card := Nat.le_mul_self _
    rw [Finset.offDiag_card, pairTwo, Nat.cast_sub hle, Nat.cast_mul]
    ring
  · intro x
    rw [Finset.mem_offDiag]
    tauto

/-! ## One gate -/

/-- One gate on a given pair: the bound depends only on the number of sites of the pair in `B`. -/
theorem compNorm_gateCE_le (hq : 2 ≤ q) (π : Equiv.Perm (Fin t)) {N : ℝ} (hN : 0 < N)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (B : Finset (Fin n)) (e : Edge n) :
    compNorm π B (gateCE t 0 α e Z) ≤
      (supComp π N Z B.card +
        (if (e.1.1 ∈ B ∧ e.1.2 ∉ B) ∨ (e.1.1 ∉ B ∧ e.1.2 ∈ B) then
          rateU q * supComp π N Z B.card + rateA q * supComp π N Z (B.card + 1) - supComp π N Z B.card else 0) +
        (if e.1.1 ∈ B ∧ e.1.2 ∈ B then 2 * rateA q * supComp π N Z (B.card - 1) else 0)) * N := by
  have ha := (rateA_pos q).le
  have hb : ∀ (C : Finset (Fin n)) (k : ℕ), C.card = k →
      hsNorm (siteComp C (permR n q α π * Z)) ≤ supComp π N Z k * N := fun C k hk =>
    hk ▸ compNorm_le_supComp π hN Z C
  have e0 : compNorm π B (gateCE t 0 α e Z) = hsNorm (siteComp B (gateCE t 0 α e (permR n q α π * Z))) := by
    rw [compNorm, gateCE_permR_mul]
  rw [e0]
  have one : ∀ i j : Fin n, e.1 = (i, j) ∨ e.1 = (j, i) → i ∈ B → j ∉ B →
      hsNorm (siteComp B (gateCE t 0 α e (permR n q α π * Z))) ≤
        (rateU q * supComp π N Z B.card + rateA q * supComp π N Z (B.card + 1)) * N := by
    intro i j he hi hj
    refine (hsNorm_siteComp_gateCE_le_of_one hq he hi hj _).trans ?_
    have hpos : 0 < B.card := Finset.card_pos.2 ⟨i, hi⟩
    have c1 : (insert j (B.erase i)).card = B.card := by
      rw [Finset.card_insert_of_notMem fun h => hj (Finset.mem_of_mem_erase h), Finset.card_erase_of_mem hi]
      omega
    have h1 := hb B _ rfl
    have h2 := hb _ _ c1
    have h3 := hb _ _ (Finset.card_insert_of_notMem hj)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (rateA q))
    have h5 := mul_le_mul_of_nonneg_left h3 ha
    refine (add_le_add h4 h5).trans_eq ?_
    rw [← two_mul_rateA_sq]
    ring
  by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B
  · rw [ite_eq_right (by tauto), ite_eq_left ⟨h1, h2⟩, add_zero]
    refine (hsNorm_siteComp_gateCE_le_of_two hq (Or.inl rfl) h1 h2 _).trans ?_
    have k1 := hb _ _ (Finset.card_erase_of_mem h1)
    have k2 := hb _ _ (Finset.card_erase_of_mem h2)
    have k3 := hb B _ rfl
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add k1 k2) ha) k3).trans_eq ?_
    ring
  · rw [ite_eq_left (Or.inl ⟨h1, h2⟩), ite_eq_right (fun h => h2 h.2), add_zero, add_sub_cancel]
    exact one _ _ (Or.inl rfl) h1 h2
  · rw [ite_eq_left (Or.inr ⟨h1, h2⟩), ite_eq_right (fun h => h1 h.1), add_zero, add_sub_cancel]
    exact one _ _ (Or.inr rfl) h2 h1
  · rw [ite_eq_right (by tauto), ite_eq_right (fun h => h1 h.1), add_zero, add_zero]
    exact (hsNorm_siteComp_gateCE_le_of_disjoint (by omega) h1 h2 _).trans (hb B _ rfl)

/-- **One gate on a uniformly random pair.** -/
theorem compNorm_avgGate_le (hq : 2 ≤ q) (hn : 2 ≤ n) (π : Equiv.Perm (Fin t)) {N : ℝ} (hN : 0 < N)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (B : Finset (Fin n)) :
    compNorm π B (avgGateCEw t 0 α (unifW n) Z) ≤
      ((1 - pairOne n B.card - pairTwo n B.card) * supComp π N Z B.card +
        pairOne n B.card * (rateU q * supComp π N Z B.card + rateA q * supComp π N Z (B.card + 1)) +
        pairTwo n B.card * (2 * rateA q * supComp π N Z (B.card - 1) + supComp π N Z B.card)) * N := by
  have hw : ∀ e : Edge n, 0 ≤ unifW n e := ApproxDesign.unifW_nonneg hn
  have e1 : siteComp B (permR n q α π * avgGateCEw t 0 α (unifW n) Z) =
      ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • siteComp B (permR n q α π * gateCE t 0 α e Z) := by
    rw [avgGateCEw_apply, Matrix.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Matrix.mul_smul, map_smul]
  have h1 : compNorm π B (avgGateCEw t 0 α (unifW n) Z) ≤ ∑ e : Edge n, unifW n e * compNorm π B (gateCE t 0 α e Z) := by
    rw [compNorm, e1]
    refine (oneGate_hsNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun e _ => ?_)
    exact oneGate_hsNorm_smul (hw e) _
  refine h1.trans ((Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (compNorm_gateCE_le hq π hN Z B e) (hw e)).trans_eq ?_)
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_unifW_one, sum_unifW_two, ← Finset.sum_mul, sum_unifW hn, one_mul]
  ring

/-- **The components under random pairs satisfy the pair recursion**, on sets of fewer than `J ≤ n` sites. -/
theorem pairRec_supComp (hq : 2 ≤ q) (hn : 2 ≤ n) {J : ℕ} (hJ : J ≤ n) {N : ℝ} (hN : 0 < N)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (π : Equiv.Perm (Fin t)) :
    PairRec (1 - rateU q) (rateA q) n J fun T w => supComp π N (annChanW t 0 α (unifW n) T Z) w := by
  intro T w hw hwJ
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hwn : (w : ℝ) ≤ n - 1 := by
    have : ((w + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : w + 1 ≤ n)
    push_cast at this
    linarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have p1 := pairOne_nonneg (N := (n : ℝ)) (w := (w : ℝ)) hn1 (by positivity) (by linarith)
  have p2 := pairTwo_nonneg (N := (n : ℝ)) (w := (w : ℝ)) hn1 hw1
  have p3 := pairOne_add_pairTwo_le_one (N := (n : ℝ)) (w := (w : ℝ)) hn1 (by linarith) (Or.inl hwn)
  have s := supComp_nonneg π N (annChanW t 0 α (unifW n) T Z)
  have hu := (rateU_pos q).le
  have ha := (rateA_pos q).le
  simp only [sub_sub_cancel]
  refine supComp_le hN ?_ fun B hB => ?_
  · have h0 : 0 ≤ 1 - pairOne n w - pairTwo n w := by linarith only [p3]
    have s0 := s w
    have s1 := s (w + 1)
    have s2 := s (w - 1)
    positivity
  · rw [annChanW_succ, ← hB]
    exact compNorm_avgGate_le hq hn π hN _ B

end StrongKDesign.UnifAdd

end
