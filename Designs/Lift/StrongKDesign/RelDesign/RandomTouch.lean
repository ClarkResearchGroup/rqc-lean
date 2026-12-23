import StrongKDesign.RelDesign.Index
import StrongKDesign.RandomEdge.Chan
import StrongKDesign.RandomEdge.MatchedLog.HsGap

/-!
# Relative-error `k`-designs from random edges: sites that no gate has touched

## Main results

* `hsN_annChanW_le_singles`: after `s` further random gates the squared norm is at most `(1 + R (1 - c / 2) ^ s) ^ n`
  times the squared norm after the twirls of all single sites, with `R = q ^ (2 k)`.

## Lemmas used in the proof

* `offP F`: the list of the single sites outside `F`, so that `partCE (offP F)` twirls every site outside `F`.
* `hsN_partCE_offP_le`: `‖E_(offP F) V‖² ≤ R ^ |F| ‖E_(singlesP n) V‖²`.
* `hsN_partCE_offP_gateCE_le`: a gate removes its two ends from the set `F` of sites without a twirl.
* `sum_mul_pow_card_erase_le`: the average of `(1 + y) ^ |F \ e|` is at most `(1 + (1 - c / 2) y) ^ |F|`.

**Proof idea.** Let `J s F` be the squared norm after `s` random gates and the single-site twirls outside `F`. Without
gates `J 0 F ≤ R ^ |F| J 0 ∅`, because the identity on one site is at most `R` times the twirl in completely positive
order. A gate on `e` contains the twirls of its two ends, so `J (s + 1) F` is at most the average of `J s (F \ e)`. The
average number of ends of `e` in `F` is at least `c |F|`, which gives `J s F ≤ (1 + R (1 - c / 2) ^ s) ^ |F| J 0 ∅` by
induction and Bernoulli's inequality. Take `F` to be the set of all sites.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The twirls of the sites outside a set -/

/-- The list of the one-site blocks `{x}` with `x` not in `F`. -/
def offP {n : ℕ} (F : Finset (Fin n)) : List (Finset (Fin n)) :=
  ((List.finRange n).filter fun x => x ∉ F).map fun x => {x}

/-- Every block of `offP F` is a single site outside `F`. -/
theorem mem_offP {n : ℕ} {F S : Finset (Fin n)} : S ∈ offP F ↔ ∃ x, x ∉ F ∧ {x} = S := by
  simp [offP]

/-- The blocks of `offP F` are pairwise disjoint. -/
theorem pairwise_offP {n : ℕ} (F : Finset (Fin n)) : (offP F).Pairwise Disjoint :=
  List.pairwise_map.2 (((List.nodup_finRange n).filter _).imp fun h => Finset.disjoint_singleton.2 h)

/-- If no site is left out, `offP` is the list of all single sites. -/
theorem offP_empty (n : ℕ) : offP (∅ : Finset (Fin n)) = singlesP n := by
  simp [offP, singlesP]

/-- If all sites are left out, `offP` is the empty list. -/
theorem offP_univ (n : ℕ) : offP (Finset.univ : Finset (Fin n)) = [] := by
  simp [offP]

/-- Removing a site of `F` adds the block of this site to `offP F`, up to the order of the blocks. -/
theorem offP_erase_perm {n : ℕ} {F : Finset (Fin n)} {x : Fin n} (hx : x ∈ F) :
    (offP (F.erase x)).Perm ({x} :: offP F) := by
  have h : ((List.finRange n).filter fun y => y ∉ F.erase x).Perm
      (x :: (List.finRange n).filter fun y => y ∉ F) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      (List.nodup_cons.2 ⟨by simp [hx], (List.nodup_finRange n).filter _⟩)).2 fun y => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, Finset.mem_erase]
    tauto
  exact h.map _

section Op

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Twirling the site `x` first and then all sites outside `F` is the twirl of all sites outside `F.erase x`. -/
theorem partCE_offP_erase (F : Finset (Fin n)) (x : Fin n) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    partCE t α (offP (F.erase x)) X = partCE t α (offP F) (regionCE t 0 α {x} X) := by
  by_cases hx : x ∈ F
  · rw [partCE_perm t α (pairwise_offP _) (offP_erase_perm hx), siteTw_partCE_cons]
  · rw [Finset.erase_eq_of_notMem hx, partCE_regionCE t α (pairwise_offP F) (mem_offP.2 ⟨x, hx, rfl⟩) subset_rfl]

/-- Leaving out the twirls of the sites of `F` costs at most a factor `q ^ (2 k)` per site in the squared norm of a PSD
matrix. -/
theorem hsN_partCE_offP_le {k : ℕ} (hq : 1 ≤ q) (ht : t ≤ k) {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hV : V.PosSemidef) (F : Finset (Fin n)) :
    hsN (partCE t α (offP F) V) ≤ ((q : ℝ) ^ (2 * k)) ^ F.card * hsN (partCE t α (singlesP n) V) := by
  induction F using Finset.induction_on with
  | empty => rw [offP_empty, Finset.card_empty, pow_zero, one_mul]
  | insert x F hx ih =>
    have hcp : Rqc.IsCP (partCE (q := q) t α (offP (insert x F))) :=
      isCP_ceComp (fun U => Rqc.isCP_groupTwirl _ _) _
    have h1 := Rqc.CPLe.comp_left hcp
      (relIdx_id_cpLe (q := q) α hq ht (Finset.card_singleton x).le)
    have h2 : partCE (q := q) t α (offP (insert x F)) ∘ₗ regionCE t 0 α {x} = partCE t α (offP F) :=
      LinearMap.ext fun X => by
        rw [LinearMap.comp_apply, ← partCE_offP_erase, Finset.erase_insert hx]
    rw [LinearMap.comp_id, LinearMap.comp_smul, h2, mul_one] at h1
    have h3 := hsN_le_of_cpLe (isCondExp_partCE t α (pairwise_offP _)) (isCondExp_partCE t α (pairwise_offP _)) h1 hV
    rw [Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- A gate contains the twirls of its two ends: after a gate on `e` and the twirls of the sites outside `F` the squared
norm is at most the squared norm after the twirls of the sites outside `F \ e`, without the gate. -/
theorem hsN_partCE_offP_gateCE_le (F : Finset (Fin n)) (e : Edge n)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (partCE t α (offP F) (gateCE t 0 α e X)) ≤ hsN (partCE t α (offP ((F.erase e.1.1).erase e.1.2)) X) := by
  have h₁ : ({e.1.1} : Finset (Fin n)) ⊆ {e.1.1, e.1.2} := by simp
  have h₂ : ({e.1.2} : Finset (Fin n)) ⊆ {e.1.1, e.1.2} := by simp
  set H : Finset (Fin n) := F ∪ {e.1.1, e.1.2} with hH
  have hFH : (F.erase e.1.1).erase e.1.2 = (H.erase e.1.1).erase e.1.2 := by
    ext z
    simp only [hH, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfix : ∀ G : Finset (Fin n), partCE t α (offP ((G.erase e.1.1).erase e.1.2)) (gateCE t 0 α e X) =
      partCE t α (offP G) (gateCE t 0 α e X) := fun G => by
    rw [partCE_offP_erase, partCE_offP_erase, gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t 0 h₂,
      siteTw_regionCE_subset_fix α t 0 h₁]
  have hcomm : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      partCE t α (offP H) (gateCE t 0 α e Y) = gateCE t 0 α e (partCE t α (offP H) Y) := fun Y => by
    rw [gateCE_eq_regionCE_pair]
    refine siteTw_regionCE_partCE_comm t α (fun T hT => ?_) Y
    obtain ⟨x, hx, rfl⟩ := mem_offP.1 hT
    exact Finset.disjoint_singleton_right.2 fun h => hx (Finset.mem_union_right _ h)
  have key : partCE t α (offP F) (gateCE t 0 α e X) =
      gateCE t 0 α e (partCE t α (offP ((F.erase e.1.1).erase e.1.2)) X) := by
    rw [← hfix F, hFH, hfix H, partCE_offP_erase, partCE_offP_erase, ← hcomm, gateCE_eq_regionCE_pair,
      regionCE_regionCE_of_subset' α t 0 h₁, regionCE_regionCE_of_subset' α t 0 h₂]
  rw [key]
  exact hsN_map_le (isCondExp_gateCE t 0 α e) _

end Op

/-! ## The average over the random edge -/

/-- A cut bound of a probability vector on the pairs of at least two sites is at most one. -/
theorem IsCutBoundE.le_one {n : ℕ} (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) : c ≤ 1 := by
  obtain ⟨hw0, hw1, -, hcut⟩ := hw
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine (hcut {⟨0, by omega⟩} (Finset.singleton_nonempty _) (Finset.singleton_ne_univ _)).trans ?_
  rw [← hw1]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  exacts [hw0 e, le_rfl]

/-- The average number of ends of a random edge that lie in `F` is at least `c |F|`. -/
theorem mul_card_le_sum_ends {n : ℕ} (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    (F : Finset (Fin n)) :
    c * F.card ≤ ∑ e : Edge n, w e * ((if e.1.1 ∈ F then 1 else 0) + if e.1.2 ∈ F then 1 else 0) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h1 : ∀ z : Fin n, c ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
    intro z
    refine (hw.2.2.2 {z} (Finset.singleton_nonempty _) (Finset.singleton_ne_univ _)).trans
      (Finset.sum_le_sum fun e _ => ?_)
    have hw0 := hw.1 e
    simp only [Finset.mem_singleton]
    split_ifs <;> first | linarith | (exfalso; tauto)
  calc c * F.card = ∑ _z ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ F, ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) :=
        Finset.sum_le_sum fun z _ => h1 z
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- Removing the two ends of an edge `e` from `F` shrinks `(1 + y) ^ |F|` at least by the factor
`1 - y / (1 + y) * (number of ends of e in F) / 2`. -/
theorem pow_card_erase_le {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (F : Finset (Fin n)) (e : Edge n) :
    (1 + y) ^ ((F.erase e.1.1).erase e.1.2).card ≤ (1 + y) ^ F.card *
      (1 - y / (1 + y) / 2 * ((if e.1.1 ∈ F then 1 else 0) + if e.1.2 ∈ F then 1 else 0)) := by
  have hy1 : 0 < 1 + y := by linarith
  have hu : (1 + y) * (y / (1 + y)) = y := mul_div_cancel₀ _ hy1.ne'
  have hu0 : 0 ≤ y / (1 + y) := div_nonneg hy hy1.le
  have hu1 : 0 ≤ 1 - y / (1 + y) := sub_nonneg.2 ((div_le_one hy1).2 (by linarith))
  set u := y / (1 + y)
  have step : ∀ (G : Finset (Fin n)) (x : Fin n), x ∈ G → (1 + y) ^ (G.erase x).card = (1 + y) ^ G.card * (1 - u) := by
    intro G x hx
    rw [← Finset.card_erase_add_one hx, pow_succ, mul_assoc, mul_sub, hu]
    ring
  have hP : 0 ≤ (1 + y) ^ F.card := by positivity
  by_cases h1 : e.1.1 ∈ F <;> by_cases h2 : e.1.2 ∈ F
  · rw [step _ _ (Finset.mem_erase.2 ⟨e.2.symm, h2⟩), step _ _ h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true]
    nlinarith only [hu0, hu1]
  · rw [Finset.erase_eq_of_notMem fun h => h2 (Finset.mem_of_mem_erase h), step _ _ h1]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true, ite_false]
    linarith
  · rw [Finset.erase_eq_of_notMem h1, step _ _ h2]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true, ite_false]
    linarith
  · rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
    simp [h1, h2]

/-- The average of `(1 + y) ^ |F \ e|` over a random edge `e` is at most `(1 + (1 - c / 2) y) ^ |F|`. -/
theorem sum_mul_pow_card_erase_le {n : ℕ} (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) {y : ℝ}
    (hy : 0 ≤ y) (F : Finset (Fin n)) :
    ∑ e : Edge n, w e * (1 + y) ^ ((F.erase e.1.1).erase e.1.2).card ≤ (1 + y * (1 - c / 2)) ^ F.card := by
  have hy1 : 0 < 1 + y := by linarith
  have hu : (1 + y) * (y / (1 + y)) = y := mul_div_cancel₀ _ hy1.ne'
  have hu0 : 0 ≤ y / (1 + y) := div_nonneg hy hy1.le
  have hu1 : y / (1 + y) ≤ 1 := (div_le_one hy1).2 (by linarith)
  have hsum := mul_card_le_sum_ends hn hw F
  have hpt := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (pow_card_erase_le hy F e) (hw.1 e)
  refine hpt.trans ?_
  set u := y / (1 + y)
  set N : Edge n → ℝ := fun e => (if e.1.1 ∈ F then 1 else 0) + if e.1.2 ∈ F then 1 else 0
  have hP : 0 ≤ (1 + y) ^ F.card := by positivity
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(c / 2 * u) by
    nlinarith only [mul_le_mul (hw.le_one hn) hu1 hu0 zero_le_one]) F.card
  calc ∑ e, w e * ((1 + y) ^ F.card * (1 - u / 2 * N e))
      = ∑ e, ((1 + y) ^ F.card * w e - (1 + y) ^ F.card * (u / 2) * (w e * N e)) :=
        Finset.sum_congr rfl fun e _ => by ring
    _ = (1 + y) ^ F.card * (1 - u / 2 * ∑ e, w e * N e) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2.1]
        ring
    _ ≤ (1 + y) ^ F.card * (1 + -(c / 2 * u)) ^ F.card := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hB) hP
        linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ u / 2 by linarith)]
    _ = _ := by
        rw [← mul_pow]
        congr 1
        linear_combination (-(c / 2)) * hu

/-! ## The bound after `s` gates -/

/-- After `s` random gates the squared norm of a PSD matrix is at most `(1 + q ^ (2 k) (1 - c / 2) ^ s) ^ n` times the
squared norm after all single-site twirls. -/
theorem hsN_annChanW_le_singles {n q k t : ℕ} (hn : 2 ≤ n) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (ht : t ≤ k) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hV : V.PosSemidef) (s : ℕ) :
    hsN (annChanW t 0 α w s V) ≤
      (1 + (q : ℝ) ^ (2 * k) * (1 - c / 2) ^ s) ^ n * hsN (partCE t α (singlesP n) V) := by
  obtain ⟨hw0, hw1, hc0, -⟩ := id hw
  have hc1 := hw.le_one hn
  have hM := hsN_nonneg (partCE t α (singlesP n) V)
  have hR : (0 : ℝ) ≤ (q : ℝ) ^ (2 * k) := by positivity
  suffices h : ∀ F : Finset (Fin n), hsN (partCE t α (offP F) (annChanW t 0 α w s V)) ≤
      (1 + (q : ℝ) ^ (2 * k) * (1 - c / 2) ^ s) ^ F.card * hsN (partCE t α (singlesP n) V) by
    have h := h Finset.univ
    rwa [offP_univ, Finset.card_univ, Fintype.card_fin] at h
  induction s with
  | zero =>
    intro F
    rw [annChanW_zero, pow_zero, mul_one]
    refine (hsN_partCE_offP_le t α (by omega) ht hV F).trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact pow_le_pow_left₀ hR (by linarith) _
  | succ s ih =>
    intro F
    have hy : 0 ≤ (q : ℝ) ^ (2 * k) * (1 - c / 2) ^ s := mul_nonneg hR (pow_nonneg (by linarith) s)
    rw [annChanW_succ, avgGateCEw_apply, map_sum]
    simp only [LinearMap.map_smul]
    refine (hsN_sum_smul_le hw0 hw1 _).trans ?_
    refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      ((hsN_partCE_offP_gateCE_le t α F e _).trans (ih _)) (hw0 e)).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sum_mul_pow_card_erase_le hn hw hy F) hM

end StrongKDesign

end
