import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap

/-!
# Relative-error `k`-designs from random edges: sites that no gate has touched

## Main results

* `hsN_annChanW_le_singles`: after `s` further random gates the squared norm is at most `∏ x, (1 + R (1 - d x / 2) ^ s)`
  times the squared norm after the twirls of all single sites, with `R = q ^ (2 k)`, if a random gate acts on the site
  `x` with probability at least `d x`.

## Lemmas used in the proof

* `offP F`: the list of the single sites outside `F`, so that `partCE (offP F)` twirls every site outside `F`.
* `hsN_partCE_offP_le`: `‖E_(offP F) V‖² ≤ R ^ |F| ‖E_(singlesP n) V‖²`.
* `hsN_partCE_offP_gateCE_le`: a gate removes its two ends from the set `F` of sites without a twirl.
* `sum_mul_prod_erase_le`: the average of `∏ x ∈ F \ e, (1 + y x)` is at most `∏ x ∈ F, (1 + (1 - d x / 2) y x)`.

**Proof idea.** Let `J s F` be the squared norm after `s` random gates and the single-site twirls outside `F`. Without
gates `J 0 F ≤ R ^ |F| J 0 ∅`, because the identity on one site is at most `R` times the twirl in completely positive
order. A gate on `e` contains the twirls of its two ends, so `J (s + 1) F` is at most the average of `J s (F \ e)`. The
site `x` is an end of `e` with probability at least `d x`, which gives
`J s F ≤ ∏ x ∈ F, (1 + R (1 - d x / 2) ^ s) J 0 ∅` by induction and the inequality `1 - ∑ a ≤ ∏ (1 - a)`. Take `F` to
be the set of all sites.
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

/-- If all cuts have weight at least `c`, then a random gate acts on every site with probability at least `c`. -/
theorem IsCutBoundE.le_site {n : ℕ} (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) (z : Fin n) :
    c ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine (hw.2.2.2 {z} (Finset.singleton_nonempty _) (Finset.singleton_ne_univ _)).trans
    (Finset.sum_le_sum fun e _ => ?_)
  have hw0 := hw.1 e
  simp only [Finset.mem_singleton]
  split_ifs <;> first | linarith | (exfalso; tauto)

/-- A product of numbers in `[0, 1]` is at least one minus the sum of the differences to `1`. -/
theorem one_sub_sum_le_prod {ι : Type*} (F : Finset ι) {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i ∈ F, a i ≤ ∏ i ∈ F, (1 - a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x F hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 x))
    have h3 := mul_nonneg (h0 x) (Finset.sum_nonneg fun i (_ : i ∈ F) => h0 i)
    linarith

/-- The weighted number of ends of a random edge that lie in `F` is on average at least `∑ x ∈ F, d x u x`. -/
theorem sum_le_sum_ends {n : ℕ} {w : Edge n → ℝ} {d u : Fin n → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hd : ∀ z, d z ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0))
    (F : Finset (Fin n)) :
    ∑ x ∈ F, d x * u x ≤
      ∑ e : Edge n, w e * ((if e.1.1 ∈ F then u e.1.1 else 0) + if e.1.2 ∈ F then u e.1.2 else 0) := by
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hd x) (hu x)).trans (le_of_eq ?_)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq]

/-- Removing the two ends of an edge `e` from `F` shrinks `∏ x ∈ F, (1 + y x)` at least by the factor `1 - u / 2`, where
`u` is the sum of `y x / (1 + y x)` over the ends `x` of `e` in `F`. -/
theorem prod_erase_le {n : ℕ} {y : Fin n → ℝ} (hy : ∀ x, 0 ≤ y x) (F : Finset (Fin n)) (e : Edge n) :
    ∏ x ∈ (F.erase e.1.1).erase e.1.2, (1 + y x) ≤ (∏ x ∈ F, (1 + y x)) *
      (1 - ((if e.1.1 ∈ F then y e.1.1 / (1 + y e.1.1) else 0) +
        if e.1.2 ∈ F then y e.1.2 / (1 + y e.1.2) else 0) / 2) := by
  have hy1 : ∀ x, 0 < 1 + y x := fun x => by linarith [hy x]
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun x => y x / (1 + y x) := ⟨_, rfl⟩
  have hu' : ∀ x, y x / (1 + y x) = u x := fun x => by rw [hu]
  have hu0 : ∀ x, 0 ≤ u x := fun x => by rw [← hu']; exact div_nonneg (hy x) (hy1 x).le
  have hu1 : ∀ x, u x ≤ 1 := fun x => by rw [← hu']; exact (div_le_one (hy1 x)).2 (by linarith)
  have step : ∀ (G : Finset (Fin n)) (x : Fin n), x ∈ G →
      ∏ z ∈ G.erase x, (1 + y z) = (∏ z ∈ G, (1 + y z)) * (1 - u x) := by
    intro G x hx
    rw [← Finset.mul_prod_erase G _ hx, ← hu']
    have := (hy1 x).ne'
    field_simp
    ring
  have hP : 0 ≤ ∏ x ∈ F, (1 + y x) := Finset.prod_nonneg fun x _ => (hy1 x).le
  simp only [hu']
  by_cases h1 : e.1.1 ∈ F <;> by_cases h2 : e.1.2 ∈ F
  · rw [step _ _ (Finset.mem_erase.2 ⟨e.2.symm, h2⟩), step _ _ h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true]
    nlinarith only [mul_nonneg (hu0 e.1.1) (sub_nonneg.2 (hu1 e.1.2)),
      mul_nonneg (hu0 e.1.2) (sub_nonneg.2 (hu1 e.1.1))]
  · rw [Finset.erase_eq_of_notMem fun h => h2 (Finset.mem_of_mem_erase h), step _ _ h1]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true, ite_false]
    linarith [hu0 e.1.1]
  · rw [Finset.erase_eq_of_notMem h1, step _ _ h2]
    refine mul_le_mul_of_nonneg_left ?_ hP
    simp only [h1, h2, ite_true, ite_false]
    linarith [hu0 e.1.2]
  · rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
    simp [h1, h2]

/-- The average of `∏ x ∈ F \ e, (1 + y x)` over a random edge `e` is at most `∏ x ∈ F, (1 + (1 - d x / 2) y x)`, if the
site `x` is an end of `e` with probability at least `d x`. -/
theorem sum_mul_prod_erase_le {n : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {d y : Fin n → ℝ}
    (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1)
    (hd : ∀ z, d z ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0))
    (hy : ∀ x, 0 ≤ y x) (F : Finset (Fin n)) :
    ∑ e : Edge n, w e * ∏ x ∈ (F.erase e.1.1).erase e.1.2, (1 + y x) ≤ ∏ x ∈ F, (1 + y x * (1 - d x / 2)) := by
  have hy1 : ∀ x, 0 < 1 + y x := fun x => by linarith [hy x]
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun x => y x / (1 + y x) := ⟨_, rfl⟩
  have hu' : ∀ x, y x / (1 + y x) = u x := fun x => by rw [hu]
  have hu0 : ∀ x, 0 ≤ u x := fun x => by rw [← hu']; exact div_nonneg (hy x) (hy1 x).le
  have hu1 : ∀ x, u x ≤ 1 := fun x => by rw [← hu']; exact (div_le_one (hy1 x)).2 (by linarith)
  have hpt := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (prod_erase_le hy F e) (hw0 e)
  simp only [hu'] at hpt
  have hsum := sum_le_sum_ends hu0 hd F
  refine hpt.trans ?_
  set N : Edge n → ℝ := fun e => (if e.1.1 ∈ F then u e.1.1 else 0) + if e.1.2 ∈ F then u e.1.2 else 0
  have hP : 0 ≤ ∏ x ∈ F, (1 + y x) := Finset.prod_nonneg fun x _ => (hy1 x).le
  have hB := one_sub_sum_le_prod F (a := fun x => d x * u x / 2)
    (fun x => by have := mul_nonneg (hd0 x) (hu0 x); linarith)
    (fun x => by have := mul_le_mul (hd1 x) (hu1 x) (hu0 x) zero_le_one; linarith)
  rw [← Finset.sum_div] at hB
  calc ∑ e, w e * ((∏ x ∈ F, (1 + y x)) * (1 - N e / 2))
      = ∑ e, ((∏ x ∈ F, (1 + y x)) * w e - (∏ x ∈ F, (1 + y x)) / 2 * (w e * N e)) :=
        Finset.sum_congr rfl fun e _ => by ring
    _ = (∏ x ∈ F, (1 + y x)) * (1 - (∑ e, w e * N e) / 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
        ring
    _ ≤ (∏ x ∈ F, (1 + y x)) * ∏ x ∈ F, (1 - d x * u x / 2) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hB) hP
        linarith
    _ = _ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← hu']
        have := (hy1 x).ne'
        field_simp
        ring

/-! ## The bound after `s` gates -/

/-- After `s` random gates the squared norm of a PSD matrix is at most `∏ x, (1 + q ^ (2 k) (1 - d x / 2) ^ s)` times
the squared norm after all single-site twirls, if a random gate acts on the site `x` with probability at least `d x`. -/
theorem hsN_annChanW_le_singles {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (ht : t ≤ k) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {d : Fin n → ℝ}
    (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1)
    (hd : ∀ z, d z ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0))
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hV : V.PosSemidef) (s : ℕ) :
    hsN (annChanW t 0 α w s V) ≤
      (∏ x, (1 + (q : ℝ) ^ (2 * k) * (1 - d x / 2) ^ s)) * hsN (partCE t α (singlesP n) V) := by
  have hM := hsN_nonneg (partCE t α (singlesP n) V)
  have hR : (0 : ℝ) ≤ (q : ℝ) ^ (2 * k) := by positivity
  suffices h : ∀ F : Finset (Fin n), hsN (partCE t α (offP F) (annChanW t 0 α w s V)) ≤
      (∏ x ∈ F, (1 + (q : ℝ) ^ (2 * k) * (1 - d x / 2) ^ s)) * hsN (partCE t α (singlesP n) V) by
    have h := h Finset.univ
    rwa [offP_univ] at h
  induction s with
  | zero =>
    intro F
    simp only [annChanW_zero, pow_zero, mul_one, Finset.prod_const]
    refine (hsN_partCE_offP_le t α (by omega) ht hV F).trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact pow_le_pow_left₀ hR (by linarith) _
  | succ s ih =>
    intro F
    have hy : ∀ x, 0 ≤ (q : ℝ) ^ (2 * k) * (1 - d x / 2) ^ s := fun x =>
      mul_nonneg hR (pow_nonneg (by linarith [hd1 x]) s)
    rw [annChanW_succ, avgGateCEw_apply, map_sum]
    simp only [LinearMap.map_smul]
    refine (hsN_sum_smul_le hw0 hw1 _).trans ?_
    refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      ((hsN_partCE_offP_gateCE_le t α F e _).trans (ih _)) (hw0 e)).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    simp only [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sum_mul_prod_erase_le hw0 hw1 hd0 hd1 hd hy F) hM

end StrongKDesign

end
