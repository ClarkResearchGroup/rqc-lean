import Mathlib

/-!
# The weighted tree of non-backtracking walks

`G` is a finite graph, `o` a root, `a ≥ 2`. The tree has the walks from `o` that never retrace an edge immediately; the
root has weight one, a child of a node with one child has half its parent's weight, a child of a node with several
children has its parent's weight divided by `a`. Only sums of weights over the walks with a given last step are needed,
and they solve a linear fixed-point equation on the pairs of sites, so no infinite tree appears.

* `mu G a o (u, v)`: total weight of the walks whose last step is `u → v`;
* `par G a o u v`: total weight of the parents of those walks; `bran G a o u v`: the part from parents with several
  children;
* `mass G a o x`: total weight of the walks ending at `x`.

## Main results

* `mu_eq`: the fixed-point equation; `mass_eq`: every walk ending at `x` has the neighbour `y` either as its parent or
  as a child, `mass x = par x y + mu (y, x)`.
* `sum_mu_le`: the total mass is at most `2 / (1 - θ)`, `θ = Q / a`.
* `zeroMass_le`: the mass of zeros is bounded by the parent weight of the disagreeing tree edges, if the ones have mass
  at least `β`.
* `inv_pow_dist_le_mass`: `a ^ (-dist o v) ≤ mass v`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n)

/-- Ratio of child weight to parent weight at a node at `u` other than the root. -/
def cfac (u : Fin n) : ℝ := if G.degree u ≤ 2 then 1 / 2 else 1 / a

/-- Ratio of child weight to parent weight at the root. -/
def rfac : ℝ := if G.degree o ≤ 1 then 1 / 2 else 1 / a

/-- The walks of length one. -/
def bvec : Fin n × Fin n → ℝ := fun p => if p.1 = o ∧ G.Adj p.1 p.2 then rfac G a o else 0

/-- One step of the walk. -/
def Top (f : Fin n × Fin n → ℝ) : Fin n × Fin n → ℝ := fun p =>
  if G.Adj p.1 p.2 then cfac G a p.1 * ∑ t ∈ (G.neighborFinset p.1).erase p.2, f (t, p.1) else 0

/-- Total weight of the walks with last step `p`. -/
def mu (p : Fin n × Fin n) : ℝ := ∑' k : ℕ, (Top G a)^[k] (bvec G a o) p

/-- Total weight of the parents of the walks with last step `u → v`. -/
def par (u v : Fin n) : ℝ :=
  (if u = o then 1 else 0) + ∑ t ∈ (G.neighborFinset u).erase v, mu G a o (t, u)

/-- The part of `par` from parents with several children. -/
def bran (u v : Fin n) : ℝ :=
  (if u = o ∧ 2 ≤ G.degree o then 1 else 0) +
    (if 3 ≤ G.degree u then ∑ t ∈ (G.neighborFinset u).erase v, mu G a o (t, u) else 0)

/-- Total weight of the walks ending at `x`. -/
def mass (x : Fin n) : ℝ := (if x = o then 1 else 0) + ∑ t ∈ G.neighborFinset x, mu G a o (t, x)

variable {G a o}

section Basic

variable (ha : 2 ≤ a)
include ha

theorem cfac_bounds (u : Fin n) : 1 / a ≤ cfac G a u ∧ cfac G a u ≤ 1 / 2 := by
  have h : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
  unfold cfac
  split_ifs
  exacts [⟨h, le_rfl⟩, ⟨le_rfl, h⟩]

theorem rfac_bounds : 1 / a ≤ rfac G a o ∧ rfac G a o ≤ 1 / 2 := by
  have h : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
  unfold rfac
  split_ifs
  exacts [⟨h, le_rfl⟩, ⟨le_rfl, h⟩]

theorem cfac_nonneg (u : Fin n) : 0 ≤ cfac G a u :=
  le_trans (by positivity) (cfac_bounds (G := G) ha u).1

theorem rfac_nonneg : 0 ≤ rfac G a o :=
  le_trans (by positivity) (rfac_bounds (G := G) (o := o) ha).1

theorem bvec_nonneg (p : Fin n × Fin n) : 0 ≤ bvec G a o p := by
  unfold bvec
  split_ifs
  exacts [rfac_nonneg ha, le_rfl]

theorem Top_nonneg {f : Fin n × Fin n → ℝ} (hf : ∀ p, 0 ≤ f p) (p : Fin n × Fin n) : 0 ≤ Top G a f p := by
  unfold Top
  split_ifs
  exacts [mul_nonneg (cfac_nonneg ha _) (sum_nonneg fun _ _ => hf _), le_rfl]

theorem iter_nonneg (k : ℕ) : ∀ p, 0 ≤ (Top G a)^[k] (bvec G a o) p := by
  induction k with
  | zero => exact bvec_nonneg ha
  | succ k ih =>
    intro p
    rw [Function.iterate_succ_apply']
    exact Top_nonneg ha ih p

end Basic

section Bounds

variable {Δ : ℕ} {Q : ℝ} (ha : 2 ≤ a) (hQ : (Δ : ℝ) - 1 ≤ Q) (hQ2 : 2 ≤ Q) (hQa : Q < a)
  (hdeg : ∀ v, G.degree v ≤ Δ)
include ha hQ hQ2 hQa hdeg

omit ha hQ hdeg in
theorem theta_bounds : 0 ≤ Q / a ∧ Q / a < 1 := by
  have h0 : (0 : ℝ) < a := by linarith
  exact ⟨div_nonneg (by linarith) h0.le, (div_lt_one h0).2 hQa⟩

omit ha in
/-- The column sums of the step are at most `θ`. -/
theorem cfac_mul_le (haQ : a ≤ Q + 2) (u : Fin n) : cfac G a u * ((G.degree u : ℝ) - 1) ≤ Q / a := by
  have h0 : (0 : ℝ) < a := by linarith
  have hhalf : 1 / 2 ≤ Q / a := by
    rw [div_le_div_iff₀ (by norm_num) h0]; linarith
  unfold cfac
  split_ifs with h
  · have : (G.degree u : ℝ) ≤ 2 := by exact_mod_cast h
    linarith
  · have : (G.degree u : ℝ) ≤ Δ := by exact_mod_cast hdeg u
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) h0.le

omit ha in
theorem sum_Top_le (haQ : a ≤ Q + 2) (S : Finset (Fin n)) {f : Fin n × Fin n → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ u ∈ S, ∑ v, Top G a f (u, v) ≤ Q / a * ∑ u ∈ S, ∑ t ∈ G.neighborFinset u, f (t, u) := by
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  have e : ∑ v, Top G a f (u, v) =
      cfac G a u * (((G.degree u : ℝ) - 1) * ∑ t ∈ G.neighborFinset u, f (t, u)) := by
    have e1 : ∑ v, Top G a f (u, v) =
        ∑ v ∈ G.neighborFinset u, cfac G a u * ∑ t ∈ (G.neighborFinset u).erase v, f (t, u) := by
      rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
      exact sum_congr rfl fun v _ => by rw [← SimpleGraph.neighborFinset_eq_filter]; rfl
    rw [e1, ← mul_sum]
    congr 1
    have e2 : ∀ v ∈ G.neighborFinset u, ∑ t ∈ (G.neighborFinset u).erase v, f (t, u) =
        (∑ t ∈ G.neighborFinset u, f (t, u)) - f (v, u) := fun v hv => by
      rw [sum_erase_eq_sub hv]
    rw [sum_congr rfl e2, sum_sub_distrib, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cfac_mul_le (a := a) hQ hQ2 hQa hdeg haQ u) (sum_nonneg fun _ _ => hf _)

omit ha hQ hQ2 hQa hdeg in
theorem sum_in_le_total {f : Fin n × Fin n → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ u, ∑ t ∈ G.neighborFinset u, f (t, u) ≤ ∑ p, f p := by
  have : ∑ p, f p = ∑ u, ∑ t, f (t, u) := by
    rw [Fintype.sum_prod_type]; exact sum_comm
  rw [this]
  exact sum_le_sum fun u _ => sum_le_univ_sum_of_nonneg fun t => hf _

omit ha in
theorem sum_bvec_le : ∑ v, bvec G a o (o, v) ≤ 2 := by
  have h0 : (0 : ℝ) < a := by linarith
  have e : ∑ v, bvec G a o (o, v) = (G.degree o : ℝ) * rfac G a o := by
    have : ∀ v, bvec G a o (o, v) = if G.Adj o v then rfac G a o else 0 := fun v => by simp [bvec]
    simp_rw [this]
    rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [e]
  unfold rfac
  split_ifs with h
  · have : (G.degree o : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have : (G.degree o : ℝ) ≤ Δ := by exact_mod_cast hdeg o
    rw [mul_one_div, div_le_iff₀ h0]
    rcases le_or_gt Q a with h' | h' <;> linarith

theorem sum_iter_le (haQ : a ≤ Q + 2) (k : ℕ) : ∑ p, (Top G a)^[k] (bvec G a o) p ≤ 2 * (Q / a) ^ k := by
  have hθ := (theta_bounds (a := a) hQ2 hQa).1
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    have : ∑ p, bvec G a o p = ∑ v, bvec G a o (o, v) := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_single o (fun u _ hu => sum_eq_zero fun v _ => by simp [bvec, hu]) (by simp)
    rw [this]
    exact sum_bvec_le hQ hQ2 hQa hdeg
  | succ k ih =>
    have hf := iter_nonneg (G := G) (o := o) ha k
    have h1 := sum_Top_le hQ hQ2 hQa hdeg haQ univ hf
    have h2 := sum_in_le_total (G := G) hf
    rw [Function.iterate_succ', Function.comp_apply, Fintype.sum_prod_type]
    calc _ ≤ _ := h1
      _ ≤ Q / a * (2 * (Q / a) ^ k) := mul_le_mul_of_nonneg_left (h2.trans ih) hθ
      _ = 2 * (Q / a) ^ (k + 1) := by ring

theorem summable_iter (haQ : a ≤ Q + 2) (p : Fin n × Fin n) :
    Summable fun k => (Top G a)^[k] (bvec G a o) p := by
  have hθ := theta_bounds (a := a) hQ2 hQa
  refine Summable.of_nonneg_of_le (fun k => iter_nonneg ha k p) (fun k => ?_)
    ((summable_geometric_of_lt_one hθ.1 hθ.2).mul_left 2)
  exact (single_le_sum (fun q _ => iter_nonneg (G := G) (o := o) ha k q) (mem_univ p)).trans
    (sum_iter_le ha hQ hQ2 hQa hdeg haQ k)

theorem mu_eq (haQ : a ≤ Q + 2) (p : Fin n × Fin n) : mu G a o p = bvec G a o p + Top G a (mu G a o) p := by
  have hs := summable_iter (G := G) (o := o) ha hQ hQ2 hQa hdeg haQ
  unfold mu
  rw [(hs p).tsum_eq_zero_add]
  congr 1
  simp only [Function.iterate_succ_apply']
  by_cases h : G.Adj p.1 p.2
  · have e : ∀ f : Fin n × Fin n → ℝ,
        Top G a f p = cfac G a p.1 * ∑ t ∈ (G.neighborFinset p.1).erase p.2, f (t, p.1) := fun f => ite_eq_left h
    simp only [e]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun t _ => hs _]
  · have e : ∀ f : Fin n × Fin n → ℝ, Top G a f p = 0 := fun f => ite_eq_right h
    simp only [e, tsum_zero]

theorem sum_mu_le (haQ : a ≤ Q + 2) : ∑ p, mu G a o p ≤ 2 / (1 - Q / a) := by
  have hθ := theta_bounds (a := a) hQ2 hQa
  have hs := summable_iter (G := G) (o := o) ha hQ hQ2 hQa hdeg haQ
  unfold mu
  rw [← Summable.tsum_finsetSum fun p _ => hs p]
  have hg := (summable_geometric_of_lt_one hθ.1 hθ.2).mul_left 2
  refine ((summable_sum fun p _ => hs p).tsum_le_tsum (sum_iter_le ha hQ hQ2 hQa hdeg haQ) hg).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hθ.1 hθ.2, div_eq_mul_inv 2]

end Bounds

section Facts

variable (ha : 2 ≤ a)
include ha

theorem mu_nonneg (p : Fin n × Fin n) : 0 ≤ mu G a o p := tsum_nonneg fun k => iter_nonneg ha k p

theorem par_nonneg (u v : Fin n) : 0 ≤ par G a o u v := by
  unfold par
  have := sum_nonneg fun t (_ : t ∈ (G.neighborFinset u).erase v) => mu_nonneg (G := G) (o := o) ha (t, u)
  split_ifs <;> linarith

theorem bran_nonneg (u v : Fin n) : 0 ≤ bran G a o u v := by
  unfold bran
  have := sum_nonneg fun t (_ : t ∈ (G.neighborFinset u).erase v) => mu_nonneg (G := G) (o := o) ha (t, u)
  split_ifs <;> linarith

theorem bran_le_par (u v : Fin n) : bran G a o u v ≤ par G a o u v := by
  unfold bran par
  have := sum_nonneg fun t (_ : t ∈ (G.neighborFinset u).erase v) => mu_nonneg (G := G) (o := o) ha (t, u)
  refine add_le_add ?_ (by split_ifs <;> linarith)
  by_cases h : u = o
  · rw [ite_eq_left h]; split_ifs <;> norm_num
  · simp [h]

theorem mass_nonneg (x : Fin n) : 0 ≤ mass G a o x := by
  unfold mass
  have := sum_nonneg fun t (_ : t ∈ G.neighborFinset x) => mu_nonneg (G := G) (o := o) ha (t, x)
  split_ifs <;> linarith

omit ha in
theorem mass_eq {x y : Fin n} (h : G.Adj x y) : mass G a o x = par G a o x y + mu G a o (y, x) := by
  unfold mass par
  have hy : y ∈ G.neighborFinset x := by simpa using h
  rw [← sum_erase_add _ _ hy, add_assoc]

end Facts

section Equation

variable {Δ : ℕ} {Q : ℝ} (ha : 2 ≤ a) (hQ : (Δ : ℝ) - 1 ≤ Q) (hQ2 : 2 ≤ Q) (hQa : Q < a)
  (hdeg : ∀ v, G.degree v ≤ Δ) (haQ : a ≤ Q + 2)
include ha hQ hQ2 hQa hdeg haQ

/-- The child weight in terms of the two kinds of parent. -/
theorem mu_adj {u v : Fin n} (h : G.Adj u v) :
    mu G a o (u, v) = rfac G a o * (if u = o then 1 else 0) +
      cfac G a u * ∑ t ∈ (G.neighborFinset u).erase v, mu G a o (t, u) := by
  rw [mu_eq ha hQ hQ2 hQa hdeg haQ]
  simp [bvec, Top, h]

theorem mu_le_par {u v : Fin n} (h : G.Adj u v) : mu G a o (u, v) ≤ par G a o u v := by
  rw [mu_adj ha hQ hQ2 hQa hdeg haQ h]
  unfold par
  have hs := sum_nonneg fun t (_ : t ∈ (G.neighborFinset u).erase v) => mu_nonneg (G := G) (o := o) ha (t, u)
  have h1 := (rfac_bounds (G := G) (o := o) ha).2
  have h2 := (cfac_bounds (G := G) ha u).2
  refine add_le_add (mul_le_of_le_one_left (by split_ifs <;> norm_num) (by linarith))
    (mul_le_of_le_one_left hs (by linarith))

theorem par_le_mu {u v : Fin n} (h : G.Adj u v) : par G a o u v ≤ a * mu G a o (u, v) := by
  rw [mu_adj ha hQ hQ2 hQa hdeg haQ h]
  unfold par
  have h0 : (0 : ℝ) < a := by linarith
  have hs := sum_nonneg fun t (_ : t ∈ (G.neighborFinset u).erase v) => mu_nonneg (G := G) (o := o) ha (t, u)
  have h1 : 1 ≤ a * rfac G a o := by
    have := mul_le_mul_of_nonneg_left (rfac_bounds (G := G) (o := o) ha).1 h0.le
    rwa [mul_one_div, div_self h0.ne'] at this
  have h2 : 1 ≤ a * cfac G a u := by
    have := mul_le_mul_of_nonneg_left (cfac_bounds (G := G) ha u).1 h0.le
    rwa [mul_one_div, div_self h0.ne'] at this
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add (le_mul_of_one_le_left (by split_ifs <;> norm_num) h1) (le_mul_of_one_le_left hs h2)

/-- **The mass of zeros is controlled by the disagreeing tree edges.** `V` is the set of ones and `J` the total parent
weight of the tree edges whose ends disagree. -/
theorem zeroMass_le (V : Finset (Fin n)) {β J : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ ∑ x ∈ V, mass G a o x)
    (hJ1 : ∑ u ∈ V, ∑ v ∈ Vᶜ, (if G.Adj u v then par G a o u v else 0) ≤ J)
    (hJ0 : ∑ u ∈ Vᶜ, ∑ v ∈ V, (if G.Adj u v then par G a o u v else 0) ≤ J) :
    ∑ x ∈ Vᶜ, mass G a o x ≤
      (1 / (1 - Q / a) + (1 + 2 / (1 - Q / a)) / ((1 - Q / a) * β)) * J := by
  have hθ := theta_bounds (a := a) hQ2 hQa
  have hnn := fun p => mu_nonneg (G := G) (o := o) ha p
  set μ := mu G a o with hμ
  have hsupp : ∀ u v, ¬ G.Adj u v → μ (u, v) = 0 := fun u v h => by
    rw [hμ, mu_eq ha hQ hQ2 hQa hdeg haQ]; simp [bvec, Top, h]
  have hin : ∀ x, ∑ t ∈ G.neighborFinset x, μ (t, x) = ∑ t, μ (t, x) := fun x => by
    refine sum_subset (subset_univ _) fun t _ ht => hsupp _ _ ?_
    rw [SimpleGraph.mem_neighborFinset] at ht
    exact fun h => ht h.symm
  -- the part of a set of sites carried by its incoming steps
  set I : Finset (Fin n) → ℝ := fun S => ∑ x ∈ S, ∑ t, μ (t, x) with hI
  have hmass : ∀ S : Finset (Fin n), ∑ x ∈ S, mass G a o x = (if o ∈ S then 1 else 0) + I S := fun S => by
    simp only [mass, sum_add_distrib, sum_ite_eq', hI]
    congr 1
    exact sum_congr rfl fun x _ => hin x
  have hsplit : ∀ S : Finset (Fin n), I S = (∑ u ∈ Sᶜ, ∑ v ∈ S, μ (u, v)) + ∑ u ∈ S, ∑ v ∈ S, μ (u, v) := by
    intro S
    have : I S = ∑ u, ∑ v ∈ S, μ (u, v) := sum_comm
    rw [this, ← sum_compl_add_sum S]
  have hstay : ∀ S : Finset (Fin n), ∑ u ∈ S, ∑ v ∈ S, μ (u, v) ≤ (if o ∈ S then 2 else 0) + Q / a * I S := by
    intro S
    have h1 : ∑ u ∈ S, ∑ v ∈ S, μ (u, v) ≤ ∑ u ∈ S, ∑ v, (bvec G a o (u, v) + Top G a μ (u, v)) := by
      refine sum_le_sum fun u _ => ?_
      refine (sum_le_univ_sum_of_nonneg fun v => hnn _).trans_eq (sum_congr rfl fun v _ => ?_)
      exact mu_eq ha hQ hQ2 hQa hdeg haQ (u, v)
    simp only [sum_add_distrib] at h1
    have h2 : ∑ u ∈ S, ∑ v, bvec G a o (u, v) ≤ if o ∈ S then 2 else 0 := by
      have : ∀ u, ∑ v, bvec G a o (u, v) = if u = o then ∑ v, bvec G a o (o, v) else 0 := by
        intro u
        by_cases h : u = o
        · rw [ite_eq_left h, h]
        · rw [ite_eq_right h]
          exact sum_eq_zero fun v _ => by simp [bvec, h]
      rw [sum_congr rfl fun u _ => this u, sum_ite_eq']
      split_ifs
      exacts [sum_bvec_le hQ hQ2 hQa hdeg, le_rfl]
    have h3 := sum_Top_le hQ hQ2 hQa hdeg haQ S hnn
    have h4 : ∑ u ∈ S, ∑ t ∈ G.neighborFinset u, μ (t, u) = I S := sum_congr rfl fun x _ => hin x
    rw [h4] at h3
    linarith
  have hcross : ∀ S T : Finset (Fin n), ∑ u ∈ S, ∑ v ∈ T, μ (u, v) ≤
      ∑ u ∈ S, ∑ v ∈ T, (if G.Adj u v then par G a o u v else 0) := by
    intro S T
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    split_ifs with h
    exacts [mu_le_par ha hQ hQ2 hQa hdeg haQ h, (hsupp u v h).le]
  have hZ1 : I Vᶜ ≤ J + (if o ∈ Vᶜ then 2 else 0) + Q / a * I Vᶜ := by
    have h1 := hsplit Vᶜ
    rw [compl_compl] at h1
    have h2 := (hcross V Vᶜ).trans hJ1
    have h3 := hstay Vᶜ
    linarith
  have hgap : 0 < 1 - Q / a := by linarith [hθ.2]
  have hJnn : 0 ≤ J := le_trans (sum_nonneg fun u _ => sum_nonneg fun v _ => by
    split_ifs
    exacts [par_nonneg ha u v, le_rfl]) hJ1
  have hInn : ∀ S, 0 ≤ I S := fun S => sum_nonneg fun x _ => sum_nonneg fun t _ => hnn _
  have hK : 0 ≤ (1 + 2 / (1 - Q / a)) / ((1 - Q / a) * β) := by
    have := hgap
    positivity
  rw [hmass, add_mul, one_div_mul_eq_div]
  by_cases ho : o ∈ V
  · have ho' : o ∉ Vᶜ := by simpa using ho
    rw [ite_eq_right ho'] at hZ1 ⊢
    have h1 : I Vᶜ ≤ J / (1 - Q / a) := by
      rw [le_div_iff₀ hgap]; linarith
    have h2 := mul_nonneg hK hJnn
    linarith
  · have ho' : o ∈ Vᶜ := by simpa using ho
    rw [ite_eq_left ho'] at hZ1 ⊢
    have hO : I V ≤ J + Q / a * I V := by
      have h1 := hsplit V
      have h2 := (hcross Vᶜ V).trans hJ0
      have h3 := hstay V
      rw [ite_eq_right ho] at h3
      linarith
    have hβI : β ≤ I V := by
      rw [hmass, ite_eq_right ho, zero_add] at hβ1; exact hβ1
    have hJβ : (1 - Q / a) * β ≤ J := by
      have := mul_le_mul_of_nonneg_left hβI hgap.le
      linarith
    have h1 : I Vᶜ ≤ J / (1 - Q / a) + 2 / (1 - Q / a) := by
      rw [← add_div, le_div_iff₀ hgap]; linarith
    have h2 : 1 + 2 / (1 - Q / a) ≤ (1 + 2 / (1 - Q / a)) / ((1 - Q / a) * β) * J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hgap hβ)]
      exact mul_le_mul_of_nonneg_left hJβ (by positivity)
    linarith

theorem sum_mass_le : ∑ x, mass G a o x ≤ 1 + 2 / (1 - Q / a) := by
  unfold mass
  rw [sum_add_distrib]
  refine add_le_add (by simp) (le_trans ?_ (sum_mu_le (o := o) ha hQ hQ2 hQa hdeg haQ))
  exact sum_in_le_total (G := G) fun p => mu_nonneg ha p

/-- Every site has a copy of weight at least `a ^ (-distance)`. -/
theorem inv_pow_dist_le_mass (hG : G.Connected) (v : Fin n) : (1 / a) ^ G.dist o v ≤ mass G a o v := by
  have h0 : (0 : ℝ) < a := by linarith
  obtain ⟨p, hp, hlen⟩ := (hG.preconnected o v).exists_path_of_dist
  rcases Nat.eq_zero_or_pos (G.dist o v) with h | h
  · have hov : o = v := (hG.dist_eq_zero_iff).1 h
    rw [h, pow_zero, mass, ite_eq_left hov.symm]
    have := sum_nonneg fun t (_ : t ∈ G.neighborFinset v) => mu_nonneg (G := G) (o := o) ha (t, v)
    linarith
  · have key : ∀ i, i < p.length → (1 / a) ^ (i + 1) ≤ mu G a o (p.getVert i, p.getVert (i + 1)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hadj := p.adj_getVert_succ hi
        rw [mu_adj ha hQ hQ2 hQa hdeg haQ hadj, p.getVert_zero, ite_eq_left rfl, mul_one, pow_one]
        have hs := sum_nonneg fun t (_ : t ∈ (G.neighborFinset o).erase (p.getVert 1)) =>
          mu_nonneg (G := G) (o := o) ha (t, o)
        have := mul_nonneg (cfac_nonneg (G := G) ha o) hs
        linarith [(rfac_bounds (G := G) (o := o) ha).1]
      | succ i ih =>
        intro hi
        have hi' : i < p.length := by omega
        have hadj := p.adj_getVert_succ hi
        have hprev := p.adj_getVert_succ hi'
        rw [mu_adj ha hQ hQ2 hQa hdeg haQ hadj]
        have hne : p.getVert i ≠ p.getVert (i + 1 + 1) := by
          intro he
          have h1 : i ∈ {j | j ≤ p.length} := by simp; omega
          have h2 : i + 1 + 1 ∈ {j | j ≤ p.length} := by simp; omega
          have := hp.getVert_injOn h1 h2 he
          omega
        have hmem : p.getVert i ∈ (G.neighborFinset (p.getVert (i + 1))).erase (p.getVert (i + 1 + 1)) := by
          rw [mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hne, hprev.symm⟩
        have h1 := (ih hi').trans (single_le_sum
          (f := fun t => mu G a o (t, p.getVert (i + 1))) (fun t _ => mu_nonneg ha _) hmem)
        have h2 := mul_le_mul (cfac_bounds (G := G) ha (p.getVert (i + 1))).1 h1
          (pow_nonneg (by positivity) _) (cfac_nonneg ha _)
        have h3 := mul_nonneg (rfac_nonneg (G := G) (o := o) ha)
          (show (0 : ℝ) ≤ if p.getVert (i + 1) = o then 1 else 0 by split_ifs <;> norm_num)
        rw [pow_succ']
        linarith
    have hk := key (p.length - 1) (by omega)
    have e : p.length - 1 + 1 = p.length := by omega
    have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [e, p.getVert_length] at hk hadj
    rw [← hlen, mass]
    have h1 := single_le_sum (f := fun t => mu G a o (t, v)) (fun t _ => mu_nonneg ha _)
      (show p.getVert (p.length - 1) ∈ G.neighborFinset v by
        rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm)
    have h2 : (0 : ℝ) ≤ if v = o then 1 else 0 := by split_ifs <;> norm_num
    linarith

end Equation

end StrongKDesign.Diam

end
