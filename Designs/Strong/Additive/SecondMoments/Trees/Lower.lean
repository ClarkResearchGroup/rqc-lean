import Designs.Strong.Additive.SecondMoments.Trees.LowerStatement
import Designs.Strong.Additive.SecondMoments.Trees.Chain.Basic
import Designs.Strong.Additive.SecondMoments.Trees.QuietBranch

/-!
# Lower bound for the voter chain on the complete `d`-ary tree

Paper proof: `Notes/13_12_crossing_lower_bound.tex`, Theorem 7, with a simplified doubling step in place of
Proposition 6(d). Write `w = treeW root par`, `ε = 1/(n-1)` (the weight `edgeW` of a tree edge), `Q = q²`,
`p = coefP q`, `ϑ = 1/(2Q)` (`treeTheta`), `κ = 2Q/(d+2)` (`treeKappa`), `β = d κ²` (`treeBeta`),
`Y_T(V, v) = occSum q w 0 T V v`.

## Definitions (namespace `StrongDesign`)

* `SubQuiet q root par T a z`: for every `V` disjoint from `darySub par z` and `T' ≤ T`,
  `Y_{T'}(V, z) ≤ a · Y_{T'}(V, par z)`; for `z ≠ root` it is equivalent to
  `Quiet q w 0 T a (par z) (darySub par z)` (`quiet_sub_iff`).
* `treeN n q = ⌊(n - 1)/(2 p q²)⌋₊`.

## Main results

* `site_step` (one site of the tree, with errors) and `subQuiet_kappa` (inheritance: if the subtrees of the children
  of `z` are `ϑ`-quiet then the subtree of `z` is `κ`-quiet).
* `tree_doubling` (doubling the horizon): if every subtree of height `≥ h` is `ϑ`-quiet for `T` gates, then every
  subtree of height `≥ h + r` (`r ≥ 1`) is `(κ + β^r p T/(n-1))`-quiet for `2T` gates.
* `tree_quiet_level`: every subtree of height `≥ ℓ(ℓ+1)/2` is `ϑ`-quiet for `2^ℓ treeN n q` gates.
* `treeVoterLower : TreeVoterLower` (`LowerStatement.lean`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H q : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Constants -/

/-- The quietness level `ϑ = 1/(2 q²)`. -/
def treeTheta (q : ℕ) : ℝ := 1 / (2 * (q : ℝ) ^ 2)

/-- The inherited quietness level `κ = 2 q²/(d + 2)`. -/
def treeKappa (q d : ℕ) : ℝ := 2 * (q : ℝ) ^ 2 / ((d : ℝ) + 2)

/-- The contraction factor `β = d κ²` of the doubling step. -/
def treeBeta (q d : ℕ) : ℝ := d * treeKappa q d ^ 2

/-- The denominator `(d + 2)/(2 (q² + 1))` of one site. -/
def treeDen (q d : ℕ) : ℝ := ((d : ℝ) + 2) / (2 * ((q : ℝ) ^ 2 + 1))

/-- The initial horizon `⌊(n - 1)/(2 p q²)⌋₊`. -/
def treeN (n q : ℕ) : ℕ := ⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊

theorem sq_pos_of_one_le (hq : 1 ≤ q) : (0 : ℝ) < (q : ℝ) ^ 2 :=
  pow_pos (Nat.cast_pos.2 (by omega)) 2

theorem coefP_pos (hq : 1 ≤ q) : 0 < coefP q := by
  have h := sq_pos_of_one_le hq
  unfold coefP
  exact div_pos h (by linarith)

theorem treeTheta_pos (hq : 1 ≤ q) : 0 < treeTheta q := by
  have h := sq_pos_of_one_le hq
  unfold treeTheta
  exact div_pos one_pos (by linarith)

theorem treeKappa_nonneg : 0 ≤ treeKappa q d := by
  unfold treeKappa; positivity

theorem treeDen_pos : 0 < treeDen q d := by
  unfold treeDen; positivity

theorem treeBeta_nonneg : 0 ≤ treeBeta q d := by
  unfold treeBeta; have := treeKappa_nonneg (q := q) (d := d); positivity

theorem treeDen_eq (hq : 1 ≤ q) :
    (1 - coefP q) * ((d : ℝ) + 1) - coefP q * treeTheta q * d = treeDen q d := by
  have h := sq_pos_of_one_le hq
  have h1 : (q : ℝ) ^ 2 ≠ 0 := h.ne'
  have h2 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold coefP treeTheta treeDen
  field_simp
  ring

theorem coefP_eq_kappa_mul (hq : 1 ≤ q) : coefP q = treeKappa q d * treeDen q d := by
  have h := sq_pos_of_one_le hq
  have h2 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h3 : (d : ℝ) + 2 ≠ 0 := by positivity
  unfold coefP treeKappa treeDen
  field_simp

theorem one_sub_coefP_sub (hq : 1 ≤ q) :
    (1 - coefP q) - coefP q * treeTheta q = 1 / (2 * ((q : ℝ) ^ 2 + 1)) := by
  have h := sq_pos_of_one_le hq
  have h1 : (q : ℝ) ^ 2 ≠ 0 := h.ne'
  have h2 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold coefP treeTheta
  field_simp
  ring

theorem treeKappa_le_half (hq : 1 ≤ q) (hd : 8 * q ^ 4 ≤ d) : treeKappa q d ≤ treeTheta q / 2 := by
  have h := sq_pos_of_one_le hq
  have hd' : (8 : ℝ) * (q : ℝ) ^ 4 ≤ d := by exact_mod_cast hd
  unfold treeKappa treeTheta
  rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos (mul_pos two_pos h) two_pos)]
  nlinarith

theorem treeKappa_le_theta (hq : 1 ≤ q) (hd : 8 * q ^ 4 ≤ d) : treeKappa q d ≤ treeTheta q := by
  have := treeKappa_le_half hq hd
  have := treeTheta_pos hq
  linarith

theorem treeBeta_le_half (hd : 8 * q ^ 4 ≤ d) : treeBeta q d ≤ 1 / 2 := by
  have hd' : (8 : ℝ) * (q : ℝ) ^ 4 ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdd : (8 : ℝ) * (q : ℝ) ^ 4 * d ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_right hd' hd0
  unfold treeBeta treeKappa
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

theorem eps_pos (hn : 2 ≤ n) : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_pos.2 (by linarith)

/-! ## Occupation sums at discount `0` -/

section Occ

variable {w : Edge n → ℝ}

theorem occSum_zero_eq (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    occSum q w 0 T V v = ∑ t ∈ range T, occ q w t V v := by
  simp [occSum]

theorem occ_le_one_of (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (t : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    occ q w t V v ≤ 1 := by
  calc occ q w t V v ≤ ∑ D, (annVoter q w ^ t) V D :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => annVoter_pow_nonneg hw t V D
    _ = 1 := annVoter_pow_row_sum hw1 t V

theorem occSum_zero_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (s : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    occSum q w 0 s V v ≤ s := by
  rw [occSum_zero_eq]
  calc ∑ t ∈ range s, occ q w t V v ≤ ∑ t ∈ range s, (1 : ℝ) :=
        sum_le_sum fun t _ => occ_le_one_of hw hw1 t V v
    _ = s := by simp

theorem occSum_zero_mono (hw : ∀ e, 0 ≤ w e) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) (V : Finset (Fin n)) (v : Fin n) :
    occSum q w 0 T₁ V v ≤ occSum q w 0 T₂ V v := by
  rw [occSum_zero_eq, occSum_zero_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun t _ _ => occ_nonneg hw t V v

/-- Markov property at time `T` for the occupation sum. -/
theorem occSum_zero_add (q : ℕ) (w : Edge n → ℝ) (T s : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    occSum q w 0 (T + s) V v =
      occSum q w 0 T V v + ∑ D, (annVoter q w ^ T) V D * occSum q w 0 s D v := by
  simp only [occSum_zero_eq]
  rw [sum_range_add]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [occ_eq, annVoter_pow_add_apply_sum]
  exact sum_congr rfl fun D _ => by rw [occ_eq]

theorem hit_nonneg (hw : ∀ e, 0 ≤ w e) (T : ℕ) (V B : Finset (Fin n)) : 0 ≤ hit q w T V B :=
  sum_nonneg fun D _ => annVoter_pow_nonneg hw T V D

end Occ

/-! ## Tree weights -/

/-- `edgeW` of the tree weights: `1/(n-1)` on the tree edges, `0` elsewhere. -/
theorem edgeW_treeW (tr : IsDaryTree d H root par ht) (u v : Fin n) :
    edgeW (treeW root par) u v =
      if (u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u) then 1 / ((n : ℝ) - 1) else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [edgeW_self, ite_eq_right]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact tr.par_ne_self h1 h2
  · have key : ∀ e : Edge n, treeW root par e = if (e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∨
        (e.1.2 ≠ root ∧ par e.1.2 = e.1.1) then 1 / (2 * ((n : ℝ) - 1)) else 0 := fun e => rfl
    unfold edgeW
    simp only [ne_eq, huv, not_false_eq_true, ↓reduceDIte]
    rw [key, key]
    dsimp only
    by_cases h : (u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u)
    · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h]
      simp only [one_div, mul_inv]
      ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), ite_eq_right h, add_zero]

theorem edgeW_par (tr : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    edgeW (treeW root par) (par z) z = 1 / ((n : ℝ) - 1) := by
  rw [edgeW_treeW tr, ite_eq_left (Or.inr ⟨hz, rfl⟩)]

theorem edgeW_ne_zero (tr : IsDaryTree d H root par ht) {u v : Fin n} (h : edgeW (treeW root par) u v ≠ 0) :
    (u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u) := by
  rw [edgeW_treeW tr] at h
  by_contra hc
  rw [ite_eq_right hc] at h
  exact h rfl

/-- Only the root `z` of a subtree is joined to `par z`. -/
theorem sum_sub_edgeW (tr : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) (f : Fin n → ℝ) :
    ∑ x ∈ darySub par z, edgeW (treeW root par) (par z) x * f x = 1 / ((n : ℝ) - 1) * f z := by
  rw [sum_eq_single_of_mem z (mem_darySub_self z), edgeW_par tr hz]
  intro x hx hxz
  rw [edgeW_treeW tr, ite_eq_right, zero_mul]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [← h2] at hx
    exact tr.par_not_mem_darySub hz (mem_darySub_of_par_mem hx)
  · have := IsDaryTree.par_mem_darySub hx hxz
    rw [h2] at this
    exact tr.par_not_mem_darySub hz this

theorem branchW_sub (tr : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    branchW (treeW root par) (par z) (darySub par z) = 1 / ((n : ℝ) - 1) := by
  have h := sum_sub_edgeW tr hz (fun _ => 1)
  simp only [mul_one] at h
  exact h

theorem isBranch_sub (tr : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    IsBranch (treeW root par) (par z) (darySub par z) := by
  refine ⟨tr.par_not_mem_darySub hz, fun x hx u hu hup => ?_⟩
  by_contra hne
  rcases edgeW_ne_zero tr hne with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [← h2] at hx
    exact hu (mem_darySub_of_par_mem hx)
  · by_cases hxz : x = z
    · subst hxz; exact hup h2.symm
    · have := IsDaryTree.par_mem_darySub hx hxz
      rw [h2] at this
      exact hu this

/-! ## Children subtrees -/

/-- The subtrees of the children of `z`. -/
def childSubs (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Finset (Finset (Fin n)) :=
  (daryChildren root par z).image (darySub par)

theorem darySub_injOn (tr : IsDaryTree d H root par ht) {z : Fin n} :
    Set.InjOn (darySub par) (daryChildren root par z : Set (Fin n)) := by
  intro c hc c' hc' h
  by_contra hne
  have hmem : c ∈ darySub par c' := by rw [← h]; exact mem_darySub_self c
  exact disjoint_left.1 (tr.darySub_disjoint hc hc' hne) (mem_darySub_self c) hmem

theorem image_darySub_pairwise (tr : IsDaryTree d H root par ht) {z : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ daryChildren root par z) :
    ((S.image (darySub par) : Set (Finset (Fin n)))).PairwiseDisjoint id := by
  intro B hB B' hB' hne
  rw [coe_image] at hB hB'
  obtain ⟨c, hc, rfl⟩ := hB
  obtain ⟨c', hc', rfl⟩ := hB'
  have hcc : c ≠ c' := fun h => hne (by rw [h])
  exact tr.darySub_disjoint (hS hc) (hS hc') hcc

theorem card_childSubs (tr : IsDaryTree d H root par ht) {z : Fin n} (hz1 : 1 ≤ ht z) :
    (childSubs root par z).card = d := by
  rw [childSubs, card_image_of_injOn (darySub_injOn tr), tr.card_daryChildren hz1]

theorem sum_branchW_childSubs (tr : IsDaryTree d H root par ht) {z : Fin n} (hz1 : 1 ≤ ht z) :
    ∑ B ∈ childSubs root par z, branchW (treeW root par) z B = d * (1 / ((n : ℝ) - 1)) := by
  have h : ∀ c ∈ daryChildren root par z, branchW (treeW root par) z (darySub par c) = 1 / ((n : ℝ) - 1) := by
    intro c hc
    obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc
    rw [← hpc]
    exact branchW_sub tr hcr
  rw [childSubs, sum_image (darySub_injOn tr), sum_congr rfl h, sum_const, tr.card_daryChildren hz1,
    nsmul_eq_mul]

theorem siteW_ge (tr : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) (hz1 : 1 ≤ ht z) :
    ((d : ℝ) + 1) * (1 / ((n : ℝ) - 1)) ≤ siteW (treeW root par) z := by
  have hdisj : ∀ B ∈ childSubs root par z, Disjoint ({par z} : Finset (Fin n)) B := by
    intro B hB
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hB
    rw [disjoint_singleton_left]
    intro hmem
    exact tr.par_not_mem_darySub hz (darySub_subset_of_child hc hmem)
  have h := sum_branchW_le (w := treeW root par) (fun e => treeW_nonneg e) z (childSubs root par z)
    (image_darySub_pairwise tr subset_rfl) {par z} hdisj
  rw [sum_branchW_childSubs tr hz1, sum_singleton, edgeW_par tr hz] at h
  linarith

theorem siteW_root_ge (tr : IsDaryTree d H root par ht) (hH : 1 ≤ H) :
    (d : ℝ) * (1 / ((n : ℝ) - 1)) ≤ siteW (treeW root par) root := by
  have h := sum_branchW_le (w := treeW root par) (fun e => treeW_nonneg e) root (childSubs root par root)
    (image_darySub_pairwise tr subset_rfl) ∅ fun _ _ => disjoint_empty_left _
  rw [sum_branchW_childSubs tr (by rw [tr.ht_root]; exact hH), sum_empty, add_zero] at h
  exact h

theorem quietDen_ge (tr : IsDaryTree d H root par ht) (hq : 1 ≤ q) {z : Fin n} (hz : z ≠ root)
    (hz1 : 1 ≤ ht z) :
    1 / ((n : ℝ) - 1) * treeDen q d ≤ quietDen q (treeW root par) 0 (treeTheta q) (par z) z := by
  unfold quietDen
  rw [edgeW_par tr hz]
  have hs := siteW_ge tr hz hz1
  have hc : 0 ≤ (1 - coefP q) - coefP q * treeTheta q := by rw [one_sub_coefP_sub hq]; positivity
  have m1 := mul_le_mul_of_nonneg_left hs hc
  have e2 : 1 / ((n : ℝ) - 1) * treeDen q d =
      ((1 - coefP q) - coefP q * treeTheta q) * (((d : ℝ) + 1) * (1 / ((n : ℝ) - 1))) +
        coefP q * treeTheta q * (1 / ((n : ℝ) - 1)) := by
    rw [← treeDen_eq hq]; ring
  linarith

theorem quietKappa_le (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) {z : Fin n}
    (hz : z ≠ root) (hz1 : 1 ≤ ht z) :
    quietKappa q (treeW root par) 0 (treeTheta q) (par z) z ≤ treeKappa q d := by
  have hD := quietDen_ge tr hq hz hz1 (d := d)
  have hpos : 0 < 1 / ((n : ℝ) - 1) * treeDen q d := mul_pos (eps_pos hn) treeDen_pos
  unfold quietKappa
  rw [edgeW_par tr hz, div_le_iff₀ (hpos.trans_le hD)]
  calc coefP q * (1 / ((n : ℝ) - 1)) = treeKappa q d * (1 / ((n : ℝ) - 1) * treeDen q d) := by
        rw [coefP_eq_kappa_mul hq (d := d)]; ring
    _ ≤ treeKappa q d * quietDen q (treeW root par) 0 (treeTheta q) (par z) z :=
        mul_le_mul_of_nonneg_left hD treeKappa_nonneg

/-! ## Simple form of quietness for subtrees -/

/-- The subtree of `z` is `a`-quiet for `T` gates, written with `Y_{T'}(V, z) ≤ a Y_{T'}(V, par z)`. -/
def SubQuiet (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (T : ℕ) (a : ℝ) (z : Fin n) : Prop :=
  ∀ V : Finset (Fin n), Disjoint V (darySub par z) → ∀ T' ≤ T,
    occSum q (treeW root par) 0 T' V z ≤ a * occSum q (treeW root par) 0 T' V (par z)

theorem quiet_sub_iff (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) {z : Fin n} (hz : z ≠ root) {T : ℕ}
    {a : ℝ} : Quiet q (treeW root par) 0 T a (par z) (darySub par z) ↔ SubQuiet q root par T a z := by
  have hε := eps_pos hn
  constructor
  · intro h V hV T' hT'
    have h1 := h V hV T' hT'
    rw [sum_sub_edgeW tr hz (occSum q (treeW root par) 0 T' V), branchW_sub tr hz] at h1
    have h2 : 1 / ((n : ℝ) - 1) * occSum q (treeW root par) 0 T' V z ≤
        1 / ((n : ℝ) - 1) * (a * occSum q (treeW root par) 0 T' V (par z)) := by linarith
    exact le_of_mul_le_mul_left h2 hε
  · intro h V hV T' hT'
    rw [sum_sub_edgeW tr hz (occSum q (treeW root par) 0 T' V), branchW_sub tr hz]
    have := mul_le_mul_of_nonneg_left (h V hV T' hT') hε.le
    linarith

/-! ## One site of the tree -/

/-- **One site, with errors**: if every child `c` of `z` has `Y(V, c) ≤ ϑ Y(V, z) + E`, then
`Y(V, z) ≤ κ (Y(V, par z) + d E)`. -/
theorem site_step (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) {z : Fin n} (hz : z ≠ root)
    (hz1 : 1 ≤ ht z) {V : Finset (Fin n)} (hV : Disjoint V (darySub par z)) (T' : ℕ) (E : ℝ)
    (hc : ∀ c ∈ daryChildren root par z,
      occSum q (treeW root par) 0 T' V c ≤ treeTheta q * occSum q (treeW root par) 0 T' V z + E) :
    occSum q (treeW root par) 0 T' V z ≤
      treeKappa q d * (occSum q (treeW root par) 0 T' V (par z) + d * E) := by
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hw1 : ∑ e, treeW root par e = 1 := tr.sum_treeW hn
  have hε := eps_pos hn
  have hzV : z ∉ V := fun h => disjoint_left.1 hV h (mem_darySub_self z)
  have he : ∀ B ∈ childSubs root par z,
      ∑ x ∈ B, edgeW (treeW root par) z x * occSum q (treeW root par) 0 T' V x ≤
        treeTheta q * branchW (treeW root par) z B * occSum q (treeW root par) 0 T' V z +
          1 / ((n : ℝ) - 1) * E := by
    intro B hB
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hB
    obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc'
    have h1 := sum_sub_edgeW tr hcr (occSum q (treeW root par) 0 T' V)
    have h2 := branchW_sub tr hcr
    rw [hpc] at h1 h2
    rw [h1, h2]
    have h3 := mul_le_mul_of_nonneg_left (hc c hc') hε.le
    linarith
  have hS := site_le hq hw hw1 (le_refl (0 : ℝ)) T' hzV (childSubs root par z)
    (image_darySub_pairwise tr subset_rfl) (fun _ => 1 / ((n : ℝ) - 1) * E) he
  simp only [sum_const, card_childSubs tr hz1, nsmul_eq_mul, sum_branchW_childSubs tr hz1] at hS
  have hsupp : ∀ u ∈ univ.filter (fun u => u ∉ (childSubs root par z).biUnion id),
      edgeW (treeW root par) u z * occSum q (treeW root par) 0 T' V u ≠ 0 → u ∈ ({par z} : Finset (Fin n)) := by
    intro u hu hne
    rw [mem_singleton]
    rcases edgeW_ne_zero tr (left_ne_zero_of_mul hne) with ⟨hu1, hu2⟩ | ⟨_, hu2⟩
    · exact absurd (mem_biUnion.2 ⟨darySub par u, mem_image.2 ⟨u, mem_daryChildren.2 ⟨hu1, hu2⟩, rfl⟩,
        mem_darySub_self u⟩) (mem_filter.1 hu).2
    · exact hu2.symm
  have hout := sum_le_sum_of_support
    (fun u => edgeW (treeW root par) u z * occSum q (treeW root par) 0 T' V u)
    (fun u => mul_nonneg (edgeW_nonneg hw u z) (occSum_nonneg hw le_rfl T' V u)) hsupp
  rw [sum_singleton, edgeW_par tr hz] at hout
  have hsite := siteW_ge tr hz hz1
  have hY : 0 ≤ occSum q (treeW root par) 0 T' V z := occSum_nonneg hw le_rfl T' V z
  have hp := Coins.coefP_nonneg q
  have h1p := Coins.one_sub_coefP_nonneg q
  have m1 := mul_nonneg (mul_nonneg h1p (sub_nonneg.2 hsite)) hY
  have m2 := mul_le_mul_of_nonneg_left hout hp
  have e1 : ((1 - coefP q) * (((d : ℝ) + 1) * (1 / ((n : ℝ) - 1))) -
      coefP q * treeTheta q * (d * (1 / ((n : ℝ) - 1)))) * occSum q (treeW root par) 0 T' V z =
      1 / ((n : ℝ) - 1) * treeDen q d * occSum q (treeW root par) 0 T' V z := by
    rw [← treeDen_eq hq]; ring
  have e2 : coefP q * (1 / ((n : ℝ) - 1) * occSum q (treeW root par) 0 T' V (par z)) +
      coefP q * (d * (1 / ((n : ℝ) - 1) * E)) =
      1 / ((n : ℝ) - 1) * treeDen q d *
        (treeKappa q d * (occSum q (treeW root par) 0 T' V (par z) + d * E)) := by
    rw [coefP_eq_kappa_mul hq (d := d)]; ring
  have key : 1 / ((n : ℝ) - 1) * treeDen q d * occSum q (treeW root par) 0 T' V z ≤
      1 / ((n : ℝ) - 1) * treeDen q d *
        (treeKappa q d * (occSum q (treeW root par) 0 T' V (par z) + d * E)) := by
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hε treeDen_pos)

/-- **Inheritance**: if the subtrees of the children of `z` are `ϑ`-quiet for `T` gates, the subtree of `z` is
`κ`-quiet for `T` gates. -/
theorem subQuiet_kappa (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) {T : ℕ} {z : Fin n}
    (hz : z ≠ root) (hz1 : 1 ≤ ht z)
    (hch : ∀ c ∈ daryChildren root par z, SubQuiet q root par T (treeTheta q) c) :
    SubQuiet q root par T (treeKappa q d) z := by
  intro V hV T' hT'
  have h := site_step tr hn hq hz hz1 hV T' 0 fun c hc => by
    have hpc := (mem_daryChildren.1 hc).2
    have := hch c hc V (hV.mono_right (darySub_subset_of_child hc)) T' hT'
    rw [hpc] at this
    linarith
  rwa [mul_zero, add_zero] at h

/-! ## Doubling the horizon -/

/-- The claim `A_j` of the doubling step: for `z ≠ root` with `ht z ≥ h + j`, `V` disjoint from the subtree of
`z` and `T'' ≤ 2T`, `Y_{T''}(z) ≤ a_j Y_{T''}(par z) + β^j (p T/(n-1)) Y_{min T'' T}(par z)` with `a_0 = ϑ` and
`a_j = κ` for `j ≥ 1`. -/
theorem tree_doubling_aux (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) (hd : 8 * q ^ 4 ≤ d)
    {T h : ℕ} (hQ : ∀ c, c ≠ root → h ≤ ht c → SubQuiet q root par T (treeTheta q) c) :
    ∀ j : ℕ, ∀ z, z ≠ root → h + j ≤ ht z → ∀ V : Finset (Fin n), Disjoint V (darySub par z) →
      ∀ T'' ≤ 2 * T, occSum q (treeW root par) 0 T'' V z ≤
        (if j = 0 then treeTheta q else treeKappa q d) * occSum q (treeW root par) 0 T'' V (par z) +
          treeBeta q d ^ j * (coefP q * T / ((n : ℝ) - 1)) *
            occSum q (treeW root par) 0 (min T'' T) V (par z) := by
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hw1 : ∑ e, treeW root par e = 1 := tr.sum_treeW hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp := Coins.coefP_nonneg q
  have hη : 0 ≤ coefP q * T / ((n : ℝ) - 1) := div_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) hn1.le
  have hϑ := treeTheta_pos hq
  intro j
  induction j with
  | zero =>
    intro z hz hzh V hV T'' hT''
    rw [ite_eq_left rfl, pow_zero, one_mul]
    have hYm : 0 ≤ coefP q * T / ((n : ℝ) - 1) * occSum q (treeW root par) 0 (min T'' T) V (par z) :=
      mul_nonneg hη (occSum_nonneg hw le_rfl _ V _)
    by_cases hTT : T'' ≤ T
    · have := hQ z hz (by omega) V hV T'' hTT
      linarith
    · obtain ⟨s, rfl⟩ : ∃ s, T'' = T + s := ⟨T'' - T, by omega⟩
      have hs : s ≤ T := by omega
      rw [min_eq_right (by omega : T ≤ T + s), occSum_zero_add q _ T s V z, occSum_zero_add q _ T s V (par z)]
      have h1 := hQ z hz (by omega) V hV T le_rfl
      have hD : ∀ D : Finset (Fin n), occSum q (treeW root par) 0 s D z ≤
          treeTheta q * occSum q (treeW root par) 0 s D (par z) +
            s * (if (D ∩ darySub par z).Nonempty then 1 else 0) := by
        intro D
        by_cases hDz : (D ∩ darySub par z).Nonempty
        · rw [ite_eq_left hDz, mul_one]
          have := occSum_zero_le (q := q) hw hw1 s D z
          have := mul_nonneg hϑ.le (occSum_nonneg (q := q) hw le_rfl s D (par z))
          linarith
        · rw [ite_eq_right hDz, mul_zero, add_zero]
          exact hQ z hz (by omega) D
            (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hDz)) s hs
      have h2 : ∑ D, (annVoter q (treeW root par) ^ T) V D * occSum q (treeW root par) 0 s D z ≤
          ∑ D, (annVoter q (treeW root par) ^ T) V D * (treeTheta q * occSum q (treeW root par) 0 s D (par z) +
            s * (if (D ∩ darySub par z).Nonempty then 1 else 0)) :=
        sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hD D) (annVoter_pow_nonneg hw T V D)
      have h3 : ∑ D, (annVoter q (treeW root par) ^ T) V D * (treeTheta q * occSum q (treeW root par) 0 s D (par z) +
            s * (if (D ∩ darySub par z).Nonempty then 1 else 0)) =
          treeTheta q * ∑ D, (annVoter q (treeW root par) ^ T) V D * occSum q (treeW root par) 0 s D (par z) +
            s * hit q (treeW root par) T V (darySub par z) := by
        rw [hit_eq, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun D _ => by ring
      have hbB := isBranch_sub tr hz
      have h4 : hit q (treeW root par) T V (darySub par z) ≤
          coefP q * (1 / ((n : ℝ) - 1)) * occSum q (treeW root par) 0 T V (par z) := by
        have := hit_le_sum_occ (q := q) hw hw1 hbB.1 hbB.2 hV T
        have hb := branchW_sub tr hz
        unfold branchW at hb
        rwa [hb, ← occSum_zero_eq] at this
      have hYT : 0 ≤ occSum q (treeW root par) 0 T V (par z) := occSum_nonneg hw le_rfl T V (par z)
      have h5 : (s : ℝ) * hit q (treeW root par) T V (darySub par z) ≤
          T * (coefP q * (1 / ((n : ℝ) - 1)) * occSum q (treeW root par) 0 T V (par z)) :=
        mul_le_mul (Nat.cast_le.2 hs) h4 (hit_nonneg hw T V _) (Nat.cast_nonneg T)
      have e : coefP q * T / ((n : ℝ) - 1) * occSum q (treeW root par) 0 T V (par z) =
          T * (coefP q * (1 / ((n : ℝ) - 1)) * occSum q (treeW root par) 0 T V (par z)) := by ring
      linarith
  | succ j ih =>
    intro z hz hzh V hV T'' hT''
    rw [ite_eq_right (by omega : j + 1 ≠ 0)]
    have hz1 : 1 ≤ ht z := by omega
    have hκz : SubQuiet q root par T (treeKappa q d) z :=
      subQuiet_kappa tr hn hq hz hz1 fun c hc =>
        hQ c (mem_daryChildren.1 hc).1 (by have := tr.ht_child hc; omega)
    have hstep := site_step tr hn hq hz hz1 hV T''
      (treeBeta q d ^ j * (coefP q * T / ((n : ℝ) - 1)) * occSum q (treeW root par) 0 (min T'' T) V z)
      fun c hc => by
        obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc
        have hcz := tr.ht_child hc
        have := ih c hcr (by omega) V (hV.mono_right (darySub_subset_of_child hc)) T'' hT''
        rw [hpc] at this
        have ha : (if j = 0 then treeTheta q else treeKappa q d) ≤ treeTheta q := by
          split_ifs
          · exact le_rfl
          · exact treeKappa_le_theta hq hd
        have := mul_le_mul_of_nonneg_right ha (occSum_nonneg (q := q) hw le_rfl T'' V z)
        linarith
    have hm := hκz V hV (min T'' T) (min_le_right _ _)
    have hβ : treeBeta q d ^ (j + 1) = treeBeta q d ^ j * (d * treeKappa q d ^ 2) := by
      rw [pow_succ]; rfl
    rw [hβ]
    have hcoef : 0 ≤ treeKappa q d * d * treeBeta q d ^ j * (coefP q * T / ((n : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg treeKappa_nonneg (Nat.cast_nonneg d))
        (pow_nonneg treeBeta_nonneg j)) hη
    have := mul_le_mul_of_nonneg_left hm hcoef
    linarith

/-- **Doubling the horizon**: if every subtree of height `≥ h` is `ϑ`-quiet for `T` gates, every subtree of
height `≥ h + r` (`r ≥ 1`) is `(κ + β^r p T/(n-1))`-quiet for `2T` gates. -/
theorem tree_doubling (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) (hd : 8 * q ^ 4 ≤ d)
    {T h : ℕ}
    (hQ : ∀ c, c ≠ root → h ≤ ht c → Quiet q (treeW root par) 0 T (treeTheta q) (par c) (darySub par c))
    {r : ℕ} (hr : 1 ≤ r) {z : Fin n} (hz : z ≠ root) (hzh : h + r ≤ ht z) :
    Quiet q (treeW root par) 0 (2 * T)
      (treeKappa q d + treeBeta q d ^ r * (coefP q * T / ((n : ℝ) - 1))) (par z) (darySub par z) := by
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [quiet_sub_iff tr hn hz]
  intro V hV T' hT'
  have h1 := tree_doubling_aux tr hn hq hd (fun c hc hch => (quiet_sub_iff tr hn hc).1 (hQ c hc hch))
    r z hz hzh V hV T' hT'
  rw [ite_eq_right (by omega : r ≠ 0)] at h1
  have hmono := occSum_zero_mono (q := q) hw (min_le_left T' T) V (par z)
  have hc : 0 ≤ treeBeta q d ^ r * (coefP q * T / ((n : ℝ) - 1)) :=
    mul_nonneg (pow_nonneg treeBeta_nonneg r)
      (div_nonneg (mul_nonneg (Coins.coefP_nonneg q) (Nat.cast_nonneg _)) hn1.le)
  have := mul_le_mul_of_nonneg_left hmono hc
  linarith

/-- **Quiet subtrees at level `ℓ`**: every subtree of height `≥ ℓ(ℓ+1)/2` is `ϑ`-quiet for `2^ℓ treeN n q`
gates. -/
theorem tree_quiet_level (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) (hd : 8 * q ^ 4 ≤ d) :
    ∀ ℓ : ℕ, ∀ z, z ≠ root → ℓ * (ℓ + 1) / 2 ≤ ht z →
      Quiet q (treeW root par) 0 (2 ^ ℓ * treeN n q) (treeTheta q) (par z) (darySub par z) := by
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp := coefP_pos hq
  have hQ := sq_pos_of_one_le hq
  have hbase : coefP q * (treeN n q : ℝ) / ((n : ℝ) - 1) ≤ treeTheta q := by
    have hfl : (treeN n q : ℝ) ≤ ((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2) :=
      Nat.floor_le (div_nonneg hn1.le (mul_pos (mul_pos two_pos hp) hQ).le)
    rw [div_le_iff₀ hn1, treeTheta]
    calc coefP q * (treeN n q : ℝ) ≤ coefP q * (((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfl hp.le
      _ = 1 / (2 * (q : ℝ) ^ 2) * ((n : ℝ) - 1) := by
          field_simp
  have hη0 : 0 ≤ coefP q * (treeN n q : ℝ) / ((n : ℝ) - 1) :=
    div_nonneg (mul_nonneg hp.le (Nat.cast_nonneg _)) hn1.le
  intro ℓ
  induction ℓ with
  | zero =>
    intro z hz _
    rw [pow_zero, one_mul]
    refine quiet_not_entered hw (tr.sum_treeW hn) (isBranch_sub tr hz) ?_
    rw [branchW_sub tr hz]
    have : coefP q * (treeN n q : ℝ) * (1 / ((n : ℝ) - 1)) = coefP q * (treeN n q : ℝ) / ((n : ℝ) - 1) := by
      ring
    linarith
  | succ ℓ ih =>
    intro z hz hzh
    have hh : (ℓ + 1) * (ℓ + 1 + 1) / 2 = ℓ * (ℓ + 1) / 2 + (ℓ + 1) := by
      rw [show (ℓ + 1) * (ℓ + 1 + 1) = ℓ * (ℓ + 1) + (ℓ + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    rw [hh] at hzh
    rw [show 2 ^ (ℓ + 1) * treeN n q = 2 * (2 ^ ℓ * treeN n q) by ring]
    refine (tree_doubling tr hn hq hd ih (r := ℓ + 1) (by omega) hz hzh).mono_level hw le_rfl ?_
    have hκ2 := treeKappa_le_half hq hd
    have hβ := treeBeta_le_half (q := q) hd
    have hβ0 := treeBeta_nonneg (q := q) (d := d)
    have hpow : treeBeta q d ^ (ℓ + 1) ≤ (1 / 2) ^ (ℓ + 1) := pow_le_pow_left₀ hβ0 hβ _
    have hcast : coefP q * ((2 ^ ℓ * treeN n q : ℕ) : ℝ) / ((n : ℝ) - 1) =
        2 ^ ℓ * (coefP q * (treeN n q : ℝ) / ((n : ℝ) - 1)) := by
      push_cast; ring
    rw [hcast]
    have h2 : treeBeta q d ^ (ℓ + 1) * (2 ^ ℓ * (coefP q * (treeN n q : ℝ) / ((n : ℝ) - 1))) ≤
        (1 / 2) ^ (ℓ + 1) * (2 ^ ℓ * treeTheta q) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hbase (by positivity)) (mul_nonneg (by positivity) hη0)
        (by positivity)
    have h3 : (1 / 2 : ℝ) ^ (ℓ + 1) * 2 ^ ℓ = 1 / 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have h4 : (1 / 2 : ℝ) ^ (ℓ + 1) * (2 ^ ℓ * treeTheta q) = treeTheta q / 2 := by
      rw [← mul_assoc, h3]; ring
    linarith

/-! ## The theorem -/

/-- The ancestor of `x` at depth `i` when `x` is at depth `m`. -/
def treeAnc (par : Fin n → Fin n) (x : Fin n) (m i : ℕ) : Fin n := par^[m - i] x

/-- The side branches at the `i`-th site of the path: the subtrees of the children of `b i`, except that of
`b (i + 1)` when `i < M`. -/
def treePathSubs (root : Fin n) (par : Fin n → Fin n) (b : ℕ → Fin n) (M i : ℕ) : Finset (Finset (Fin n)) :=
  ((daryChildren root par (b i)).filter (fun c => i < M → c ≠ b (i + 1))).image (darySub par)

theorem treeAnc_ht (tr : IsDaryTree d H root par ht) {x : Fin n} {m : ℕ} (hx : ht x + m = H) {i : ℕ}
    (hi : i ≤ m) : ht (treeAnc par x m i) = H - i := by
  unfold treeAnc
  rw [tr.ht_iterate]
  omega

theorem treeAnc_par {x : Fin n} {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    par (treeAnc par x m i) = treeAnc par x m (i - 1) := by
  unfold treeAnc
  rw [show m - (i - 1) = (m - i) + 1 by omega]
  exact (Function.iterate_succ_apply' par (m - i) x).symm

theorem treeAnc_self (x : Fin n) (m : ℕ) : treeAnc par x m m = x := by
  unfold treeAnc
  rw [Nat.sub_self]
  rfl

theorem treeVoterLower : TreeVoterLower := by
  intro n q d H root par ht tr hq hd ℓ m x hm hH hx T hT
  have hq1 : 1 ≤ q := by omega
  have hxr : x ≠ root := by
    intro h
    rw [h, tr.ht_root] at hx
    omega
  have hn : 2 ≤ n := by
    have h1 := x.isLt
    have h2 := root.isLt
    have h3 : x.val ≠ root.val := fun h => hxr (Fin.ext h)
    omega
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hw1 : ∑ e, treeW root par e = 1 := tr.sum_treeW hn
  change occ q (treeW root par) T {root} x ≤ _
  rcases Nat.eq_zero_or_pos T with rfl | hT1
  · rw [occ_zero, ite_eq_right (by simpa using hxr)]
    positivity
  have hε := eps_pos hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd0 : (0 : ℝ) < d := by
    have h4 : 0 < q ^ 4 := pow_pos (by omega) 4
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by norm_num) h4) hd)
  -- the path from the root to `x`
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Fin n, b = treeAnc par x m := ⟨_, rfl⟩
  have hbht : ∀ i, i ≤ m → ht (b i) = H - i := fun i hi => by rw [hb]; exact treeAnc_ht tr hx hi
  have hbpar : ∀ i, 1 ≤ i → i ≤ m → par (b i) = b (i - 1) := fun i h1 h2 => by
    rw [hb]; exact treeAnc_par h1 h2
  have hbm : b m = x := by rw [hb]; exact treeAnc_self x m
  have hbM : b (m - 1) = par x := by rw [← hbpar m hm le_rfl, hbm]
  have hb0 : b 0 = root := (tr.ht_eq_iff _).1 (by rw [hbht 0 (Nat.zero_le _)]; omega)
  have hbne : ∀ i, 1 ≤ i → i ≤ m → b i ≠ root := by
    intro i h1 h2 h
    have := hbht i h2
    rw [h, tr.ht_root] at this
    omega
  -- quiet subtrees
  have hLm : ℓ * (ℓ + 1) / 2 ≤ H - m := Nat.le_sub_of_add_le hH
  have hTq : ∀ c, c ≠ root → H - m ≤ ht c →
      Quiet q (treeW root par) 0 T (treeTheta q) (par c) (darySub par c) := fun c hc hch =>
    (tree_quiet_level tr hn hq1 hd ℓ c hc (hLm.trans hch)).mono_time hT
  have hfacts : ∀ i, i ≤ m - 1 → ∀ c, c ∈ daryChildren root par (b i) → (i < m - 1 → c ≠ b (i + 1)) →
      Quiet q (treeW root par) 0 T (treeTheta q) (b i) (darySub par c) ∧ b 0 ∉ darySub par c ∧
        (1 ≤ i → b (i - 1) ∉ darySub par c) ∧ (i < m - 1 → b (i + 1) ∉ darySub par c) := by
    intro i hi c hc hne
    obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc
    have hcht := tr.ht_child hc
    have hbi := hbht i (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hTq c hcr (by omega)
      rwa [hpc] at this
    · rw [hb0]; exact tr.root_not_mem_darySub hcr
    · intro hi1 hmem
      have h1 := tr.ht_le_of_mem_darySub hmem
      have h2 := hbht (i - 1) (by omega)
      omega
    · intro hlt hmem
      have hci : b (i + 1) ∈ daryChildren root par (b i) :=
        mem_daryChildren.2 ⟨hbne (i + 1) (by omega) (by omega),
          by rw [hbpar (i + 1) (by omega) (by omega), Nat.add_sub_cancel]⟩
      exact disjoint_left.1 (tr.darySub_disjoint hc hci (hne hlt)) hmem (mem_darySub_self _)
  -- side branches
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → Finset (Finset (Fin n)), Bs = treePathSubs root par b (m - 1) := ⟨_, rfl⟩
  have hmemBs : ∀ i B, B ∈ Bs i ↔
      ∃ c, (c ∈ daryChildren root par (b i) ∧ (i < m - 1 → c ≠ b (i + 1))) ∧ darySub par c = B := by
    intro i B
    rw [hBs]
    unfold treePathSubs
    rw [mem_image]
    simp only [mem_filter]
  have hpw : ∀ i, ((Bs i : Set (Finset (Fin n)))).PairwiseDisjoint id := fun i => by
    rw [hBs]
    unfold treePathSubs
    exact image_darySub_pairwise tr (filter_subset _ _)
  have hchildBs : ∀ i u, u ∈ daryChildren root par (b i) → ¬ (i < m - 1 ∧ u = b (i + 1)) →
      ∃ B ∈ Bs i, u ∈ B := fun i u hu h =>
    ⟨darySub par u, (hmemBs i _).2 ⟨u, ⟨hu, fun hlt heq => h ⟨hlt, heq⟩⟩, rfl⟩, mem_darySub_self u⟩
  -- the constants along the path
  have hκi : ∀ i, 1 ≤ i → i ≤ m - 1 →
      0 < quietDen q (treeW root par) 0 (treeTheta q) (b (i - 1)) (b i) ∧
        quietKappa q (treeW root par) 0 (treeTheta q) (b (i - 1)) (b i) ≤ treeKappa q d := by
    intro i hi1 hi
    rw [← hbpar i hi1 (by omega)]
    have hz := hbne i hi1 (by omega)
    have hz1 : 1 ≤ ht (b i) := by rw [hbht i (by omega)]; omega
    exact ⟨lt_of_lt_of_le (mul_pos hε treeDen_pos) (quietDen_ge tr hq1 hz hz1),
      quietKappa_le tr hn hq1 hz hz1⟩
  have hP : CrossPath q (treeW root par) 0 T (treeTheta q) {b 0} b (m - 1) Bs := by
    refine ⟨?_, ?_, fun i _ _ => hpw i, ?_, ?_⟩
    · intro i hi j hj h
      have h1 := hbht i (by omega)
      have h2 := hbht j (by omega)
      rw [h] at h1
      omega
    · intro i hi1 him h
      rw [mem_singleton] at h
      have h1 := hbht i (by omega)
      have h2 := hbht 0 (by omega)
      rw [h] at h1
      omega
    · intro i hi1 him B hB
      obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := (hmemBs i B).1 hB
      obtain ⟨f1, f2, f3, f4⟩ := hfacts i him c hc1 hc2
      exact ⟨f1, disjoint_singleton_left.2 f2, f3 hi1, f4⟩
    · intro i hi1 him u hu
      rcases edgeW_ne_zero tr hu with ⟨hu1, hu2⟩ | ⟨_, hu2⟩
      · by_cases h : i < m - 1 ∧ u = b (i + 1)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hchildBs i u (mem_daryChildren.2 ⟨hu1, hu2⟩) h))
      · exact Or.inl (by rw [← hu2, hbpar i hi1 (by omega)])
  have hquiet0 : ∀ B ∈ Bs 0, Quiet q (treeW root par) 0 T (treeTheta q) (b 0) B ∧ b 0 ∉ B ∧
      (1 ≤ m - 1 → b 1 ∉ B) := by
    intro B hB
    obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := (hmemBs 0 B).1 hB
    obtain ⟨f1, f2, -, f4⟩ := hfacts 0 (Nat.zero_le _) c hc1 hc2
    exact ⟨f1, f2, fun h => f4 (by omega)⟩
  have hcover0 : ∀ u, edgeW (treeW root par) u (b 0) ≠ 0 →
      (1 ≤ m - 1 ∧ u = b 1) ∨ ∃ B ∈ Bs 0, u ∈ B := by
    intro u hu
    rcases edgeW_ne_zero tr hu with ⟨hu1, hu2⟩ | ⟨h0, _⟩
    · by_cases h : 0 < m - 1 ∧ u = b (0 + 1)
      · exact Or.inl h
      · exact Or.inr (hchildBs 0 u (mem_daryChildren.2 ⟨hu1, hu2⟩) h)
    · exact absurd hb0 h0
  have hsite0 := siteW_root_ge tr (by omega : 1 ≤ H) (d := d)
  have hc1 := one_sub_coefP_sub hq1
  have hden_eq : (1 - coefP q) * siteW (treeW root par) (b 0) + 0 -
      coefP q * treeTheta q * siteW (treeW root par) (b 0) =
      1 / (2 * ((q : ℝ) ^ 2 + 1)) * siteW (treeW root par) root := by
    rw [hb0, ← hc1]; ring
  have hpos : 0 < 1 / (2 * ((q : ℝ) ^ 2 + 1)) * ((d : ℝ) * (1 / ((n : ℝ) - 1))) :=
    mul_pos (by positivity) (mul_pos hd0 hε)
  have hden_ge : 1 / (2 * ((q : ℝ) ^ 2 + 1)) * ((d : ℝ) * (1 / ((n : ℝ) - 1))) ≤
      1 / (2 * ((q : ℝ) ^ 2 + 1)) * siteW (treeW root par) root :=
    mul_le_mul_of_nonneg_left hsite0 (by positivity)
  have hden0 : 0 < (1 - coefP q) * siteW (treeW root par) (b 0) + 0 -
      coefP q * treeTheta q * siteW (treeW root par) (b 0) := by
    rw [hden_eq]; exact hpos.trans_le hden_ge
  have hbB : IsBranch (treeW root par) (b (m - 1)) (darySub par x) := by
    rw [hbM]; exact isBranch_sub tr hxr
  have hB0 : b 0 ∉ darySub par x := by
    rw [hb0]; exact tr.root_not_mem_darySub hxr
  have hmain := crossing_seed_hit hq1 hw hw1 (le_refl (0 : ℝ)) (treeTheta_pos hq1).le hP
    (fun i h1 h2 => (hκi i h1 h2).1)
    (fun i h1 h2 => (hκi i (by omega) h2).2.trans (treeKappa_le_theta hq1 hd))
    (hpw 0) hquiet0 hcover0
    (fun h => (hκi 1 le_rfl h).2.trans (treeKappa_le_theta hq1 hd)) hden0 hT1 hbB hB0
  have hprod : ∏ j ∈ Icc 1 (m - 1), quietKappa q (treeW root par) 0 (treeTheta q) (b (j - 1)) (b j) ≤
      treeKappa q d ^ (m - 1) := by
    calc _ ≤ ∏ j ∈ Icc 1 (m - 1), treeKappa q d :=
          Finset.prod_le_prod₀ (fun j hj => quietKappa_nonneg hw (hκi j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).1)
            (fun j hj => (hκi j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).2)
      _ = _ := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hnum0 : 0 ≤ coefP q * (1 / ((n : ℝ) - 1)) * treeKappa q d ^ (m - 1) :=
    mul_nonneg (mul_nonneg (Coins.coefP_nonneg q) hε.le) (pow_nonneg treeKappa_nonneg _)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_one_le hq1
  have hn1' : (n : ℝ) - 1 ≠ 0 := hn1.ne'
  have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
  have hQ1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  calc occ q (treeW root par) T {root} x
      ≤ hit q (treeW root par) T {root} (darySub par x) := occ_le_hit hw T {root} (mem_darySub_self x)
    _ = hit q (treeW root par) T {b 0} (darySub par x) := by rw [hb0]
    _ ≤ _ := hmain
    _ = coefP q * (1 / ((n : ℝ) - 1)) *
          (∏ j ∈ Icc 1 (m - 1), quietKappa q (treeW root par) 0 (treeTheta q) (b (j - 1)) (b j)) /
          (1 / (2 * ((q : ℝ) ^ 2 + 1)) * siteW (treeW root par) root) := by
        rw [hbM, branchW_sub tr hxr, hden_eq]; ring
    _ ≤ coefP q * (1 / ((n : ℝ) - 1)) * treeKappa q d ^ (m - 1) /
          (1 / (2 * ((q : ℝ) ^ 2 + 1)) * siteW (treeW root par) root) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (mul_nonneg (Coins.coefP_nonneg q) hε.le))
          (hpos.trans_le hden_ge).le
    _ ≤ coefP q * (1 / ((n : ℝ) - 1)) * treeKappa q d ^ (m - 1) /
          (1 / (2 * ((q : ℝ) ^ 2 + 1)) * ((d : ℝ) * (1 / ((n : ℝ) - 1)))) :=
        div_le_div_of_nonneg_left hnum0 hpos hden_ge
    _ = 2 * (q : ℝ) ^ 2 / d * treeKappa q d ^ (m - 1) := by
        unfold coefP
        field_simp

end StrongDesign
