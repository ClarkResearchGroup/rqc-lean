import Designs.Strong.Additive.SecondMoments.Trees.LowerStatement
import Designs.Strong.Additive.SecondMoments.Trees.Chain.Basic
import Designs.Strong.Additive.SecondMoments.Trees.QuietBranch

/-!
# Lower bound for the voter chain on the complete `d`-ary tree

Paper proof: `Notes/13_12_crossing_lower_bound.tex`, Theorem 7, with a simplified doubling step in place of
Proposition 6(d), and with the quietness of the branches along the path from the root in place of the crossing bound
(Theorem 4). Write `w = treeW root par`, `ε = 1/(n-1)` (the weight `edgeW` of a tree edge), `Q = q²`,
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
* `root_occSum_le`, `path_occSum_le`: from the start set `{root}`, `Y_T(root) ≤ 2 (Q + 1)/(d ε)`, and `Y_T(z) ≤ κ^j Y_T(root)`
  for `z` at depth `j`, if the subtrees below are `ϑ`-quiet.
* `treeVoterLower : TreeVoterLower` (`LowerStatement.lean`): a site `x` at depth `m` is entered from `par x`, with
  probability at most `p ε Y_T(par x)`.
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

/-- **At the root**: if the subtrees of the children of the root are `ϑ`-quiet for `T` gates, the chain started at
`{root}` has `d Y_T(root)/(2 (q² + 1) (n - 1)) ≤ 1`. -/
theorem root_occSum_le (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) (hH : 1 ≤ H) {T : ℕ}
    (hch : ∀ c ∈ daryChildren root par root, SubQuiet q root par T (treeTheta q) c) :
    1 / (2 * ((q : ℝ) ^ 2 + 1)) * (d * (1 / ((n : ℝ) - 1))) * occSum q (treeW root par) 0 T {root} root ≤ 1 := by
  have hw : ∀ e, 0 ≤ treeW root par e := fun e => treeW_nonneg e
  have hr1 : 1 ≤ ht root := by rw [tr.ht_root]; exact hH
  have he : ∀ B ∈ childSubs root par root,
      ∑ x ∈ B, edgeW (treeW root par) root x * occSum q (treeW root par) 0 T {root} x ≤
        treeTheta q * branchW (treeW root par) root B * occSum q (treeW root par) 0 T {root} root + 0 := by
    intro B hB
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hB
    obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc
    have h1 := (quiet_sub_iff tr hn hcr).2 (hch c hc) {root}
      (disjoint_singleton_left.2 (tr.root_not_mem_darySub hcr)) T le_rfl
    rw [hpc] at h1
    rw [add_zero]
    exact h1
  have hS := site_le_aux hq hw (tr.sum_treeW hn) (le_refl (0 : ℝ)) T {root} root (childSubs root par root)
    (image_darySub_pairwise tr subset_rfl) (fun _ => 0) he
  have hout : ∑ u with u ∉ (childSubs root par root).biUnion id,
      edgeW (treeW root par) u root * occSum q (treeW root par) 0 T {root} u = 0 := by
    refine sum_eq_zero fun u hu => ?_
    by_contra hne
    rcases edgeW_ne_zero tr (left_ne_zero_of_mul hne) with ⟨hu1, hu2⟩ | ⟨h0, -⟩
    · exact (mem_filter.1 hu).2 (mem_biUnion.2 ⟨darySub par u,
        mem_image.2 ⟨u, mem_daryChildren.2 ⟨hu1, hu2⟩, rfl⟩, mem_darySub_self u⟩)
    · exact h0 rfl
  rw [hout, sum_const_zero, sum_branchW_childSubs tr hr1, ite_eq_left (mem_singleton_self root)] at hS
  have hY : 0 ≤ occSum q (treeW root par) 0 T {root} root := occSum_nonneg hw le_rfl T _ root
  have hsite := mul_nonneg (mul_nonneg (Coins.one_sub_coefP_nonneg q)
    (sub_nonneg.2 (siteW_root_ge tr hH (d := d)))) hY
  rw [← one_sub_coefP_sub hq]
  linarith

/-- **Along the path from the root**: if the subtrees of height at least `h` are `ϑ`-quiet for `T` gates, the chain
started at `{root}` has `Y_T(z) ≤ κ^j Y_T(root)` for a site `z` at depth `j` and height at least `h + 1`. -/
theorem path_occSum_le (tr : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hq : 1 ≤ q) {T h : ℕ}
    (hQ : ∀ c, c ≠ root → h ≤ ht c → SubQuiet q root par T (treeTheta q) c) :
    ∀ (j : ℕ) (z : Fin n), ht z + j = H → h + 1 ≤ ht z →
      occSum q (treeW root par) 0 T {root} z ≤ treeKappa q d ^ j * occSum q (treeW root par) 0 T {root} root := by
  intro j
  induction j with
  | zero =>
    intro z hz _
    rw [(tr.ht_eq_iff z).1 hz, pow_zero, one_mul]
  | succ j ih =>
    intro z hz hh
    have hzr : z ≠ root := fun h0 => by
      rw [h0, tr.ht_root] at hz
      omega
    have hp := tr.ht_par z hzr
    have h1 := subQuiet_kappa tr hn hq hzr (by omega)
      (fun c hc => hQ c (mem_daryChildren.1 hc).1 (by have := tr.ht_child hc; omega)) {root}
      (disjoint_singleton_left.2 (tr.root_not_mem_darySub hzr)) T le_rfl
    calc occSum q (treeW root par) 0 T {root} z
        ≤ treeKappa q d * occSum q (treeW root par) 0 T {root} (par z) := h1
      _ ≤ treeKappa q d * (treeKappa q d ^ j * occSum q (treeW root par) 0 T {root} root) :=
          mul_le_mul_of_nonneg_left (ih (par z) (by omega) (by omega)) treeKappa_nonneg
      _ = _ := by ring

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
  change occ q (treeW root par) T {root} x ≤ _
  have hd0 : (0 : ℝ) < d := by
    have h4 : 0 < q ^ 4 := pow_pos (by omega) 4
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by norm_num) h4) hd)
  have hQ : ∀ c, c ≠ root → ℓ * (ℓ + 1) / 2 ≤ ht c → SubQuiet q root par T (treeTheta q) c := fun c hc hch =>
    (quiet_sub_iff tr hn hc).1 ((tree_quiet_level tr hn hq1 hd ℓ c hc hch).mono_time hT)
  have hpx := tr.ht_par x hxr
  have h1 := root_occSum_le tr hn hq1 (by omega) fun c hc =>
    hQ c (mem_daryChildren.1 hc).1 (by have := tr.ht_child hc; rw [tr.ht_root] at this; omega)
  have h2 := path_occSum_le tr hn hq1 hQ (m - 1) (par x) (by omega) (by omega)
  have hbB := isBranch_sub tr hxr
  have h3 := hit_le_sum_occ (q := q) hw (tr.sum_treeW hn) hbB.1 hbB.2
    (disjoint_singleton_left.2 (tr.root_not_mem_darySub hxr)) T
  have hb := branchW_sub tr hxr
  unfold branchW at hb
  rw [hb, ← occSum_zero_eq] at h3
  have hc : 0 ≤ coefP q * (1 / ((n : ℝ) - 1)) := mul_nonneg (Coins.coefP_nonneg q) (eps_pos hn).le
  have hc' : 0 ≤ 2 * (q : ℝ) ^ 2 / d * treeKappa q d ^ (m - 1) :=
    mul_nonneg (by positivity) (pow_nonneg treeKappa_nonneg _)
  have hQ1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
  calc occ q (treeW root par) T {root} x
      ≤ hit q (treeW root par) T {root} (darySub par x) := occ_le_hit hw T {root} (mem_darySub_self x)
    _ ≤ coefP q * (1 / ((n : ℝ) - 1)) * occSum q (treeW root par) 0 T {root} (par x) := h3
    _ ≤ coefP q * (1 / ((n : ℝ) - 1)) *
          (treeKappa q d ^ (m - 1) * occSum q (treeW root par) 0 T {root} root) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = 2 * (q : ℝ) ^ 2 / d * treeKappa q d ^ (m - 1) * (1 / (2 * ((q : ℝ) ^ 2 + 1)) *
          (d * (1 / ((n : ℝ) - 1))) * occSum q (treeW root par) 0 T {root} root) := by
        unfold coefP
        field_simp
    _ ≤ 2 * (q : ℝ) ^ 2 / d * treeKappa q d ^ (m - 1) * 1 := mul_le_mul_of_nonneg_left h1 hc'
    _ = 2 * (q : ℝ) ^ 2 / d * treeKappa q d ^ (m - 1) := mul_one _

end StrongDesign
