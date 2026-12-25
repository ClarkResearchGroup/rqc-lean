import Designs.TwoCopies.WeightFunction.VolumeFromDegree

/-!
# Breadth-first tree from a centre `o`

For a connected graph `G` on `Fin n` and a centre `o`:

* `bfsPar G o z`: the parent of `z`, a neighbour with `dist o (par z) + 1 = dist o z` (for `z ≠ o`; `par o = o`).
* `BfsDesc G o t z`: `z` is a descendant of `t` (`t` is the `dist o z - dist o t`-th iterate of `par` at `z`).
* `sum_le_of_cover`: the weight `∑ kWt o z` of a set of descendants of the sites of `X` is at most `Ω ∑_{t ∈ X} kWt o t`
  when `Ω ≥ volW t` for all `t`.
* `bfsTops G o V` (`t ∉ V`, `t ≠ o`, `par t ∈ V`) and `bfsEntries G o V` (`v ∈ V`, `v ≠ o`, `par v ∉ V`):
  `sum_missing_le_tops` bounds the missing sites with an ancestor in `V`, `mass_le_entries` the mass of `V` when `o ∉ V`
  (`defW_le_miss_add_vol` : `defW ≤ D' + volW`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

open Classical in
/-- The parent of `z` in a breadth-first tree from `o`. -/
def bfsPar (G : SimpleGraph (Fin n)) (o z : Fin n) : Fin n :=
  if h : ∃ u, G.Adj u z ∧ G.dist o u + 1 = G.dist o z then h.choose else z

/-- `z` is a descendant of `t`: the `(dist o z - dist o t)`-th ancestor of `z` is `t`. -/
def BfsDesc (G : SimpleGraph (Fin n)) (o t z : Fin n) : Prop :=
  G.dist o t ≤ G.dist o z ∧ (bfsPar G o)^[G.dist o z - G.dist o t] z = t

/-- Tops: sites outside `V`, other than `o`, whose parent is in `V`. -/
def bfsTops (G : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun t => t ∉ V ∧ t ≠ o ∧ bfsPar G o t ∈ V

/-- Entries: sites of `V`, other than `o`, whose parent is outside `V`. -/
def bfsEntries (G : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => v ∈ V ∧ v ≠ o ∧ bfsPar G o v ∉ V

open Classical in
/-- The sites outside `V` that have an ancestor (possibly `o`) in `V`. -/
def bfsMiss (G : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) : Finset (Fin n) :=
  Vᶜ.filter fun z => ∃ i, i ≤ G.dist o z ∧ (bfsPar G o)^[i] z ∈ V

lemma mem_bfsTops {G : SimpleGraph (Fin n)} {o : Fin n} {V : Finset (Fin n)} {t : Fin n} :
    t ∈ bfsTops G o V ↔ t ∉ V ∧ t ≠ o ∧ bfsPar G o t ∈ V := by simp [bfsTops]

lemma mem_bfsEntries {G : SimpleGraph (Fin n)} {o : Fin n} {V : Finset (Fin n)} {v : Fin n} :
    v ∈ bfsEntries G o V ↔ v ∈ V ∧ v ≠ o ∧ bfsPar G o v ∉ V := by simp [bfsEntries]

lemma mem_bfsMiss {G : SimpleGraph (Fin n)} {o : Fin n} {V : Finset (Fin n)} {z : Fin n} :
    z ∈ bfsMiss G o V ↔ z ∉ V ∧ ∃ i, i ≤ G.dist o z ∧ (bfsPar G o)^[i] z ∈ V := by
  simp [bfsMiss]

section Tree

variable {G : SimpleGraph (Fin n)} {o : Fin n}

lemma bfsPar_spec (hG : G.Connected) {z : Fin n} (hz : z ≠ o) :
    G.Adj (bfsPar G o z) z ∧ G.dist o (bfsPar G o z) + 1 = G.dist o z := by
  have hd : G.dist o z ≠ 0 := fun h => hz (((hG.dist_eq_zero_iff).1 h).symm)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
  obtain ⟨y, hy, hy2⟩ := exists_parent hG (z := z) (m := m) hm
  have hex : ∃ u, G.Adj u z ∧ G.dist o u + 1 = G.dist o z := ⟨y, hy.symm, by omega⟩
  have e : bfsPar G o z = hex.choose := by simp [bfsPar, hex]
  rw [e]
  exact hex.choose_spec

lemma bfsPar_self : bfsPar G o o = o := by
  unfold bfsPar
  split_ifs with h
  · obtain ⟨u, -, hu⟩ := h
    simp at hu
  · rfl

lemma bfsPar_adj (hG : G.Connected) {z : Fin n} (hz : z ≠ o) : G.Adj (bfsPar G o z) z :=
  (bfsPar_spec hG hz).1

lemma dist_bfsPar (hG : G.Connected) {z : Fin n} (hz : z ≠ o) :
    G.dist o (bfsPar G o z) + 1 = G.dist o z :=
  (bfsPar_spec hG hz).2

lemma bfsPar_ne (hG : G.Connected) {z : Fin n} (hz : z ≠ o) : bfsPar G o z ≠ z := fun h =>
  (bfsPar_adj hG hz).ne h

lemma dist_iter (hG : G.Connected) : ∀ (j : ℕ) (z : Fin n), j ≤ G.dist o z →
    G.dist o ((bfsPar G o)^[j] z) + j = G.dist o z := by
  intro j
  induction j with
  | zero => intro z _; simp
  | succ j ih =>
    intro z hj
    have hz : z ≠ o := by
      rintro rfl
      simp at hj
    have h1 := dist_bfsPar hG hz
    rw [Function.iterate_succ_apply]
    have := ih (bfsPar G o z) (by omega)
    omega

lemma iter_dist (hG : G.Connected) (z : Fin n) : (bfsPar G o)^[G.dist o z] z = o := by
  have := dist_iter hG (G.dist o z) z le_rfl
  have h0 : G.dist o ((bfsPar G o)^[G.dist o z] z) = 0 := by omega
  exact ((hG.dist_eq_zero_iff).1 h0).symm

lemma dist_iter_le (hG : G.Connected) : ∀ (j : ℕ) (z : Fin n), j ≤ G.dist o z →
    G.dist ((bfsPar G o)^[j] z) z ≤ j := by
  intro j
  induction j with
  | zero => intro z _; simp
  | succ j ih =>
    intro z hj
    have hz : z ≠ o := by
      rintro rfl
      simp at hj
    have h1 := dist_bfsPar hG hz
    rw [Function.iterate_succ_apply]
    have h2 := ih (bfsPar G o z) (by omega)
    have h3 : G.dist (bfsPar G o z) z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (bfsPar_adj hG hz)
    have h4 := hG.dist_triangle (u := (bfsPar G o)^[j] (bfsPar G o z)) (v := bfsPar G o z) (w := z)
    omega

lemma kWt_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (z : Fin n) : 0 ≤ kWt G lam o z :=
  pow_nonneg (inv_nonneg.2 hlam) _

lemma kWt_self_bfs {lam : ℝ} : kWt G lam o o = 1 := by simp [kWt]

lemma kWt_le_one_bfs {lam : ℝ} (hlam : 1 ≤ lam) (z : Fin n) : kWt G lam o z ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hlam)

lemma volW_ge_one {lam : ℝ} (hlam : 1 ≤ lam) : 1 ≤ volW G lam o := by
  have h := Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => kWt_nonneg (by linarith) z)
    (Finset.mem_univ o)
  simpa [volW, kWt_self_bfs] using h

lemma massW_le_volW {lam : ℝ} (hlam : 1 ≤ lam) (V : Finset (Fin n)) : massW G lam o V ≤ volW G lam o :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) (fun z _ _ => kWt_nonneg (by linarith) z)

/-- The weight of the parent is `lam` times the weight of the child. -/
lemma kWt_bfsPar (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {z : Fin n} (hz : z ≠ o) :
    kWt G lam o (bfsPar G o z) = lam * kWt G lam o z := by
  have h := dist_bfsPar hG hz
  have hl : lam ≠ 0 := by positivity
  unfold kWt
  rw [← h, pow_succ]
  field_simp

lemma kWt_le_bfsPar (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {z : Fin n} (hz : z ≠ o) :
    kWt G lam o z ≤ kWt G lam o (bfsPar G o z) := by
  rw [kWt_bfsPar hG hlam hz]
  have := kWt_nonneg (G := G) (o := o) (show 0 ≤ lam by linarith) z
  nlinarith

/-- A descendant `z` of `t` has `kWt o z ≤ kWt o t * kWt t z`. -/
lemma kWt_desc_le (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {t z : Fin n}
    (h : BfsDesc G o t z) : kWt G lam o z ≤ kWt G lam o t * kWt G lam t z := by
  obtain ⟨h1, h2⟩ := h
  have hd := dist_iter_le hG (o := o) (G.dist o z - G.dist o t) z (by omega)
  rw [h2] at hd
  have h0 : (0 : ℝ) ≤ lam⁻¹ := inv_nonneg.2 (by linarith)
  have h1' : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  unfold kWt
  have : G.dist o z = G.dist o t + (G.dist o z - G.dist o t) := by omega
  conv_lhs => rw [this, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1' hd) (pow_nonneg h0 _)

/-- The weight of descendants of one site `t` is at most `kWt o t * volW t`. -/
lemma sum_desc_le (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) (t : Fin n) (Z : Finset (Fin n))
    (hZ : ∀ z ∈ Z, BfsDesc G o t z) : ∑ z ∈ Z, kWt G lam o z ≤ kWt G lam o t * volW G lam t := by
  calc ∑ z ∈ Z, kWt G lam o z ≤ ∑ z ∈ Z, kWt G lam o t * kWt G lam t z :=
        Finset.sum_le_sum fun z hz => kWt_desc_le hG hlam (hZ z hz)
    _ = kWt G lam o t * ∑ z ∈ Z, kWt G lam t z := (Finset.mul_sum _ _ _).symm
    _ ≤ kWt G lam o t * volW G lam t := by
        apply mul_le_mul_of_nonneg_left _ (kWt_nonneg (by linarith) t)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
          (fun z _ _ => kWt_nonneg (by linarith) z)

/-- If every site of `S` is a descendant of a site of `X`, then `∑_S kWt o ≤ Ω ∑_X kWt o`. -/
lemma sum_le_of_cover (hG : G.Connected) {lam Ω : ℝ} (hlam : 1 ≤ lam) (hΩ : ∀ t, volW G lam t ≤ Ω)
    (S X : Finset (Fin n)) (hS : ∀ z ∈ S, ∃ t ∈ X, BfsDesc G o t z) :
    ∑ z ∈ S, kWt G lam o z ≤ Ω * ∑ t ∈ X, kWt G lam o t := by
  classical
  have h1 : ∑ z ∈ S, kWt G lam o z ≤ ∑ z ∈ S, ∑ t ∈ X, if BfsDesc G o t z then kWt G lam o z else 0 := by
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨t, ht, hd⟩ := hS z hz
    calc kWt G lam o z = if BfsDesc G o t z then kWt G lam o z else 0 := by simp [hd]
      _ ≤ ∑ t ∈ X, if BfsDesc G o t z then kWt G lam o z else 0 :=
        Finset.single_le_sum (f := fun t => if BfsDesc G o t z then kWt G lam o z else 0)
          (fun t _ => by
            split_ifs
            · exact kWt_nonneg (by linarith) z
            · exact le_rfl) ht
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_filter]
  calc ∑ z ∈ S.filter (fun z => BfsDesc G o t z), kWt G lam o z
      ≤ kWt G lam o t * volW G lam t := sum_desc_le hG hlam t _ (fun z hz => (Finset.mem_filter.1 hz).2)
    _ ≤ Ω * kWt G lam o t := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hΩ t) (kWt_nonneg (by linarith) t)

/-- Going up from `z` (with `¬ P z`) until `P` first holds. -/
lemma exists_transition (hG : G.Connected) (P : Fin n → Prop) {z : Fin n} (hz : ¬ P z) {i : ℕ}
    (hi : i ≤ G.dist o z) (hP : P ((bfsPar G o)^[i] z)) :
    ∃ t, ¬ P t ∧ P (bfsPar G o t) ∧ BfsDesc G o t z := by
  classical
  have ex : ∃ i, P ((bfsPar G o)^[i] z) := ⟨i, hP⟩
  set i0 := Nat.find ex with hi0
  have hle : i0 ≤ i := Nat.find_min' ex hP
  have hP0 : P ((bfsPar G o)^[i0] z) := Nat.find_spec ex
  have hpos : i0 ≠ 0 := by
    intro h0
    rw [h0] at hP0
    exact hz hP0
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hnk : ¬ P ((bfsPar G o)^[k] z) := Nat.find_min ex (by omega)
  refine ⟨(bfsPar G o)^[k] z, hnk, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply' (bfsPar G o) k z, ← hk]
    exact hP0
  · have hd := dist_iter hG (o := o) k z (by omega)
    refine ⟨by omega, ?_⟩
    have : G.dist o z - G.dist o ((bfsPar G o)^[k] z) = k := by omega
    rw [this]

lemma sum_missing_le_tops (hG : G.Connected) {lam Ω : ℝ} (hlam : 1 ≤ lam) (hΩ : ∀ t, volW G lam t ≤ Ω)
    (V : Finset (Fin n)) :
    ∑ z ∈ bfsMiss G o V, kWt G lam o z ≤ Ω * ∑ t ∈ bfsTops G o V, kWt G lam o t := by
  refine sum_le_of_cover hG hlam hΩ _ _ fun z hz => ?_
  obtain ⟨hzV, i, hi, hiV⟩ := mem_bfsMiss.1 hz
  obtain ⟨t, htV, hpt, hd⟩ := exists_transition hG (fun x => x ∈ V) hzV hi hiV
  refine ⟨t, mem_bfsTops.2 ⟨htV, ?_, hpt⟩, hd⟩
  rintro rfl
  rw [bfsPar_self] at hpt
  exact htV hpt

/-- If `o ∈ V`, every missing site has an ancestor in `V`. -/
lemma bfsMiss_eq_compl (hG : G.Connected) {V : Finset (Fin n)} (ho : o ∈ V) : bfsMiss G o V = Vᶜ := by
  ext z
  rw [mem_bfsMiss]
  simp only [Finset.mem_compl]
  refine ⟨fun h => h.1, fun h => ⟨h, G.dist o z, le_rfl, ?_⟩⟩
  rw [iter_dist hG]
  exact ho

lemma defW_le_miss_add_vol {lam : ℝ} (hlam : 1 ≤ lam) (V : Finset (Fin n)) :
    defW G lam o V ≤ ∑ z ∈ bfsMiss G o V, kWt G lam o z + volW G lam o := by
  classical
  have hsub : bfsMiss G o V ⊆ Vᶜ := fun z hz => Finset.mem_compl.2 (mem_bfsMiss.1 hz).1
  have h1 : ∑ z ∈ Vᶜ, kWt G lam o z =
      ∑ z ∈ bfsMiss G o V, kWt G lam o z + ∑ z ∈ Vᶜ \ bfsMiss G o V, kWt G lam o z := by
    rw [← Finset.sum_sdiff hsub]
    ring
  have h2 : ∑ z ∈ Vᶜ \ bfsMiss G o V, kWt G lam o z ≤ volW G lam o :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => kWt_nonneg (by linarith) z)
  unfold defW
  linarith

lemma mass_le_entries (hG : G.Connected) {lam Ω : ℝ} (hlam : 1 ≤ lam) (hΩ : ∀ t, volW G lam t ≤ Ω)
    {V : Finset (Fin n)} (ho : o ∉ V) :
    massW G lam o V ≤ Ω * ∑ v ∈ bfsEntries G o V, kWt G lam o v := by
  unfold massW
  refine sum_le_of_cover hG hlam hΩ _ _ fun z hz => ?_
  obtain ⟨t, htV, hpt, hd⟩ := exists_transition hG (fun x => x ∉ V) (not_not.2 hz) (le_refl _)
    (by rw [iter_dist hG]; exact ho)
  have htV' : t ∈ V := not_not.1 htV
  refine ⟨t, mem_bfsEntries.2 ⟨htV', ?_, hpt⟩, hd⟩
  rintro rfl
  exact ho htV'

end Tree

end StrongDesign
