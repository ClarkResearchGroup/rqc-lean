import Designs.Graphs.BfsTree
import Misc.Designs.StrongDesign.Potential.Statement

/-!
# Lemma B(b): the isoperimetric constant `κ = (w_min/Ω) min(1, λ/(m₀ + 1))`

Proof of `LemmaBb` (note `unified.md`, Lemma B(b)) with the breadth-first tree of `Designs/Graphs/BfsTree.lean`.

* `sum_missing_le_tops`, `mass_le_entries`: the sites where `V` changes along the tree bound its weight and deficit.
* `boundary_ge`: the edges `(par c, c)` of tops and entries `c` are pairwise distinct conflict edges at `V`, each in both
  orientations, with the same outer endpoint; so `B_o(V) ≥ w_min (∑_tops k(t) + λ ∑_entries k(v))`.
* `lemmaBb : LemmaBb`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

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

section Boundary

variable {G : SimpleGraph (Fin n)} {o : Fin n}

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

/-- The two orientations of the tree edge `{par c, c}`. -/
def bfsPair (G : SimpleGraph (Fin n)) (o c : Fin n) (b : Bool) : Fin n × Fin n :=
  if b then (bfsPar G o c, c) else (c, bfsPar G o c)

lemma bfsPair_inj (hG : G.Connected) {c c' : Fin n} (hc : c ≠ o) (hc' : c' ≠ o) {b b' : Bool}
    (h : bfsPair G o c b = bfsPair G o c' b') : c = c' ∧ b = b' := by
  have h1 := dist_bfsPar hG hc
  have h2 := dist_bfsPar hG hc'
  have hne := bfsPar_ne hG hc
  cases b <;> cases b' <;> simp [bfsPair, Prod.ext_iff] at h
  · exact ⟨h.1, rfl⟩
  · have hA : bfsPar G o c' = c := by
      exact h.1.symm
    have hB : bfsPar G o c = c' := by
      exact h.2
    rw [hA] at h2
    rw [hB] at h1
    omega
  · have hA : bfsPar G o c' = c := by
      exact h.2.symm
    have hB : bfsPar G o c = c' := by
      exact h.1
    rw [hA] at h2
    rw [hB] at h1
    omega
  · exact ⟨h.2, rfl⟩

lemma boundary_ge (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e)
    {wmin : ℝ} (hwmin : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e))
    (V : Finset (Fin n)) :
    wmin * (∑ t ∈ bfsTops G o V, kWt G lam o t + lam * ∑ v ∈ bfsEntries G o V, kWt G lam o v) ≤
      boundaryW G w lam o V := by
  classical
  set C := bfsTops G o V ∪ bfsEntries G o V with hC
  have hmem : ∀ c ∈ C, c ≠ o ∧ (c ∈ V ↔ bfsPar G o c ∉ V) := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · obtain ⟨h1, h2, h3⟩ := mem_bfsTops.1 h
      exact ⟨h2, by tauto⟩
    · obtain ⟨h1, h2, h3⟩ := mem_bfsEntries.1 h
      exact ⟨h2, by tauto⟩
  let f : {c // c ∈ C} × Bool → Edge n := fun p =>
    ⟨bfsPair G o p.1.1 p.2, by
      have hne := bfsPar_ne hG (hmem _ p.1.2).1
      unfold bfsPair
      split_ifs
      · exact hne
      · exact hne.symm⟩
  have hf1 : ∀ p, (f p).1 = bfsPair G o p.1.1 p.2 := fun p => rfl
  have hinj : Function.Injective f := by
    intro p p' h
    have h' : bfsPair G o p.1.1 p.2 = bfsPair G o p'.1.1 p'.2 := by
      rw [← hf1, ← hf1, h]
    obtain ⟨e1, e2⟩ := bfsPair_inj hG (hmem _ p.1.2).1 (hmem _ p'.1.2).1 h'
    exact Prod.ext (Subtype.ext e1) e2
  have hsw : ∀ c : {c // c ∈ C}, f (c, false) = edgeSwap (f (c, true)) := by
    intro c
    apply Subtype.ext
    simp [f, bfsPair, edgeSwap]
  have hconf : ∀ p, IsConflict V (f p) := by
    intro p
    rcases p with ⟨⟨c, hc⟩, b⟩
    obtain ⟨-, hiff⟩ := hmem c hc
    cases b <;> simp [IsConflict, hf1, bfsPair] <;> tauto
  have hout : ∀ p, outer V (f p) = if p.1.1 ∈ V then bfsPar G o p.1.1 else p.1.1 := by
    intro p
    rcases p with ⟨⟨c, hc⟩, b⟩
    obtain ⟨-, hiff⟩ := hmem c hc
    cases b <;> simp [outer, hf1, bfsPair]
    all_goals
      by_cases h1 : c ∈ V <;> by_cases h2 : bfsPar G o c ∈ V <;> simp_all
  -- the image lies in the conflict set
  have hsub : (Finset.univ.image f) ⊆ Finset.univ.filter (fun e => IsConflict V e) := by
    intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hconf p⟩
  have hnn : ∀ e : Edge n, 0 ≤ w e * kWt G lam o (outer V e) := fun e =>
    mul_nonneg (hw e) (kWt_nonneg (by linarith) _)
  have h1 : ∑ e ∈ Finset.univ.image f, w e * kWt G lam o (outer V e) ≤ boundaryW G w lam o V :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hnn e)
  rw [Finset.sum_image (fun p _ p' _ h => hinj h), Fintype.sum_prod_type] at h1
  -- per site
  have h2 : ∀ c : {c // c ∈ C}, wmin * kWt G lam o (if c.1 ∈ V then bfsPar G o c.1 else c.1) ≤
      ∑ b : Bool, w (f (c, b)) * kWt G lam o (outer V (f (c, b))) := by
    intro c
    rw [Fintype.sum_bool, hout, hout, hsw c]
    have hc := (hmem _ c.2).1
    have hadj : G.Adj (f (c, true)).1.1 (f (c, true)).1.2 := by
      simp only [hf1, bfsPair, ite_true]
      exact bfsPar_adj hG hc
    have h3 := hwmin _ hadj
    have hKn := kWt_nonneg (G := G) (o := o) (show 0 ≤ lam by linarith)
      (if c.1 ∈ V then bfsPar G o c.1 else c.1)
    have h4 := mul_le_mul_of_nonneg_right h3 hKn
    dsimp only at h4 ⊢
    linarith
  have h5 : wmin * (∑ t ∈ bfsTops G o V, kWt G lam o t + lam * ∑ v ∈ bfsEntries G o V, kWt G lam o v) =
      ∑ c ∈ C, wmin * kWt G lam o (if c ∈ V then bfsPar G o c else c) := by
    have hd : Disjoint (bfsTops G o V) (bfsEntries G o V) :=
      Finset.disjoint_left.2 fun x hx hy => (mem_bfsTops.1 hx).1 (mem_bfsEntries.1 hy).1
    rw [hC, Finset.sum_union hd, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp [(mem_bfsTops.1 ht).1]
    · refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨h1, h2, -⟩ := mem_bfsEntries.1 hv
      simp [h1, kWt_bfsPar hG hlam h2]
  rw [h5, ← Finset.sum_coe_sort C (fun c => wmin * kWt G lam o (if c ∈ V then bfsPar G o c else c))]
  exact (Finset.sum_le_sum fun c _ => h2 c).trans h1

end Boundary

/-- Pure inequality of the last step of Lemma B(b) (`o ∉ V`). -/
lemma core_ineq {m0 M X D vol lam μ : ℝ} (hm0 : 0 < m0) (hM1 : 1 ≤ M) (hMv : M ≤ vol) (hX : 0 ≤ X)
    (hD : D ≤ X + vol) (hμ1 : μ ≤ 1) (hμ0 : 0 ≤ μ) (hμl : μ * (m0 + 1) ≤ lam) :
    μ * ((m0 + M) * D) ≤ (X + lam * M) * (m0 + vol) := by
  have hv : 0 ≤ vol := by linarith
  have h1 : μ * ((m0 + M) * D) ≤ μ * ((m0 + M) * (X + vol)) := by
    apply mul_le_mul_of_nonneg_left _ hμ0
    exact mul_le_mul_of_nonneg_left hD (by linarith)
  have h2 : μ * (m0 + M) * X ≤ (m0 + vol) * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  have h3 : μ * (m0 + M) ≤ lam * M := by
    have : (m0 + M) ≤ (m0 + 1) * M := by nlinarith
    nlinarith
  have h4 : μ * (m0 + M) * vol ≤ lam * M * (m0 + vol) := by
    have h5 : μ * (m0 + M) * vol ≤ lam * M * vol := mul_le_mul_of_nonneg_right h3 hv
    have h6 : lam * M * vol ≤ lam * M * (m0 + vol) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      have : 0 ≤ lam := by nlinarith
      positivity
    linarith
  nlinarith

/-- Lemma B(b): `κ = (w_min/Ω) min(1, λ/(m₀ + 1))` bounds the isoperimetric ratio from below. -/
theorem lemmaBb : LemmaBb := by
  intro n q G w lam Ω wmin hq hn hG hs hlam1 hlamq hΩ hwmin0 hwmin o V _ hM
  classical
  have hlam0 : 0 < lam := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hgam : 0 < gamU q lam := div_pos (by linarith) hq0
  have hm0 : 0 < m0U q lam := div_pos (by norm_num) hgam
  have hvol1 : 1 ≤ volW G lam o := volW_ge_one hlam1
  have hΩ1 : 1 ≤ Ω := hvol1.trans (hΩ o)
  have hΩ0 : 0 < Ω := by linarith
  have hnn : ∀ z, 0 ≤ kWt G lam o z := fun z => kWt_nonneg hlam0.le z
  have hkT : 0 ≤ ∑ t ∈ bfsTops G o V, kWt G lam o t := Finset.sum_nonneg fun t _ => hnn t
  have hkE : 0 ≤ ∑ t ∈ bfsEntries G o V, kWt G lam o t := Finset.sum_nonneg fun t _ => hnn t
  have hB := boundary_ge (o := o) hG hlam1 hs.1 hwmin V
  have hDp := defW_le_miss_add_vol (G := G) (o := o) hlam1 V
  have hTop := sum_missing_le_tops (o := o) hG hlam1 hΩ V
  have hMv := massW_le_volW (G := G) (o := o) hlam1 V
  have hD0 : 0 ≤ defW G lam o V := Finset.sum_nonneg fun t _ => hnn t
  have hX0 : 0 ≤ ∑ z ∈ bfsMiss G o V, kWt G lam o z := Finset.sum_nonneg fun t _ => hnn t
  have hM0 : 0 ≤ massW G lam o V := by linarith
  have hμ0 : 0 ≤ min 1 (lam / (m0U q lam + 1)) := le_min zero_le_one (by positivity)
  have hμ1 : min 1 (lam / (m0U q lam + 1)) ≤ 1 := min_le_left _ _
  have hμl : min 1 (lam / (m0U q lam + 1)) * (m0U q lam + 1) ≤ lam := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (lam / (m0U q lam + 1))) (show 0 ≤ m0U q lam + 1 by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have ha : wmin / Ω * Ω = wmin := div_mul_cancel₀ _ hΩ0.ne'
  have ha0 : 0 ≤ wmin / Ω := by positivity
  unfold kappaB
  set μ := min 1 (lam / (m0U q lam + 1)) with hμ
  set m0 := m0U q lam
  set a := wmin / Ω with hadef
  set B := boundaryW G w lam o V
  set kT := ∑ t ∈ bfsTops G o V, kWt G lam o t
  set kE := ∑ t ∈ bfsEntries G o V, kWt G lam o t
  set X := ∑ z ∈ bfsMiss G o V, kWt G lam o z
  set M := massW G lam o V
  set D := defW G lam o V
  set vol := volW G lam o
  have hvol0 : 0 ≤ vol := by linarith
  by_cases ho : o ∈ V
  · have hDX : D ≤ X := by
      have : D = X := by
        simp only [D, X, defW, bfsMiss_eq_compl hG ho]
      exact this.le
    have s1 : a * μ * ((m0 + M) * D) ≤ a * ((m0 + vol) * D) := by
      have : μ * ((m0 + M) * D) ≤ (m0 + vol) * D := by
        have h1 : 0 ≤ (m0 + M) * D := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (show m0 + M ≤ m0 + vol by linarith) hD0]
      calc a * μ * ((m0 + M) * D) = a * (μ * ((m0 + M) * D)) := by ring
        _ ≤ a * ((m0 + vol) * D) := mul_le_mul_of_nonneg_left this ha0
    have s2 : a * ((m0 + vol) * D) ≤ wmin * kT * (m0 + vol) := by
      have : D ≤ Ω * kT := hDX.trans hTop
      calc a * ((m0 + vol) * D) ≤ a * ((m0 + vol) * (Ω * kT)) := by
            apply mul_le_mul_of_nonneg_left _ ha0
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = wmin * kT * (m0 + vol) := by rw [← ha]; ring
    have s3 : wmin * kT ≤ B := by
      have : 0 ≤ wmin * (lam * kE) := by positivity
      nlinarith
    calc a * μ * ((m0 + M) * D) ≤ wmin * kT * (m0 + vol) := s1.trans s2
      _ ≤ B * (m0 + vol) := mul_le_mul_of_nonneg_right s3 (by positivity)
  · have hMe : M ≤ Ω * kE := mass_le_entries hG hlam1 hΩ ho
    have hcore := core_ineq hm0 hM hMv hX0 hDp hμ1 hμ0 hμl
    have hBa : a * (X + lam * M) ≤ B := by
      have e1 : a * X ≤ wmin * kT := by
        calc a * X ≤ a * (Ω * kT) := mul_le_mul_of_nonneg_left hTop ha0
          _ = wmin * kT := by rw [← ha]; ring
      have e2 : a * (lam * M) ≤ wmin * (lam * kE) := by
        calc a * (lam * M) ≤ a * (lam * (Ω * kE)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMe hlam0.le) ha0
          _ = wmin * (lam * kE) := by rw [← ha]; ring
      nlinarith
    calc a * μ * ((m0 + M) * D) = a * (μ * ((m0 + M) * D)) := by ring
      _ ≤ a * ((X + lam * M) * (m0 + vol)) := mul_le_mul_of_nonneg_left hcore ha0
      _ = (a * (X + lam * M)) * (m0 + vol) := by ring
      _ ≤ B * (m0 + vol) := mul_le_mul_of_nonneg_right hBa (by positivity)


end StrongDesign
