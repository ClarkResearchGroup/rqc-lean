import Designs.TwoCopies.VoterReduction.Coins

/-!
# Theorem 4: graph lemmas and the deficit

Sections 5.1 (graph lemmas G0 to G4, Lemma 5.1) of `Designs/TwoCopies/note/depth_proofs.md`.

Fix a connected graph `G` on `Fin n` of maximum degree `≤ Δ`, a root `o` and a real `lam > 1`. The depth of
`z` is `G.dist o z`, the weight is `wgt lam G o z = lam ^ (-depth z)`, and `par G o z` is a parent (a neighbour of
depth one less; `par G o o = o`).

## Main results (namespace `StrongDesign.Thm4`)

* `par_spec` (G0), `wgt_adj` (G1: weights of neighbours differ by a factor `≤ lam`).
* `card_desc_le`, `card_level_le` (G2): `|desc i x| ≤ (Δ-1)^i` for `x ≠ o`, `|level m| ≤ Δ (Δ-1)^(m-1)`.
* `sum_wgt_le` (G3): the weight of a union of descendant classes is `≤ 1/(1-mu)` times the weight of the roots.
* `defic`, `one_le_defic`, `defic_ge_of_ne_univ`, `defic_ball_le` (G4): the deficit `D_o(V) = ∑_{z ∉ V} w_z`.
* `exists_matching` (Lemma 5.1): for `o ∈ V` there are pairwise "parent-distinct" tops `x ∉ V` with `par x ∈ V` of total
  weight `≥ kappa D_o(V)`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm4

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ## Depth and parents -/

theorem exists_parent (hG : G.Connected) {o z : Fin n} (h : z ≠ o) :
    ∃ y, G.Adj y z ∧ G.dist o y + 1 = G.dist o z := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z o
  have hz : G.dist z o ≠ 0 := by
    rw [Ne, hG.dist_eq_zero_iff]; exact h
  have hnp : ¬ p.Nil := by
    intro hn; exact hz (by rw [← hp]; exact hn.length_eq_zero)
  refine ⟨p.snd, (p.adj_snd hnp).symm, ?_⟩
  have h1 : G.dist p.snd o ≤ (p.tail).length := SimpleGraph.dist_le _
  have h2 := p.length_tail_add_one hnp
  have h3 := hG.dist_triangle (u := o) (v := p.snd) (w := z)
  have h4 : G.dist p.snd z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (p.adj_snd hnp).symm
  rw [SimpleGraph.dist_comm (u := p.snd), SimpleGraph.dist_comm (u := z) (v := o)] at *
  omega

open Classical in
/-- A parent of `z` (a neighbour at depth one less) when it exists, else the root. -/
def par (G : SimpleGraph (Fin n)) (o z : Fin n) : Fin n :=
  if h : ∃ y, G.Adj y z ∧ G.dist o y + 1 = G.dist o z then h.choose else o

/-- (G0) -/
theorem par_spec (hG : G.Connected) {o z : Fin n} (h : z ≠ o) :
    G.Adj (par G o z) z ∧ G.dist o (par G o z) + 1 = G.dist o z := by
  have hex := exists_parent hG h
  simp only [par, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem dist_pos_of_ne (hG : G.Connected) {o z : Fin n} (h : z ≠ o) : 0 < G.dist o z :=
  hG.pos_dist_of_ne (Ne.symm h)

/-- (G1) in the form needed. -/
theorem dist_le_succ (hG : G.Connected) {o x y : Fin n} (h : G.Adj x y) :
    G.dist o x ≤ G.dist o y + 1 := by
  have := hG.dist_triangle (u := o) (v := y) (w := x)
  have h1 : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
  omega

theorem dist_iterate_par (hG : G.Connected) (o : Fin n) :
    ∀ (i : ℕ) (z : Fin n), i ≤ G.dist o z → G.dist o ((par G o)^[i] z) + i = G.dist o z := by
  intro i
  induction i with
  | zero => intro z _; simp
  | succ i ih =>
    intro z hz
    have hzo : z ≠ o := by
      intro h; subst h; simp at hz
    obtain ⟨_, hd⟩ := par_spec hG hzo
    rw [Function.iterate_succ_apply]
    have := ih (par G o z) (by omega)
    omega

/-! ## Weights and the deficit -/

/-- `w_z = lam ^ (-depth z)`. -/
def wgt (lam : ℝ) (G : SimpleGraph (Fin n)) (o z : Fin n) : ℝ := (lam ^ G.dist o z)⁻¹

theorem wgt_pos {lam : ℝ} (hl : 0 < lam) (o z : Fin n) : 0 < wgt lam G o z := by
  unfold wgt; positivity

theorem wgt_le_one {lam : ℝ} (hl : 1 ≤ lam) (o z : Fin n) : wgt lam G o z ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hl)

theorem wgt_self {lam : ℝ} (o : Fin n) : wgt lam G o o = 1 := by simp [wgt]

/-- (G1) `w_x ≤ lam w_y` on edges. -/
theorem wgt_adj (hG : G.Connected) {lam : ℝ} (hl : 1 < lam) {o x y : Fin n} (h : G.Adj x y) :
    wgt lam G o x ≤ lam * wgt lam G o y := by
  have hle := dist_le_succ hG (o := o) h.symm
  unfold wgt
  have hpos : 0 < lam := by linarith
  have h1 : lam ^ G.dist o y ≤ lam ^ (G.dist o x + 1) := pow_le_pow_right₀ hl.le hle
  have h2 : (lam ^ G.dist o x)⁻¹ = lam * (lam ^ (G.dist o x + 1))⁻¹ := by
    rw [pow_succ]; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hpos.le

theorem wgt_par (hG : G.Connected) {lam : ℝ} (hl : 1 < lam) {o z : Fin n} (h : z ≠ o) :
    wgt lam G o (par G o z) = lam * wgt lam G o z := by
  have hd := (par_spec hG h).2
  unfold wgt
  rw [← hd, pow_succ]
  have : lam ≠ 0 := by linarith
  field_simp

/-- The deficit `D_o(V) = ∑_{z ∉ V} w_z`. -/
def defic (lam : ℝ) (G : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  ∑ z ∈ Vᶜ, wgt lam G o z

theorem defic_nonneg {lam : ℝ} (hl : 0 < lam) (o : Fin n) (V : Finset (Fin n)) :
    0 ≤ defic lam G o V :=
  sum_nonneg fun z _ => (wgt_pos hl o z).le

theorem defic_univ (lam : ℝ) (o : Fin n) : defic lam G o Finset.univ = 0 := by
  simp [defic]

theorem one_le_defic {lam : ℝ} (hl : 0 < lam) {o : Fin n} {V : Finset (Fin n)} (h : o ∉ V) :
    1 ≤ defic lam G o V := by
  have := single_le_sum (f := fun z => wgt lam G o z) (s := Vᶜ) (fun z _ => (wgt_pos hl o z).le)
    (mem_compl.2 h)
  simpa [wgt_self, defic] using this

/-- (G4), lower bound. -/
theorem defic_ge_of_ne_univ (hG : G.Connected) {lam : ℝ} (hl : 1 < lam) {o : Fin n}
    {V : Finset (Fin n)} (h : V ≠ Finset.univ) : (lam ^ G.diam)⁻¹ ≤ defic lam G o V := by
  have hex : ∃ z, z ∉ V := by
    by_contra hh
    push Not at hh
    exact h (Finset.eq_univ_iff_forall.2 hh)
  obtain ⟨z, hz⟩ := hex
  have := hG.nonempty
  have hdi : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.1 hG
  have h1 : (lam ^ G.diam)⁻¹ ≤ wgt lam G o z := by
    unfold wgt
    exact inv_anti₀ (by have : 0 < lam := by linarith
                        positivity)
      (pow_le_pow_right₀ hl.le (SimpleGraph.dist_le_diam hdi))
  exact h1.trans (single_le_sum (f := fun z => wgt lam G o z) (s := Vᶜ)
    (fun z _ => (wgt_pos (by linarith) o z).le) (mem_compl.2 hz))

/-! ## Counting (G2) -/

/-- The descendants of `x` at distance `i`. -/
def desc (G : SimpleGraph (Fin n)) (o : Fin n) (i : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun z => G.dist o z = G.dist o x + i ∧ (par G o)^[i] z = x

theorem mem_desc {o x z : Fin n} {i : ℕ} :
    z ∈ desc G o i x ↔ G.dist o z = G.dist o x + i ∧ (par G o)^[i] z = x := by
  simp [desc]

/-- The vertices at depth `m`. -/
def level (G : SimpleGraph (Fin n)) (o : Fin n) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun z => G.dist o z = m

theorem mem_level {o z : Fin n} {m : ℕ} : z ∈ level G o m ↔ G.dist o z = m := by simp [level]

variable [DecidableRel G.Adj]

theorem card_children_le {Δ : ℕ} (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (o y : Fin n) :
    (univ.filter fun z => z ≠ o ∧ par G o z = y).card ≤ Δ := by
  calc _ ≤ (G.neighborFinset y).card := by
        refine card_le_card ?_
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        rw [SimpleGraph.mem_neighborFinset]
        have := (par_spec hG hz.1).1
        rw [hz.2] at this
        exact this
    _ = G.degree y := G.card_neighborFinset_eq_degree y
    _ ≤ Δ := hdeg y

theorem card_children_le' {Δ : ℕ} (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {o y : Fin n}
    (hy : y ≠ o) : (univ.filter fun z => z ≠ o ∧ par G o z = y).card ≤ Δ - 1 := by
  have hp := par_spec hG hy
  have hsub : (univ.filter fun z => z ≠ o ∧ par G o z = y) ⊆
      (G.neighborFinset y).erase (par G o y) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · intro h
      have hz1 := (par_spec hG hz.1).2
      rw [hz.2] at hz1
      rw [h] at hz1
      omega
    · have := (par_spec hG hz.1).1
      rw [hz.2] at this
      exact this
  calc _ ≤ ((G.neighborFinset y).erase (par G o y)).card := card_le_card hsub
    _ = (G.neighborFinset y).card - 1 :=
        card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hp.1.symm)
    _ ≤ Δ - 1 := by
        have := hdeg y
        rw [← G.card_neighborFinset_eq_degree] at this
        omega

theorem card_step_le {Δ : ℕ} (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {o : Fin n}
    {S T : Finset (Fin n)} (hS : ∀ y ∈ S, y ≠ o) (hT : ∀ z ∈ T, z ≠ o ∧ par G o z ∈ S) :
    T.card ≤ (Δ - 1) * S.card := by
  rw [card_eq_sum_card_fiberwise (f := par G o) (s := T) (t := S) (fun z hz => (hT z hz).2)]
  calc ∑ y ∈ S, (T.filter fun z => par G o z = y).card ≤ ∑ _y ∈ S, (Δ - 1) := by
        refine sum_le_sum fun y hy => ?_
        refine (card_le_card ?_).trans (card_children_le' hG hdeg (hS y hy))
        intro z hz
        rw [mem_filter] at hz
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨(hT z hz.1).1, hz.2⟩
    _ = (Δ - 1) * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem card_desc_le {Δ : ℕ} (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {o x : Fin n}
    (hx : x ≠ o) : ∀ i : ℕ, (desc G o i x).card ≤ (Δ - 1) ^ i := by
  intro i
  induction i with
  | zero =>
    have : desc G o 0 x ⊆ {x} := by
      intro z hz
      rw [mem_desc] at hz
      simpa using hz.2
    simpa using card_le_card this
  | succ i ih =>
    have hx0 := dist_pos_of_ne hG hx
    refine (card_step_le hG hdeg (o := o) (S := desc G o i x) ?_ ?_).trans ?_
    · intro y hy
      rw [mem_desc] at hy
      intro h; subst h
      rw [SimpleGraph.dist_self] at hy
      omega
    · intro z hz
      rw [mem_desc] at hz
      have hzo : z ≠ o := by
        intro h; subst h
        rw [SimpleGraph.dist_self] at hz
        omega
      refine ⟨hzo, ?_⟩
      have hd := (par_spec hG hzo).2
      rw [mem_desc]
      refine ⟨by omega, ?_⟩
      have := hz.2
      rwa [Function.iterate_succ_apply] at this
    · rw [pow_succ']
      exact Nat.mul_le_mul_left _ ih

theorem card_level_le {Δ : ℕ} (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (o : Fin n) :
    ∀ m : ℕ, 1 ≤ m → (level G o m).card ≤ Δ * (Δ - 1) ^ (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc (level G o 1).card ≤ (G.neighborFinset o).card := by
          refine card_le_card ?_
          intro z hz
          rw [mem_level] at hz
          rw [SimpleGraph.mem_neighborFinset]
          exact SimpleGraph.dist_eq_one_iff_adj.1 hz
      _ = G.degree o := G.card_neighborFinset_eq_degree o
      _ ≤ Δ := hdeg o
  | succ m hm ih =>
    refine (card_step_le hG hdeg (o := o) (S := level G o m) ?_ ?_).trans ?_
    · intro y hy
      rw [mem_level] at hy
      intro h; subst h
      rw [SimpleGraph.dist_self] at hy
      omega
    · intro z hz
      rw [mem_level] at hz
      have hzo : z ≠ o := by
        intro h; subst h
        rw [SimpleGraph.dist_self] at hz
        omega
      refine ⟨hzo, ?_⟩
      have hd := (par_spec hG hzo).2
      rw [mem_level]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc (Δ - 1) * (level G o (k + 1)).card ≤ (Δ - 1) * (Δ * (Δ - 1) ^ k) :=
            Nat.mul_le_mul_left _ ih
        _ = Δ * (Δ - 1) ^ (k + 1) := by ring

/-! ## The subtree weight bound (G3) -/

/-- `mu = (Δ - 1) / lam`. -/
def mu (Δ : ℕ) (lam : ℝ) : ℝ := ((Δ : ℝ) - 1) / lam

theorem mu_lt_one {Δ : ℕ} {lam : ℝ} (hl : (Δ : ℝ) - 1 < lam) (hlpos : 0 < lam) : mu Δ lam < 1 := by
  unfold mu; rw [div_lt_one hlpos]; exact hl

theorem mu_nonneg {Δ : ℕ} {lam : ℝ} (hΔ : 1 ≤ Δ) (hlpos : 0 < lam) : 0 ≤ mu Δ lam := by
  unfold mu
  have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  exact div_nonneg (by linarith) hlpos.le

theorem sum_desc_wgt (hG : G.Connected) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) {lam : ℝ}
    (hl : 1 < lam) {o x : Fin n} (hx : x ≠ o) (i : ℕ) :
    ∑ z ∈ desc G o i x, wgt lam G o z ≤ mu Δ lam ^ i * wgt lam G o x := by
  have hlpos : 0 < lam := by linarith
  have h1 : ∀ z ∈ desc G o i x, wgt lam G o z = wgt lam G o x * (lam ^ i)⁻¹ := by
    intro z hz
    rw [mem_desc] at hz
    unfold wgt; rw [hz.1, pow_add, mul_inv]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have h2 : (((Δ - 1 : ℕ) : ℝ)) = (Δ : ℝ) - 1 := by rw [Nat.cast_sub hΔ]; simp
  have hc : ((desc G o i x).card : ℝ) ≤ ((Δ : ℝ) - 1) ^ i := by
    calc ((desc G o i x).card : ℝ) ≤ (((Δ - 1) ^ i : ℕ) : ℝ) := by
          exact_mod_cast card_desc_le hG hdeg hx i
      _ = ((Δ : ℝ) - 1) ^ i := by rw [Nat.cast_pow, h2]
  have hw : 0 ≤ wgt lam G o x * (lam ^ i)⁻¹ := by
    have := wgt_pos hlpos (G := G) o x
    positivity
  calc _ ≤ ((Δ : ℝ) - 1) ^ i * (wgt lam G o x * (lam ^ i)⁻¹) := mul_le_mul_of_nonneg_right hc hw
    _ = mu Δ lam ^ i * wgt lam G o x := by
        unfold mu; rw [div_pow]; field_simp

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := sum_nonneg fun a _ => hf a
    linarith

theorem geom_sum_le_inv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (N : ℕ) :
    ∑ i ∈ range N, m ^ i ≤ (1 - m)⁻¹ := by
  have h := geom_sum_mul_neg m N
  have hpos : 0 < 1 - m := by linarith
  have h2 : (∑ i ∈ range N, m ^ i) * (1 - m) ≤ 1 := by
    rw [h]; have := pow_nonneg hm0 N; linarith
  have := (le_div_iff₀ hpos).2 h2
  simpa [one_div] using this

/-- (G3) -/
theorem sum_wgt_le (hG : G.Connected) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) {lam : ℝ}
    (hl : 1 < lam) (hμ : (Δ : ℝ) - 1 < lam) {o : Fin n} {Z X : Finset (Fin n)}
    (hX : ∀ x ∈ X, x ≠ o) (hZ : ∀ z ∈ Z, ∃ x ∈ X, ∃ i, z ∈ desc G o i x) :
    ∑ z ∈ Z, wgt lam G o z ≤ (1 - mu Δ lam)⁻¹ * ∑ x ∈ X, wgt lam G o x := by
  classical
  have hlpos : 0 < lam := by linarith
  have := hG.nonempty
  have hdi : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.1 hG
  have hsub : Z ⊆ X.biUnion (fun x => (range (G.diam + 1)).biUnion fun i => desc G o i x) := by
    intro z hz
    obtain ⟨x, hx, i, hi⟩ := hZ z hz
    rw [mem_biUnion]
    refine ⟨x, hx, ?_⟩
    rw [mem_biUnion]
    refine ⟨i, ?_, hi⟩
    rw [mem_range]
    have := (mem_desc.1 hi).1
    have := SimpleGraph.dist_le_diam hdi (G := G) (u := o) (v := z)
    omega
  have hnn : ∀ z, 0 ≤ wgt lam G o z := fun z => (wgt_pos hlpos o z).le
  have hm1 := mu_lt_one hμ hlpos
  have hm0 := mu_nonneg hΔ hlpos
  calc ∑ z ∈ Z, wgt lam G o z
      ≤ ∑ z ∈ X.biUnion (fun x => (range (G.diam + 1)).biUnion fun i => desc G o i x), wgt lam G o z :=
        sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnn z
    _ ≤ ∑ x ∈ X, ∑ z ∈ (range (G.diam + 1)).biUnion (fun i => desc G o i x), wgt lam G o z :=
        sum_biUnion_le' _ _ _ hnn
    _ ≤ ∑ x ∈ X, ∑ i ∈ range (G.diam + 1), ∑ z ∈ desc G o i x, wgt lam G o z :=
        sum_le_sum fun x _ => sum_biUnion_le' _ _ _ hnn
    _ ≤ ∑ x ∈ X, ∑ i ∈ range (G.diam + 1), mu Δ lam ^ i * wgt lam G o x :=
        sum_le_sum fun x hx => sum_le_sum fun i _ => sum_desc_wgt hG hdeg hΔ hl (hX x hx) i
    _ = ∑ x ∈ X, (∑ i ∈ range (G.diam + 1), mu Δ lam ^ i) * wgt lam G o x := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]
    _ ≤ ∑ x ∈ X, (1 - mu Δ lam)⁻¹ * wgt lam G o x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (geom_sum_le_inv hm0 hm1 _) (hnn x)
    _ = (1 - mu Δ lam)⁻¹ * ∑ x ∈ X, wgt lam G o x := by rw [mul_sum]

/-- (G4), upper bound: if the ball of radius `j` is inside `V`, the deficit is small. -/
theorem defic_ball_le (hG : G.Connected) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) {lam : ℝ}
    (hl : 1 < lam) (hμ : (Δ : ℝ) - 1 < lam) {o : Fin n} {V : Finset (Fin n)} {j : ℕ}
    (hV : ∀ z, G.dist o z ≤ j → z ∈ V) :
    defic lam G o V ≤ (1 - mu Δ lam)⁻¹ * ((Δ : ℝ) / lam * mu Δ lam ^ j) := by
  classical
  have hlpos : 0 < lam := by linarith
  have hm1 := mu_lt_one hμ hlpos
  have hlev : ∀ x ∈ level G o (j + 1), x ≠ o := by
    intro x hx h; subst h
    rw [mem_level, SimpleGraph.dist_self] at hx; omega
  have h1 : defic lam G o V ≤ (1 - mu Δ lam)⁻¹ * ∑ x ∈ level G o (j + 1), wgt lam G o x := by
    refine sum_wgt_le hG hdeg hΔ hl hμ hlev ?_
    intro z hz
    rw [mem_compl] at hz
    have hzj : j + 1 ≤ G.dist o z := by
      by_contra hh
      exact hz (hV z (by omega))
    refine ⟨(par G o)^[G.dist o z - (j + 1)] z, ?_, G.dist o z - (j + 1), ?_⟩
    · rw [mem_level]
      have := dist_iterate_par hG o (G.dist o z - (j + 1)) z (by omega)
      omega
    · rw [mem_desc]
      have := dist_iterate_par hG o (G.dist o z - (j + 1)) z (by omega)
      exact ⟨by omega, rfl⟩
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith)))
  have h2 : ∀ x ∈ level G o (j + 1), wgt lam G o x = (lam ^ (j + 1))⁻¹ := by
    intro x hx; rw [mem_level] at hx; unfold wgt; rw [hx]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
  have h3 : (((Δ - 1 : ℕ) : ℝ)) = (Δ : ℝ) - 1 := by rw [Nat.cast_sub hΔ]; simp
  have hc : ((level G o (j + 1)).card : ℝ) ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) ^ j := by
    calc ((level G o (j + 1)).card : ℝ) ≤ ((Δ * (Δ - 1) ^ j : ℕ) : ℝ) := by
          have := card_level_le hG hdeg o (j + 1) (by omega)
          simp only [Nat.add_sub_cancel] at this
          exact_mod_cast this
      _ = (Δ : ℝ) * ((Δ : ℝ) - 1) ^ j := by rw [Nat.cast_mul, Nat.cast_pow, h3]
  calc ((level G o (j + 1)).card : ℝ) * (lam ^ (j + 1))⁻¹
      ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) ^ j * (lam ^ (j + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (Δ : ℝ) / lam * mu Δ lam ^ j := by
        unfold mu; rw [div_pow, pow_succ]; field_simp

/-! ## Lemma 5.1: tops and the matching -/

/-- The tops of `V`: vertices outside `V` whose parent is in `V`. -/
def tops (G : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ V ∧ par G o x ∈ V

omit [DecidableRel G.Adj] in
theorem mem_tops {o x : Fin n} {V : Finset (Fin n)} : x ∈ tops G o V ↔ x ∉ V ∧ par G o x ∈ V := by
  simp [tops]

omit [DecidableRel G.Adj] in
theorem exists_top (hG : G.Connected) {o : Fin n} {V : Finset (Fin n)} (ho : o ∈ V) :
    ∀ (d : ℕ) (z : Fin n), G.dist o z = d → z ∉ V → ∃ x ∈ tops G o V, ∃ i, z ∈ desc G o i x := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro z hd hz
    have hzo : z ≠ o := fun h => hz (h ▸ ho)
    by_cases hp : par G o z ∈ V
    · exact ⟨z, mem_tops.2 ⟨hz, hp⟩, 0, by simp [mem_desc]⟩
    · have hpd := (par_spec hG hzo).2
      obtain ⟨x, hx, i, hi⟩ := ih (G.dist o (par G o z)) (by omega) (par G o z) rfl hp
      refine ⟨x, hx, i + 1, ?_⟩
      rw [mem_desc] at hi ⊢
      refine ⟨by omega, ?_⟩
      rw [Function.iterate_succ_apply]; exact hi.2

/-- Lemma 5.1: the weight of a parent-distinct family of tops is at least `κ D_o(V)`. -/
theorem exists_matching (hG : G.Connected) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) {lam : ℝ}
    (hl : 1 < lam) (hμ : (Δ : ℝ) - 1 < lam) {o : Fin n} {V : Finset (Fin n)} (ho : o ∈ V) :
    ∃ Mt : Finset (Fin n), (∀ x ∈ Mt, x ∉ V ∧ par G o x ∈ V) ∧ Set.InjOn (par G o) Mt ∧
      (1 - mu Δ lam) / Δ * defic lam G o V ≤ ∑ x ∈ Mt, wgt lam G o x := by
  classical
  have hlpos : 0 < lam := by linarith
  have hm1 := mu_lt_one hμ hlpos
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hnn : ∀ z, 0 ≤ wgt lam G o z := fun z => (wgt_pos hlpos o z).le
  have htop : ∀ x ∈ tops G o V, x ≠ o := fun x hx h => (mem_tops.1 hx).1 (h ▸ ho)
  -- (b)
  have hb : defic lam G o V ≤ (1 - mu Δ lam)⁻¹ * ∑ x ∈ tops G o V, wgt lam G o x := by
    refine sum_wgt_le hG hdeg hΔ hl hμ htop ?_
    intro z hz
    rw [mem_compl] at hz
    exact exists_top hG ho _ z rfl hz
  -- choose one top per parent
  obtain ⟨Mt, hMsub, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := par G o) (↑(tops G o V) : Set (Fin n)) ((tops G o V).image (par G o))
    (by intro y hy; simpa using hy)
  refine ⟨Mt, fun x hx => mem_tops.1 (hMsub hx), hinj, ?_⟩
  -- fiber sums
  have hfib : ∀ x ∈ Mt, ∑ x' ∈ (tops G o V).filter (fun x' => par G o x' = par G o x), wgt lam G o x'
      ≤ Δ * wgt lam G o x := by
    intro x hx
    have hxt : x ∈ tops G o V := hMsub hx
    have hxo := htop x hxt
    have h1 : ∀ x' ∈ (tops G o V).filter (fun x' => par G o x' = par G o x),
        wgt lam G o x' = wgt lam G o x := by
      intro x' hx'
      rw [mem_filter] at hx'
      have h2 := wgt_par hG hl (htop x' hx'.1)
      have h3 := wgt_par hG hl hxo
      rw [hx'.2, h3] at h2
      have : lam * wgt lam G o x = lam * wgt lam G o x' := h2
      exact (mul_left_cancel₀ hlpos.ne' this).symm
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    have hcard : (((tops G o V).filter (fun x' => par G o x' = par G o x)).card : ℝ) ≤ Δ := by
      have : ((tops G o V).filter (fun x' => par G o x' = par G o x)).card ≤ Δ := by
        refine (card_le_card ?_).trans (card_children_le hG hdeg o (par G o x))
        intro x' hx'
        rw [mem_filter] at hx'
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨htop x' hx'.1, hx'.2⟩
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcard (hnn x)
  have hc : ∑ x ∈ tops G o V, wgt lam G o x ≤ Δ * ∑ x ∈ Mt, wgt lam G o x := by
    rw [← sum_fiberwise_of_maps_to (s := tops G o V) (t := (tops G o V).image (par G o)) (g := par G o)
      (fun x hx => mem_image_of_mem _ hx), ← himg, sum_image hinj, mul_sum]
    exact sum_le_sum hfib
  have hmpos : 0 < 1 - mu Δ lam := by linarith
  calc (1 - mu Δ lam) / Δ * defic lam G o V
      ≤ (1 - mu Δ lam) / Δ * ((1 - mu Δ lam)⁻¹ * ∑ x ∈ tops G o V, wgt lam G o x) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (1 - mu Δ lam) / Δ * ((1 - mu Δ lam)⁻¹ * (Δ * ∑ x ∈ Mt, wgt lam G o x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = ∑ x ∈ Mt, wgt lam G o x := by field_simp

end StrongDesign.Thm4
