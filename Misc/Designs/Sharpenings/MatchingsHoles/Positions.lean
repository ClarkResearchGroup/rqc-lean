import Misc.Designs.Sharpenings.MatchingsHoles.Layer

/-!
# The support chain forgets the positions of the starting set

Exchange a site of the starting set `V` with a site outside. After one layer the two chains differ, up to the same
relabelling, only if exactly one of the two sites is occupied. For a small set this has probability about `1 - u/2`,
which is a gain over the decay `1/(2 - u)` of the potential; for a set of more than `√n` sites the comparison of
both sets with their union is enough.

## Main results

* `layerOp_map`: the layer commutes with relabellings of the sites.
* `suppEx_mem_le`: the event that a given site is occupied after a layer of disjoint gates.
* `SwapLip.iterate`: exchanging one site of `V` changes the mean of a function with values in `[0, 1]` after `T` layers by
  at most `2 n^(3/2) ρ^T ψ(|V|)`, `ρ = layerRate n q`.
* `abs_iterate_sub_le`: the mean after `T ≥ 1` layers changes by at most `42 q n^(3/2) ρ^T` between any two nonempty
  starting sets.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign LayerGates PairCount

variable {n q : ℕ}

/-! ## Relabelling -/

/-- An edge with its sites relabelled. -/
def relabelEdge (τ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨(τ e.1.1, τ e.1.2), fun h => e.2 (τ.injective h)⟩

theorem gateS_map (τ : Equiv.Perm (Fin n)) (e : Edge n) (mk : Mark) (V : Finset (Fin n)) :
    gateS (relabelEdge τ e) mk (V.map τ.toEmbedding) = (gateS e mk V).map τ.toEmbedding := by
  have hb : bits (relabelEdge τ e) (V.map τ.toEmbedding) = bits e V := by
    simp [bits, relabelEdge]
  ext y
  rw [mem_map_equiv, gateS, gateS, hb, setPair, setPair, mem_filter, mem_filter]
  simp only [mem_univ, true_and, pairBit, relabelEdge, Equiv.symm_apply_eq, mem_map_equiv]

theorem suppEx_map (q : ℕ) (τ : Equiv.Perm (Fin n)) (S : List (Edge n)) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    suppEx q (S.map (relabelEdge τ)) (fun φ => F (φ (V.map τ.toEmbedding))) =
      suppEx q S fun φ => F ((φ V).map τ.toEmbedding) := by
  induction S generalizing F with
  | nil =>
    rw [List.map_nil, suppEx_nil, suppEx_nil]
    rfl
  | cons e S ih =>
    rw [List.map_cons, suppEx_cons, suppEx_cons]
    refine sum_congr rfl fun mk _ => congrArg (wt q mk * ·) ?_
    simp only [Function.comp_apply]
    rw [ih fun A => F (gateS (relabelEdge τ e) mk A)]
    simp only [gateS_map]

theorem matchLayer_mul (τ σ : Equiv.Perm (Fin n)) : matchLayer (τ * σ) = (matchLayer σ).map (relabelEdge τ) := by
  unfold matchLayer
  rw [List.map_map]
  rfl

/-- The layer commutes with relabellings of the sites. -/
theorem layerOp_map (τ : Equiv.Perm (Fin n)) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    layerOp q F (V.map τ.toEmbedding) = layerOp q (fun A => F (A.map τ.toEmbedding)) V := by
  unfold layerOp
  simp only [← suppEx_map, ← matchLayer_mul]
  unfold permAvg
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft τ) fun σ =>
    suppEx q (matchLayer σ) fun φ => F (φ (V.map τ.toEmbedding))).symm

/-- The mean over all relabellings of the sites. -/
def relabelMean (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ := permAvg n fun π => F (V.map π.toEmbedding)

theorem layerOp_relabelMean (F : Finset (Fin n) → ℝ) : layerOp q (relabelMean F) = relabelMean (layerOp q F) := by
  funext V
  have h : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => relabelMean F (φ V)) =
      permAvg n fun π => suppEx q (matchLayer σ) fun φ => F ((φ V).map π.toEmbedding) := by
    intro σ
    simp only [relabelMean, suppEx, markEx, ← permAvg_const_mul, ← permAvg_sum]
  simp only [relabelMean, layerOp_map]
  simp only [layerOp, h]
  unfold permAvg
  simp only [mul_sum]
  rw [sum_comm]

theorem iterate_relabelMean (F : Finset (Fin n) → ℝ) (T : ℕ) :
    (layerOp q)^[T] (relabelMean F) = relabelMean ((layerOp q)^[T] F) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, layerOp_relabelMean]

/-! ## The event that a site is occupied after a layer -/

/-- Some gate of `B` that touches `x` meets `V`. -/
def HitAt (B : List (Edge n)) (V : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ e ∈ B, (e.1.1 = x ∨ e.1.2 = x) ∧ (e.1.1 ∈ V ∨ e.1.2 ∈ V)

/-- Gates that do not touch `x` do not change whether `x` is occupied. -/
theorem suppEx_mem_of_untouched (q : ℕ) {x : Fin n} : ∀ {B : List (Edge n)}, (∀ e ∈ B, e.1.1 ≠ x ∧ e.1.2 ≠ x) →
    ∀ (V : Finset (Fin n)) (H : (Finset (Fin n) → Finset (Fin n)) → ℝ),
      suppEx q B (fun φ => if x ∈ φ V then H φ else 0) = if x ∈ V then suppEx q B H else 0
  | [], _, V, H => by simp [suppEx_nil]
  | e :: B, h, V, H => by
    have he := h e List.mem_cons_self
    have hg : ∀ (mk : Mark) (A : Finset (Fin n)), x ∈ gateS e mk A ↔ x ∈ A := fun mk A =>
      mem_setPair_of_ne _ _ _ _ he.1.symm he.2.symm
    simp only [suppEx_cons, Function.comp_apply, hg]
    simp only [suppEx_mem_of_untouched q (fun g hg => h g (List.mem_cons_of_mem e hg)) V]
    split_ifs
    · rfl
    · simp

theorem suppEx_append_singleton (q : ℕ) (B : List (Edge n)) (e : Edge n)
    (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (B ++ [e]) F = ∑ mk, wt q mk * suppEx q B fun φ => F (φ ∘ gateS e mk) := by
  rw [suppEx_append, suppEx_cons]
  simp only [suppEx_nil, Function.comp_id]

open Classical in
/-- **A given site after a layer of disjoint gates.** For a nonnegative antitone function `h` of the size, the event that
`x` is occupied costs a factor `1 - u/2`, and it is impossible unless the gate at `x` meets `V`. -/
theorem suppEx_mem_le (hq : 1 ≤ q) {h : ℕ → ℝ} (h0 : ∀ w, 1 ≤ w → 0 ≤ h w) (hanti : ∀ a b, 1 ≤ a → a ≤ b → h b ≤ h a)
    {x : Fin n} (B : List (Edge n)) : B.Pairwise GDisj → (∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x) →
    ∀ V : Finset (Fin n), V.Nonempty → suppEx q B (fun φ => if x ∈ φ V then h (φ V).card else 0) ≤
      (if HitAt B V x then coefP q else 0) * suppEx q B fun φ => h (φ V).card := by
  have hnn : ∀ (B : List (Edge n)) (V : Finset (Fin n)), V.Nonempty → 0 ≤ suppEx q B fun φ => h (φ V).card := by
    intro B V hV
    rw [← suppEx_const q B 0]
    exact suppEx_mono_nested hq B fun φ _ hne => h0 _ (card_pos.2 (hne V hV))
  have hP : 0 ≤ coefP q := by
    rw [coefP_eq]
    exact add_nonneg (coefA_nonneg hq) (coefB_nonneg q)
  induction B using List.reverseRecOn with
  | nil =>
    rintro - ⟨e, he, -⟩
    exact absurd he (List.not_mem_nil)
  | append_singleton B e ih =>
    intro hB hx V hV
    obtain ⟨hB1, -, hB2⟩ := List.pairwise_append.1 hB
    have hBe : ∀ g ∈ B, GDisj g e := fun g hg => hB2 g hg e (List.mem_singleton_self e)
    rw [suppEx_append_singleton, suppEx_append_singleton]
    simp only [Function.comp_apply]
    by_cases hex : e.1.1 = x ∨ e.1.2 = x
    · -- the gate at `x` acts first
      have hun : ∀ g ∈ B, g.1.1 ≠ x ∧ g.1.2 ≠ x := by
        intro g hg
        obtain ⟨h1, h2, h3, h4⟩ := hBe g hg
        rcases hex with rfl | rfl
        · exact ⟨h1, h3⟩
        · exact ⟨h2, h4⟩
      have hstep : ∀ mk : Mark, suppEx q B (fun φ => if x ∈ φ (gateS e mk V) then h (φ (gateS e mk V)).card else 0) =
          if x ∈ gateS e mk V then suppEx q B (fun φ => h (φ (gateS e mk V)).card) else 0 := fun mk =>
        suppEx_mem_of_untouched q hun _ fun φ => h (φ (gateS e mk V)).card
      simp only [hstep]
      by_cases ht : e.1.1 ∈ V ∨ e.1.2 ∈ V
      · have hhit : HitAt (B ++ [e]) V x := ⟨e, by simp, hex, ht⟩
        have htt : (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) = true := by simpa using ht
        have g0 : gateS e 0 V = setPair e true true V := by simp only [gateS, suppOut, bits, htt]; rfl
        have g1 : gateS e 1 V = setPair e true false V := by simp only [gateS, suppOut, bits, htt]; rfl
        have g2 : gateS e 2 V = setPair e false true V := by simp only [gateS, suppOut, bits, htt]; rfl
        have w0 : wt q 0 = coefA q := rfl
        have w1 : wt q 1 = coefB q := rfl
        have w2 : wt q 2 = coefB q := rfl
        rw [ite_eq_left hhit]
        simp only [Fin.sum_univ_three, g0, g1, g2, w0, w1, w2]
        have hR : suppEx q B (fun φ => h (φ (setPair e true false V)).card) =
            suppEx q B (fun φ => h (φ (setPair e false true V)).card) := by
          rw [suppEx_card q B hB1, suppEx_card q B hB1, meetCount_setPair hBe, meetCount_setPair hBe,
            card_freeSites_setPair hBe, card_freeSites_setPair hBe]
          simp
        have hR2 : suppEx q B (fun φ => h (φ (setPair e true true V)).card) ≤
            suppEx q B (fun φ => h (φ (setPair e false true V)).card) := by
          refine suppEx_mono_nested hq B fun φ hmono hne => hanti _ _ (card_pos.2 (hne _ ?_)) (card_le_card (hmono ?_))
          · exact ⟨e.1.2, (mem_setPair_snd _ _ _ _).2 rfl⟩
          · rw [← insert_erase_eq₂, ← insert_insert_eq]
            intro y hy
            simp only [mem_insert, mem_erase] at hy ⊢
            tauto
        have hs := coefA_add_two_coefB q
        have hA := coefA_nonneg hq
        have hb := coefB_nonneg q
        have e3 := coefP_eq q
        rw [hR]
        set R := suppEx q B (fun φ => h (φ (setPair e false true V)).card)
        set R' := suppEx q B (fun φ => h (φ (setPair e true true V)).card)
        have hkey := mul_nonneg (mul_nonneg hb hA) (sub_nonneg.2 hR2)
        have hA' : coefA q = 1 - 2 * coefB q := by linarith only [hs]
        rcases hex with rfl | rfl
        · simp only [mem_setPair_fst, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
          rw [e3]
          rw [hA'] at hkey ⊢
          linarith only [hkey]
        · simp only [mem_setPair_snd, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
          rw [e3]
          rw [hA'] at hkey ⊢
          linarith only [hkey]
      · have hnot : ∀ mk : Mark, x ∉ gateS e mk V := by
          have htf : (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) = false := by simpa using ht
          intro mk
          rcases hex with rfl | rfl
          · rw [gateS, mem_setPair_fst]
            fin_cases mk <;> simp [suppOut, bits, htf]
          · rw [gateS, mem_setPair_snd]
            fin_cases mk <;> simp [suppOut, bits, htf]
        simp only [hnot, ↓reduceIte, mul_zero, sum_const_zero]
        refine mul_nonneg (by split_ifs <;> [exact hP; exact le_rfl]) (sum_nonneg fun mk _ => ?_)
        exact mul_nonneg (wt_nonneg hq mk) (hnn B _ (gateS_nonempty e mk hV))
    · -- a gate elsewhere
      have hx' : ∃ g ∈ B, g.1.1 = x ∨ g.1.2 = x := by
        obtain ⟨g, hg, hgx⟩ := hx
        rcases List.mem_append.1 hg with hg | hg
        · exact ⟨g, hg, hgx⟩
        · rw [List.mem_singleton.1 hg] at hgx
          exact absurd hgx hex
      have hhit : ∀ mk : Mark, HitAt B (gateS e mk V) x ↔ HitAt (B ++ [e]) V x := by
        intro mk
        have hmem : ∀ g ∈ B, (g.1.1 ∈ gateS e mk V ∨ g.1.2 ∈ gateS e mk V) ↔ (g.1.1 ∈ V ∨ g.1.2 ∈ V) := by
          intro g hg
          obtain ⟨h1, h2, h3, h4⟩ := hBe g hg
          rw [gateS, mem_setPair_of_ne _ _ _ _ h1 h2, mem_setPair_of_ne _ _ _ _ h3 h4]
        constructor
        · rintro ⟨g, hg, h1, h2⟩
          exact ⟨g, List.mem_append_left _ hg, h1, (hmem g hg).1 h2⟩
        · rintro ⟨g, hg, h1, h2⟩
          rcases List.mem_append.1 hg with hg | hg
          · exact ⟨g, hg, h1, (hmem g hg).2 h2⟩
          · rw [List.mem_singleton.1 hg] at h1
            exact absurd h1 hex
      rw [mul_sum]
      refine sum_le_sum fun mk _ => ?_
      have h1 := ih hB1 hx' (gateS e mk V) (gateS_nonempty e mk hV)
      simp only [hhit] at h1
      refine (mul_le_mul_of_nonneg_left h1 (wt_nonneg hq mk)).trans_eq ?_
      ring

/-! ## One exchange -/

theorem hitAt_matchLayer {σ : Equiv.Perm (Fin n)} {V : Finset (Fin n)} {x : Fin n} (hx : x ∉ V)
    (h : HitAt (matchLayer σ) V x) : ∃ y ∈ V, half (σ.symm x) = half (σ.symm y) := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  have hab : half (σ.symm (σ ⟨2 * i.val, by omega⟩)) = half (σ.symm (σ ⟨2 * i.val + 1, by omega⟩)) := by
    simp only [Equiv.symm_apply_apply, half]
    omega
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2 hx
  · exact ⟨_, h2, hab⟩
  · exact ⟨_, h2, hab.symm⟩
  · exact absurd h2 hx

/-- Exchanging a site of `V` with a site outside changes `F` by at most `D ψ(|V|)`. -/
def SwapLip (D : ℝ) (F : Finset (Fin n) → ℝ) : Prop :=
  ∀ (V : Finset (Fin n)) (x y : Fin n), x ∈ V → y ∉ V →
    |F V - F (V.map (Equiv.swap x y).toEmbedding)| ≤ D * psi V.card

theorem map_swap_eq_self {V : Finset (Fin n)} {x y : Fin n} (h : x ∈ V ↔ y ∈ V) :
    V.map (Equiv.swap x y).toEmbedding = V := by
  ext z
  rw [mem_map_equiv, Equiv.symm_swap]
  by_cases h1 : z = x
  · rw [h1, Equiv.swap_apply_left, h]
  by_cases h2 : z = y
  · rw [h2, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The comparison with the union of the two sets, for large sets. -/
theorem PsiLip.abs_sub_swap_le {L : ℝ} (hL : 0 ≤ L) {F : Finset (Fin n) → ℝ} (hF : PsiLip L F) {V : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ V) (hy : y ∉ V) :
    |F V - F (V.map (Equiv.swap x y).toEmbedding)| ≤ 2 * L / V.card * psi V.card := by
  have hV : V.Nonempty := ⟨x, hx⟩
  have hv : 1 ≤ V.card := card_pos.2 hV
  have hv' : (1 : ℝ) ≤ V.card := by exact_mod_cast hv
  have h1 := hF V (insert y V) hV (subset_insert y V)
  have hsub : V.map (Equiv.swap x y).toEmbedding ⊆ insert y V := by
    intro z hz
    rw [mem_map_equiv, Equiv.symm_swap] at hz
    by_cases h1 : z = y
    · exact mem_insert.2 (Or.inl h1)
    by_cases h2 : z = x
    · exact mem_insert.2 (Or.inr (h2 ▸ hx))
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1] at hz
    exact mem_insert_of_mem hz
  have h2 := hF _ (insert y V) (hV.map) hsub
  rw [card_map] at h2
  rw [card_insert_of_notMem hy] at h1 h2
  have h3 : psi V.card - psi (V.card + 1) ≤ 1 / V.card * psi V.card := by
    rw [psi_sub_eq hv (by omega), psi]
    push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith only [hv']) (by linarith only [hv']))
      (mul_pos (by linarith only [hv']) (by linarith only [hv']))]
    nlinarith only [hv']
  have h4 := abs_sub_le (F V) (F (insert y V)) (F (V.map (Equiv.swap x y).toEmbedding))
  rw [abs_sub_comm (F (insert y V))] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have e : 2 * L / V.card * psi V.card = L * (1 / V.card * psi V.card) + L * (1 / V.card * psi V.card) := by ring
  rw [e]
  linarith only [h1, h2, h4, h5]

theorem suppEx_psi_le (hq : 2 ≤ q) (hn : Even n) (σ : Equiv.Perm (Fin n)) {V : Finset (Fin n)} (hV : V.Nonempty) :
    suppEx q (matchLayer σ) (fun φ => psi (φ V).card) ≤ 6 / V.card := by
  have h1 := meetCount_pos hn σ hV
  have h2 : (V.card : ℝ) ≤ 2 * meetCount V (matchLayer σ) := by exact_mod_cast card_le_two_mul_meetCount hn σ V
  have hv : (0 : ℝ) < V.card := by exact_mod_cast card_pos.2 hV
  have hm : (0 : ℝ) < meetCount V (matchLayer σ) := by exact_mod_cast h1
  rw [suppEx_matchLayer_card hn]
  refine (sizeEx_mono (g := fun _ => 6 / (V.card : ℝ)) (oneSiteProb_pos q).le (oneSiteProb_le_one hq) _
    fun w hw => ?_).trans_eq (sizeEx_const _ _ _)
  refine (psi_anti h1 hw).trans ((psi_le h1).trans ?_)
  rw [div_le_div_iff₀ hm hv]
  linarith only [h2]

/-- The mean of `ψ` after a layer. -/
theorem permAvg_suppEx_psi_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {V : Finset (Fin n)} (hV : V.Nonempty) :
    permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => psi (φ V).card) ≤ layerRate n q * psi V.card + 6 / n := by
  have h1 := permAvg_suppEx_psi_sub_le hq hn h2 hV (subset_univ V)
  simp only [suppEx_sub, permAvg_sub, card_univ, Fintype.card_fin] at h1
  have hne : (univ : Finset (Fin n)).Nonempty := hV.mono (subset_univ V)
  have h3 : permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => psi (φ univ).card) ≤ 6 / n := by
    rw [← permAvg_const (n := n) (6 / (n : ℝ))]
    refine permAvg_mono fun σ => ?_
    have := suppEx_psi_le hq hn σ hne
    rwa [card_univ, Fintype.card_fin] at this
  have h4 := mul_nonneg (layerRate_pos (n := n) hq).le (psi_pos (a := n) (by omega)).le
  linarith only [h1, h3, h4]

/-- The second site of an exchange is occupied after a layer only if it is matched with a site of `V`. -/
theorem permAvg_suppEx_mem_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {V : Finset (Fin n)} (hV : V.Nonempty) {y : Fin n}
    (hy : y ∉ V) : permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => if y ∈ φ V then psi (φ V).card else 0) ≤
      12 / n := by
  classical
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hv : (0 : ℝ) < V.card := by exact_mod_cast card_pos.2 hV
  have hP1 : coefP q ≤ 1 := by
    have h1 := coefA_add_two_coefB q
    have h3 := coefB_nonneg q
    rw [coefP_eq]
    linarith only [h1, h3]
  have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => if y ∈ φ V then psi (φ V).card else 0) ≤
      6 / V.card * ∑ z ∈ V, if half (σ.symm y) = half (σ.symm z) then (1 : ℝ) else 0 := by
    intro σ
    have h1 := suppEx_mem_le hq1 (fun w hw => (psi_pos hw).le) (fun a b ha hab => psi_anti ha hab) (matchLayer σ)
      (matchLayer_pairwise σ) (exists_mem_matchLayer hn σ y) V hV
    refine h1.trans ?_
    have h3 : (0 : ℝ) ≤ ∑ z ∈ V, if half (σ.symm y) = half (σ.symm z) then (1 : ℝ) else 0 :=
      sum_nonneg fun z _ => by split_ifs <;> norm_num
    split_ifs with hhit
    · obtain ⟨z, hz, hyz⟩ := hitAt_matchLayer hy hhit
      have h4 : (1 : ℝ) ≤ ∑ z ∈ V, if half (σ.symm y) = half (σ.symm z) then (1 : ℝ) else 0 := by
        refine le_trans ?_ (single_le_sum (f := fun z => if half (σ.symm y) = half (σ.symm z) then (1 : ℝ) else 0)
          (fun z _ => by split_ifs <;> norm_num) hz)
        simp [hyz]
      have h5 := suppEx_psi_le hq hn σ hV
      have h6 : 0 ≤ suppEx q (matchLayer σ) fun φ => psi (φ V).card := by
        rw [← suppEx_const q (matchLayer σ) 0]
        exact suppEx_mono_nested hq1 _ fun φ _ hne => (psi_pos (card_pos.2 (hne V hV))).le
      calc coefP q * suppEx q (matchLayer σ) (fun φ => psi (φ V).card)
          ≤ 1 * suppEx q (matchLayer σ) (fun φ => psi (φ V).card) := mul_le_mul_of_nonneg_right hP1 h6
        _ ≤ 6 / V.card * 1 := by rw [one_mul, mul_one]; exact h5
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    · rw [zero_mul]
      exact mul_nonneg (by positivity) h3
  refine (permAvg_mono hpt).trans ?_
  rw [permAvg_const_mul, permAvg_sum]
  have h7 : ∑ z ∈ V, permAvg n (fun σ => if half (σ.symm y) = half (σ.symm z) then (1 : ℝ) else 0) ≤
      V.card * (2 / n) := by
    refine (sum_le_card_nsmul _ _ (2 / (n : ℝ)) fun z hz => ?_).trans_eq (nsmul_eq_mul _ _)
    refine (permAvg_matched_le h2 (x := y) (y := z) fun h => hy (h ▸ hz)).trans ?_
    rw [div_le_div_iff₀ (by linarith only [hn']) (by linarith only [hn'])]
    linarith only [hn']
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- One layer, for a set of at most `√n` sites. -/
theorem SwapLip.layerOp_small (hq : 2 ≤ q) (hn : Even n) (hn0 : 36 * ((q : ℝ) ^ 2 + 1) ≤ √n) {D : ℝ} (hD : 0 ≤ D)
    {F : Finset (Fin n) → ℝ} (hF : SwapLip D F) {V : Finset (Fin n)} (hVn : (V.card : ℝ) ≤ √n) {x y : Fin n}
    (hx : x ∈ V) (hy : y ∉ V) :
    |layerOp q F V - layerOp q F (V.map (Equiv.swap x y).toEmbedding)| ≤ layerRate n q * D * psi V.card := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hs0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by positivity) hn0
  have hnpos : (0 : ℝ) < n := Real.sqrt_pos.1 hs0
  have hss := Real.mul_self_sqrt hnpos.le
  have h2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    have : 0 < n := by exact_mod_cast hnpos
    omega
  have hV : V.Nonempty := ⟨x, hx⟩
  have hv : 1 ≤ V.card := card_pos.2 hV
  have hv' : (0 : ℝ) < V.card := by exact_mod_cast hv
  rw [layerOp_map]
  have e1 : layerOp q F V - layerOp q (fun A => F (A.map (Equiv.swap x y).toEmbedding)) V =
      permAvg n fun σ => suppEx q (matchLayer σ) fun φ => F (φ V) - F ((φ V).map (Equiv.swap x y).toEmbedding) := by
    simp only [suppEx_sub, permAvg_sub]
    rfl
  rw [e1]
  refine (abs_permAvg_le _).trans ((permAvg_mono fun σ => abs_suppEx_le hq1 _ _).trans ?_)
  -- only the event that exactly one of the two sites is occupied contributes
  have hpt : ∀ φ : Finset (Fin n) → Finset (Fin n), (∀ T : Finset (Fin n), T.Nonempty → (φ T).Nonempty) →
      |F (φ V) - F ((φ V).map (Equiv.swap x y).toEmbedding)| ≤
        D * ((if x ∈ φ V then psi (φ V).card else 0) + if y ∈ φ V then psi (φ V).card else 0) := by
    intro φ hne
    have hpos := (psi_pos (card_pos.2 (hne V hV))).le
    by_cases h1 : x ∈ φ V <;> by_cases h3 : y ∈ φ V
    · rw [map_swap_eq_self (by simp only [h1, h3]), sub_self, abs_zero]
      simp only [h1, h3, ↓reduceIte]
      exact mul_nonneg hD (add_nonneg hpos hpos)
    · simp only [h1, h3, ↓reduceIte, add_zero]
      exact hF _ x y h1 h3
    · simp only [h1, h3, ↓reduceIte, zero_add]
      rw [Equiv.swap_comm]
      exact hF _ y x h3 h1
    · rw [map_swap_eq_self (by simp only [h1, h3]), sub_self, abs_zero]
      simp only [h1, h3, ↓reduceIte, add_zero, mul_zero, le_refl]
  refine (permAvg_mono fun σ => suppEx_mono_nested hq1 (matchLayer σ) fun φ _ hne => hpt φ hne).trans ?_
  simp only [suppEx_const_mul, permAvg_const_mul, suppEx_add, permAvg_add]
  have hP : coefP q = 1 - 1 / ((q : ℝ) ^ 2 + 1) := by
    have h1 := coefA_add_two_coefB q
    rw [coefP_eq]
    have h3 : coefB q = 1 / ((q : ℝ) ^ 2 + 1) := rfl
    linarith only [h1, h3]
  have hP0 : 0 ≤ coefP q := by
    rw [coefP_eq]
    exact add_nonneg (coefA_nonneg hq1) (coefB_nonneg q)
  have hP1 : coefP q ≤ 1 := by
    rw [hP]
    linarith only [show 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) by positivity]
  have hx1 : permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => if x ∈ φ V then psi (φ V).card else 0) ≤
      coefP q * (layerRate n q * psi V.card + 6 / n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (permAvg_suppEx_psi_le hq hn h2 hV) hP0)
    rw [← permAvg_const_mul]
    refine permAvg_mono fun σ => ?_
    refine (suppEx_mem_le hq1 (fun w hw => (psi_pos hw).le) (fun a b ha hab => psi_anti ha hab) (matchLayer σ)
      (matchLayer_pairwise σ) (exists_mem_matchLayer hn σ x) V hV).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · split_ifs
      · exact le_rfl
      · exact hP0
    · rw [← suppEx_const q (matchLayer σ) 0]
      exact suppEx_mono_nested hq1 _ fun φ _ hne => (psi_pos (card_pos.2 (hne V hV))).le
  have hy1 := permAvg_suppEx_mem_le hq hn h2 hV hy
  -- `18/n` is small against `ψ(|V|) / (q² + 1)`
  have hrate : 1 / 2 ≤ layerRate n q := by
    unfold layerRate
    have h5 := oneSiteProb_le hq
    have h6 := oneSiteProb_pos q
    rw [div_le_div_iff₀ two_pos (by linarith only [h5])]
    have : (0 : ℝ) ≤ 128 / n := by positivity
    linarith only [this, h6]
  have hpsi : 1 / √(n : ℝ) ≤ psi V.card := (one_div_le_one_div_of_le hv' hVn).trans (inv_le_psi hv)
  have hsmall : 18 / (n : ℝ) ≤ 1 / ((q : ℝ) ^ 2 + 1) * (layerRate n q * psi V.card) := by
    have h7 : 18 / (n : ℝ) ≤ 1 / ((q : ℝ) ^ 2 + 1) * (1 / 2 * (1 / √(n : ℝ))) := by
      have h10 : ∀ s A N : ℝ, s * s = N → 0 < s → 0 < A → 36 * A ≤ s → 18 / N ≤ 1 / A * (1 / 2 * (1 / s)) := by
        rintro s A N rfl hs hA h
        rw [one_div_mul_one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h hs.le]
      exact h10 _ _ _ hss hs0 (by positivity) hn0
    exact h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul hrate hpsi (by positivity) (by linarith only [hrate]))
      (by positivity))
  have h8 : coefP q * (6 / (n : ℝ)) ≤ 6 / n := mul_le_of_le_one_left (by positivity) hP1
  have h9 : permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => if x ∈ φ V then psi (φ V).card else 0) +
      permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => if y ∈ φ V then psi (φ V).card else 0) ≤
        layerRate n q * psi V.card := by
    have e : 18 / (n : ℝ) = 6 / n + 12 / n := by ring
    rw [e] at hsmall
    rw [mul_add, hP] at hx1
    rw [hP] at h8
    linarith only [hx1, hy1, hsmall, h8]
  refine (mul_le_mul_of_nonneg_left h9 hD).trans_eq ?_
  ring

/-- **Exchanges after `T` layers.** -/
theorem swapLip_iterate (hq : 2 ≤ q) (hn : Even n) (hn0 : 36 * ((q : ℝ) ^ 2 + 1) ≤ √n) {g : Finset (Fin n) → ℝ}
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) (T : ℕ) :
    SwapLip (2 * (n * √n) * layerRate n q ^ T) ((layerOp q)^[T] g) := by
  have hs0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by positivity) hn0
  have hnpos : (0 : ℝ) < n := Real.sqrt_pos.1 hs0
  have hss := Real.mul_self_sqrt hnpos.le
  have h2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    have : 0 < n := by exact_mod_cast hnpos
    omega
  have hr := (layerRate_pos (n := n) hq).le
  -- large sets
  have hlarge : ∀ (T : ℕ) (V : Finset (Fin n)) (x y : Fin n), √(n : ℝ) ≤ V.card → x ∈ V → y ∉ V →
      |(layerOp q)^[T] g V - (layerOp q)^[T] g (V.map (Equiv.swap x y).toEmbedding)| ≤
        2 * (n * √n) * layerRate n q ^ T * psi V.card := by
    intro T V x y hVn hx hy
    have hL : 0 ≤ layerRate n q ^ T * (n : ℝ) ^ 2 := mul_nonneg (pow_nonneg hr T) (sq_nonneg _)
    refine (((psiLip_of_mem_unit hg).iterate hq hn h2 (sq_nonneg _) T).abs_sub_swap_le hL hx hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (psi_pos (card_pos.2 ⟨x, hx⟩)).le
    rw [div_le_iff₀ (lt_of_lt_of_le hs0 hVn)]
    have h3 : (n : ℝ) ^ 2 ≤ n * √n * V.card := by
      calc (n : ℝ) ^ 2 = n * √n * √n := by rw [mul_assoc, hss]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hVn (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr T)
    linarith only [h4]
  induction T with
  | zero =>
    intro V x y hx hy
    rcases le_total (√(n : ℝ)) V.card with h | h
    · exact hlarge 0 V x y h hx hy
    · have hv : 1 ≤ V.card := card_pos.2 ⟨x, hx⟩
      have h3 : |g V - g (V.map (Equiv.swap x y).toEmbedding)| ≤ 1 := abs_le.2
        ⟨by linarith only [(hg V).1, (hg (V.map (Equiv.swap x y).toEmbedding)).2],
          by linarith only [(hg V).2, (hg (V.map (Equiv.swap x y).toEmbedding)).1]⟩
      have hv' : (0 : ℝ) < V.card := by exact_mod_cast hv
      have h4 : 1 / √(n : ℝ) ≤ psi V.card := (one_div_le_one_div_of_le hv' h).trans (inv_le_psi hv)
      have h5 : 1 ≤ 2 * (n * √n) * (1 / √(n : ℝ)) := by
        have h6 : (2 : ℝ) ≤ n := by exact_mod_cast h2
        rw [show 2 * (n * √n) * (1 / √(n : ℝ)) = 2 * n by field_simp]
        linarith only [h6]
      rw [pow_zero, mul_one]
      exact h3.trans (h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  | succ T ih =>
    intro V x y hx hy
    rcases le_total (√(n : ℝ)) V.card with h | h
    · exact hlarge (T + 1) V x y h hx hy
    · rw [Function.iterate_succ_apply']
      refine (ih.layerOp_small hq hn hn0 (mul_nonneg (by positivity) (pow_nonneg hr T)) h hx hy).trans_eq ?_
      rw [pow_succ]
      ring

/-! ## All exchanges -/

/-- Two sets of the same size. -/
theorem SwapLip.abs_sub_le {D : ℝ} (hD : 0 ≤ D) {F : Finset (Fin n) → ℝ} (hF : SwapLip D F) {W : Finset (Fin n)}
    (hW : W.Nonempty) (k : ℕ) : ∀ V : Finset (Fin n), V.card = W.card → (V \ W).card ≤ k →
      |F V - F W| ≤ k * (D * psi W.card) := by
  have hpos : 0 ≤ D * psi W.card := mul_nonneg hD (psi_pos (card_pos.2 hW)).le
  induction k with
  | zero =>
    intro V hc h
    have h1 : V ⊆ W := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 h))
    rw [eq_of_subset_of_card_le h1 hc.ge]
    simp
  | succ k ih =>
    intro V hc h
    by_cases h0 : (V \ W).card = 0
    · have h1 : V ⊆ W := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
      rw [eq_of_subset_of_card_le h1 hc.ge, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hpos
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    have h2 : 0 < (W \ V).card := by
      have h3 := card_sdiff_add_card_inter V W
      have h4 := card_sdiff_add_card_inter W V
      rw [inter_comm W V] at h4
      omega
    obtain ⟨y, hy⟩ := card_pos.1 h2
    rw [mem_sdiff] at hx hy
    have hyx : y ≠ x := fun e => hx.2 (e ▸ hy.1)
    set V' := V.map (Equiv.swap x y).toEmbedding with hV'
    have hsub : V' \ W ⊆ (V \ W).erase x := by
      intro z hz
      rw [mem_sdiff, hV', mem_map_equiv, Equiv.symm_swap] at hz
      have h1 : z ≠ y := fun e => hz.2 (e ▸ hy.1)
      have h3 : z ≠ x := fun e => by
        rw [e, Equiv.swap_apply_left] at hz
        exact hy.2 hz.1
      rw [Equiv.swap_apply_of_ne_of_ne h3 h1] at hz
      exact mem_erase.2 ⟨h3, mem_sdiff.2 hz⟩
    have hc' : V'.card = W.card := by rw [hV', card_map, hc]
    have h5 : (V' \ W).card ≤ k := by
      have h6 := card_le_card hsub
      rw [card_erase_of_mem (mem_sdiff.2 hx)] at h6
      omega
    have h7 := ih V' hc' h5
    have h8 := hF V x y hx.1 hy.2
    rw [hc] at h8
    have h9 := _root_.abs_sub_le (F V) (F V') (F W)
    push_cast
    linarith only [h7, h8, h9]

/-- The mean over all relabellings is close to the function itself. -/
theorem SwapLip.abs_sub_relabelMean_le {D : ℝ} (hD : 0 ≤ D) {F : Finset (Fin n) → ℝ} (hF : SwapLip D F) {V : Finset (Fin n)}
    (hV : V.Nonempty) : |F V - relabelMean F V| ≤ 3 * D := by
  have hv : 1 ≤ V.card := card_pos.2 hV
  have hv' : (0 : ℝ) < V.card := by exact_mod_cast hv
  have h1 : ∀ π : Equiv.Perm (Fin n), |F V - F (V.map π.toEmbedding)| ≤ 3 * D := by
    intro π
    have h2 := hF.abs_sub_le hD (hV.map (f := π.toEmbedding)) V.card V (card_map _).symm (card_le_card sdiff_subset)
    rw [card_map] at h2
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (psi_le hv) (mul_nonneg hv'.le hD)
    have h4 : (V.card : ℝ) * D * (3 / V.card) = 3 * D := by field_simp
    linarith only [h3, h4]
  have e : F V - relabelMean F V = permAvg n fun π => F V - F (V.map π.toEmbedding) := by
    rw [permAvg_sub, permAvg_const]
    rfl
  rw [e]
  exact (abs_permAvg_le _).trans ((permAvg_mono h1).trans_eq (permAvg_const _))

/-- After averaging over relabellings only the size matters. -/
theorem relabelMean_eq_card (g : Finset (Fin n) → ℝ) (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) :
    ∃ h : ℕ → ℝ, (∀ w, |h w| ≤ 1) ∧ relabelMean g = fun A : Finset (Fin n) => h A.card := by
  refine ⟨fun w => setAvg n w g, fun w => ?_, funext fun A => permAvg_map_eq_setAvg A g⟩
  rw [abs_of_nonneg (setAvg_nonneg fun A _ => (hg A).1)]
  rcases le_or_gt w n with hw | hw
  · exact setAvg_le_const hw fun A _ => (hg A).2
  · unfold setAvg
    rw [powersetCard_eq_empty.2 (by simpa using hw)]
    simp

/-- **The support chain forgets its start.** -/
theorem abs_iterate_sub_le (hq : 2 ≤ q) (hn : Even n) (hn0 : 36 * ((q : ℝ) ^ 2 + 1) ≤ √n) {g : Finset (Fin n) → ℝ}
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) {T : ℕ} (hT : 1 ≤ T) {V W : Finset (Fin n)} (hV : V.Nonempty) (hW : W.Nonempty) :
    |(layerOp q)^[T] g V - (layerOp q)^[T] g W| ≤ 42 * q * (n * √n) * layerRate n q ^ T := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by positivity) hn0
  have hnpos : (0 : ℝ) < n := Real.sqrt_pos.1 hs0
  have h2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    have : 0 < n := by exact_mod_cast hnpos
    omega
  have hr := layerRate_pos (n := n) hq
  have hrate : 1 / 2 ≤ layerRate n q := by
    unfold layerRate
    have h5 := oneSiteProb_le hq
    have h6 := oneSiteProb_pos q
    rw [div_le_div_iff₀ two_pos (by linarith only [h5])]
    have : (0 : ℝ) ≤ 128 / n := by positivity
    linarith only [this, h6]
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  set F := (layerOp q)^[S + 1] g with hF
  have hswap := swapLip_iterate hq hn hn0 hg (S + 1)
  have hD : 0 ≤ 2 * (n * √n) * layerRate n q ^ (S + 1) := by positivity
  obtain ⟨h, hh, hsym⟩ := relabelMean_eq_card g hg
  have hlip : PsiLip (layerRate n q ^ S * (3 * q * (n * √n))) (relabelMean F) := by
    rw [hF, ← iterate_relabelMean, Function.iterate_succ_apply, hsym]
    exact (psiLip_layerOp_card hq hn hh).iterate hq hn h2 (by positivity) S
  -- from any set to all sites
  have hone : ∀ A : Finset (Fin n), A.Nonempty →
      |F A - relabelMean F univ| ≤ 21 * q * (n * √n) * layerRate n q ^ (S + 1) := by
    intro A hA
    have ha : 1 ≤ A.card := card_pos.2 hA
    have h3 := hswap.abs_sub_relabelMean_le hD hA
    have h4 := hlip A univ hA (subset_univ A)
    have h5 : psi A.card - psi (univ : Finset (Fin n)).card ≤ 3 := by
      have h6 := (psi_anti le_rfl ha).trans_eq (show psi 1 = 3 by norm_num [psi])
      have h7 := psi_pos (a := (univ : Finset (Fin n)).card) (card_pos.2 (hA.mono (subset_univ A)))
      linarith only [h6, h7]
    have h8 := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    have h9 := _root_.abs_sub_le (F A) (relabelMean F A) (relabelMean F univ)
    have hK : 0 ≤ layerRate n q ^ S * (n * √n) := by positivity
    have h10 := mul_le_mul_of_nonneg_left hrate hK
    have h11 : layerRate n q ^ S * (n * √n) * layerRate n q ≤ layerRate n q ^ S * (n * √n) * layerRate n q * (q / 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hq'])
    have h12 := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ q by positivity)
    have e1 : 21 * q * (n * √n) * layerRate n q ^ (S + 1) =
        18 * (q * (layerRate n q ^ S * (n * √n) * layerRate n q)) +
          6 * (layerRate n q ^ S * (n * √n) * layerRate n q * (q / 2)) := by
      rw [pow_succ]
      ring
    rw [e1]
    have e2 : 2 * (n * √n) * layerRate n q ^ (S + 1) = 2 * (layerRate n q ^ S * (n * √n) * layerRate n q) := by
      rw [pow_succ]
      ring
    rw [e2] at h3
    linarith only [h3, h8, h9, h11, h12]
  have h13 := hone V hV
  have h14 := hone W hW
  have h15 := _root_.abs_sub_le (F V) (relabelMean F univ) (F W)
  rw [abs_sub_comm (relabelMean F univ)] at h15
  linarith only [h13, h14, h15]

end StrongDesign

end
