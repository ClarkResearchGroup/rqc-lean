import Misc.Designs.Sharpenings.MatchingsHoles.Decay

/-!
# The support chain forgets the positions of the starting set

Exchange a site of the starting set `V` with a site outside. After one layer the two chains differ, up to the same
relabelling, only if exactly one of the two sites is occupied. For a small set this has probability about `1 - u/2`,
which is a gain over the decay `1/(2 - u)` of the potential; for a set of more than `n/(36 (q² + 1))` sites the
comparison of both sets with their union is enough.

## Main results

* `layerOp_map`: the layer commutes with relabellings of the sites.
* `suppEx_mem_le`: the event that a given site is occupied after a layer of disjoint gates.
* `swapLip_iterate`: exchanging one site of `V` changes the mean of a function with values in `[0, 1]` after `T` layers
  by at most `72 (q² + 1) n ρ^T ψ(|V|)`, `ρ = layerRate n q`.
* `abs_iterate_sub_le`: the mean after `j + (s + 2)` layers changes by at most `285 q² n r^j`, `r = lateRate n q`,
  between any two nonempty starting sets, if `u^s √n ≥ 1 ≥ u^(s+1) √n`.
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
/-- **A given site after a layer of disjoint gates.** For a nonnegative antitone function `h` of the size, the event
that `x` is occupied costs a factor `1 - u/2`, and it is impossible unless the gate at `x` meets `V`. -/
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

/-- One layer, for a set of at most `n/(36 (q² + 1))` sites. -/
theorem SwapLip.layerOp_small (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {D : ℝ} (hD : 0 ≤ D)
    {F : Finset (Fin n) → ℝ} (hF : SwapLip D F) {V : Finset (Fin n)}
    (hVn : 36 * ((q : ℝ) ^ 2 + 1) * V.card ≤ n) {x y : Fin n} (hx : x ∈ V) (hy : y ∉ V) :
    |layerOp q F V - layerOp q F (V.map (Equiv.swap x y).toEmbedding)| ≤ layerRate n q * D * psi V.card := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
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
    have : (0 : ℝ) ≤ 32 / n := by positivity
    linarith only [this, h6]
  have hsmall : 18 / (n : ℝ) ≤ 1 / ((q : ℝ) ^ 2 + 1) * (layerRate n q * psi V.card) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hrate (inv_le_psi hv) (by positivity)
      (by linarith only [hrate])) (by positivity))
    rw [one_div_mul_one_div, one_div_mul_one_div, div_le_div_iff₀ hnpos (by positivity)]
    linarith only [hVn]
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
theorem swapLip_iterate (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {g : Finset (Fin n) → ℝ}
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) (T : ℕ) :
    SwapLip (72 * ((q : ℝ) ^ 2 + 1) * n * layerRate n q ^ T) ((layerOp q)^[T] g) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr := (layerRate_pos (n := n) hq).le
  -- large sets
  have hlarge : ∀ (T : ℕ) (V : Finset (Fin n)) (x y : Fin n), (n : ℝ) ≤ 36 * ((q : ℝ) ^ 2 + 1) * V.card →
      x ∈ V → y ∉ V →
      |(layerOp q)^[T] g V - (layerOp q)^[T] g (V.map (Equiv.swap x y).toEmbedding)| ≤
        72 * ((q : ℝ) ^ 2 + 1) * n * layerRate n q ^ T * psi V.card := by
    intro T V x y hVn hx hy
    have hL : 0 ≤ layerRate n q ^ T * (n : ℝ) ^ 2 := mul_nonneg (pow_nonneg hr T) (sq_nonneg _)
    refine (((psiLip_of_mem_unit hg).iterate hq hn h2 (sq_nonneg _) T).abs_sub_swap_le hL hx hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (psi_pos (card_pos.2 ⟨x, hx⟩)).le
    rw [div_le_iff₀ (by exact_mod_cast card_pos.2 ⟨x, hx⟩)]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVn hnpos.le) (pow_nonneg hr T)
    linarith only [h4]
  induction T with
  | zero =>
    intro V x y hx hy
    rcases le_total (n : ℝ) (36 * ((q : ℝ) ^ 2 + 1) * V.card) with h | h
    · exact hlarge 0 V x y h hx hy
    · have hv : 1 ≤ V.card := card_pos.2 ⟨x, hx⟩
      have h3 : |g V - g (V.map (Equiv.swap x y).toEmbedding)| ≤ 1 := abs_le.2
        ⟨by linarith only [(hg V).1, (hg (V.map (Equiv.swap x y).toEmbedding)).2],
          by linarith only [(hg V).2, (hg (V.map (Equiv.swap x y).toEmbedding)).1]⟩
      have hv' : (0 : ℝ) < V.card := by exact_mod_cast hv
      have hvn : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
      have h4 : 1 / (n : ℝ) ≤ psi V.card := (one_div_le_one_div_of_le hv' hvn).trans (inv_le_psi hv)
      have h5 : 1 ≤ 72 * ((q : ℝ) ^ 2 + 1) * n * (1 / n) := by
        rw [mul_assoc, mul_one_div_cancel hnpos.ne']
        nlinarith only [sq_nonneg (q : ℝ)]
      rw [pow_zero, mul_one]
      exact h3.trans (h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  | succ T ih =>
    intro V x y hx hy
    rcases le_total (n : ℝ) (36 * ((q : ℝ) ^ 2 + 1) * V.card) with h | h
    · exact hlarge (T + 1) V x y h hx hy
    · rw [Function.iterate_succ_apply']
      refine (ih.layerOp_small hq hn h2 (mul_nonneg (by positivity) (pow_nonneg hr T)) h hx hy).trans_eq ?_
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
theorem SwapLip.abs_sub_relabelMean_le {D : ℝ} (hD : 0 ≤ D) {F : Finset (Fin n) → ℝ} (hF : SwapLip D F)
    {V : Finset (Fin n)} (hV : V.Nonempty) : |F V - relabelMean F V| ≤ 3 * D := by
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
    ∃ h : ℕ → ℝ, (∀ w, 0 ≤ h w ∧ h w ≤ 1) ∧ relabelMean g = fun A : Finset (Fin n) => h A.card := by
  refine ⟨fun w => setAvg n w g, fun w => ⟨setAvg_nonneg fun A _ => (hg A).1, ?_⟩,
    funext fun A => permAvg_map_eq_setAvg A g⟩
  rcases le_or_gt w n with hw | hw
  · exact setAvg_le_const hw fun A _ => (hg A).2
  · change setAvg n w g ≤ 1
    unfold setAvg
    rw [powersetCard_eq_empty.2 (by simpa using hw)]
    simp

/-- **The support chain forgets its start.** The numbers `s` and `s + 2` are the length of the last phase, in which the
number of differences between nested supports decays by the factor `u` per layer. -/
theorem abs_iterate_sub_le (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {g : Finset (Fin n) → ℝ}
    (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) {s : ℕ} (hs : 1 ≤ oneSiteProb q ^ s * √n) (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1)
    (j : ℕ) {V W : Finset (Fin n)} (hV : V.Nonempty) (hW : W.Nonempty) :
    |(layerOp q)^[j + (s + 2)] g V - (layerOp q)^[j + (s + 2)] g W| ≤ 285 * (q : ℝ) ^ 2 * n * lateRate n q ^ j := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (by norm_num) (20 * q))) hnq
  have hr := lateRate_pos (n := n) hq
  have hr1 := lateRate_le hq hnq
  have hρ := (layerRate_pos (n := n) hq).le
  have hle : layerRate n q ≤ lateRate n q :=
    le_trans (le_add_of_nonneg_right (by positivity)) (layerRate_add_le hq (by omega))
  have hD : 0 ≤ 72 * ((q : ℝ) ^ 2 + 1) * n * layerRate n q ^ (j + (s + 2)) := by positivity
  obtain ⟨h, hh, hsym⟩ := relabelMean_eq_card g hg
  -- the exchange of sites gains at least three layers
  have h3 : layerRate n q ^ (j + (s + 2)) ≤ lateRate n q ^ j * (1 / 4) := by
    refine (pow_le_pow_left₀ hρ hle _).trans ?_
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le j)
    calc lateRate n q ^ (s + 2) ≤ lateRate n q ^ 3 :=
          pow_le_pow_of_le_one hr.le (by linarith only [hr1]) (by have := one_le_scale hq hnq hs'; omega)
      _ ≤ (627 / 1000) ^ 3 := pow_le_pow_left₀ hr.le hr1 3
      _ ≤ _ := by norm_num
  have hone : ∀ A : Finset (Fin n), A.Nonempty →
      |(layerOp q)^[j + (s + 2)] g A - relabelMean ((layerOp q)^[j + (s + 2)] g) univ| ≤
        285 / 2 * (q : ℝ) ^ 2 * n * lateRate n q ^ j := by
    intro A hA
    have h4 := (swapLip_iterate hq hn h2 hg (j + (s + 2))).abs_sub_relabelMean_le hD hA
    have h5 := abs_iterate_card_sub_univ_le hq hn hnq hh hs hs' j hA
    rw [← hsym, iterate_relabelMean] at h5
    have h6 := _root_.abs_sub_le ((layerOp q)^[j + (s + 2)] g A) (relabelMean ((layerOp q)^[j + (s + 2)] g) A)
      (relabelMean ((layerOp q)^[j + (s + 2)] g) univ)
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 216 * ((q : ℝ) ^ 2 + 1) * n by positivity)
    have h8 : 0 ≤ (n : ℝ) * lateRate n q ^ j * ((q : ℝ) ^ 2 - 4) :=
      mul_nonneg (by positivity) (by nlinarith only [hq'])
    linarith only [h4, h5, h6, h7, h8]
  have h13 := hone V hV
  have h14 := hone W hW
  have h15 := _root_.abs_sub_le ((layerOp q)^[j + (s + 2)] g V) (relabelMean ((layerOp q)^[j + (s + 2)] g) univ)
    ((layerOp q)^[j + (s + 2)] g W)
  rw [abs_sub_comm (relabelMean ((layerOp q)^[j + (s + 2)] g) univ)] at h15
  linarith only [h13, h14, h15]

end StrongDesign

end
