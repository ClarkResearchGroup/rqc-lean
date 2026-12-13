import StrongDesign.GridDStatement
import StrongDesign.GridDLW
import StrongDesign.GridIso

/-!
# Edge isoperimetry of the `D`-dimensional grid

The proof works on `Fin D → Fin L` (`adjF`, `bdF`) and transfers to the sites `Fin (L ^ D)` of `GridDStatement.lean`
through `finFunctionFinEquiv`, whose inverse sends `x` to its base-`L` digits `x / L ^ i % L`. `bdGD L D A` is the set
of ordered pairs `(x, y)` of grid-adjacent sites with `x ∈ A`, `y ∉ A` (one pair per boundary edge).

## Main results

* `StrongDesign.GridD.card_proj_le_match`: the number of lines in direction `i` that meet `A` is at most
  `|M_i| + |A| / L` for a matching `M_i ⊆ ∂A` (a line meeting `A` is either contained in `A`, and these lines are
  disjoint, or carries a boundary edge along the line; edges on distinct parallel lines are disjoint).
* `StrongDesign.GridD.iso_match_F`: for `1 ≤ D`, `1 ≤ |A|`, `2 |A| ≤ L^D`, a matching `M ⊆ ∂A` with
  `(1 − 2^(−1/D)) |A|^((D−1)/D) ≤ |M|`: take the direction with the largest `M_i`; the discrete Loomis–Whitney
  inequality gives `|A|^(D−1) ≤ ∏_i |π_i A| ≤ (|M| + |A|/L)^D`, and `|A|^(1/D) ≤ 2^(−1/D) L`.
* `StrongDesign.GridD.rD_ge`: `2^(1/D) ≥ 1 + log 2 / D`.
* `StrongDesign.GridD.gridDAdj_iff`: the adjacency of `GridDStatement.lean` is `adjF` on digits.
* `StrongDesign.GridD.iso_match_gridD`: for `m = min(|A|, L^D − |A|) ≥ 1`, a matching `M ⊆ bdGD L D A` with
  `(1 − 2^(−1/D)) m^((D−1)/D) ≤ |M|`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.GridD

variable {D L : ℕ}

/-- Grid adjacency on `Fin D → Fin L`: all coordinates agree except one, which differs by `1`. -/
def adjF (x y : Fin D → Fin L) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ ((x i).1 + 1 = (y i).1 ∨ (y i).1 + 1 = (x i).1)

/-- Boundary pairs `(x, y)`, `x ∈ A`, `y ∉ A`, adjacent, on `Fin D → Fin L`. -/
def bdF (A : Finset (Fin D → Fin L)) : Finset ((Fin D → Fin L) × (Fin D → Fin L)) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ adjF p.1 p.2

theorem adjF_symm {x y : Fin D → Fin L} (h : adjF x y) : adjF y x := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, fun j hj => (h1 j hj).symm, h2.symm⟩

theorem adjF_ne {x y : Fin D → Fin L} (h : adjF x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, _, h2 | h2⟩ := h <;> omega

/-- A line in direction `i` that meets `A` and is not contained in `A` carries a boundary pair, both of
whose sites lie on the line. -/
theorem line_edge (A : Finset (Fin D → Fin L)) (b : Fin D → Fin L) (i : Fin D)
    (h1 : ∃ k, Function.update b i k ∈ A) (h2 : ∃ k, Function.update b i k ∉ A) :
    ∃ p ∈ bdF A, ∃ k k', p.1 = Function.update b i k ∧ p.2 = Function.update b i k' := by
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨j2, hj2⟩ := h2
  let p : ℕ → Prop := fun k => ∃ h : k < L, Function.update b i (⟨k, h⟩ : Fin L) ∈ A
  have hp : ∀ (k : ℕ) (h : k < L), p k ↔ Function.update b i (⟨k, h⟩ : Fin L) ∈ A :=
    fun k h => ⟨fun ⟨_, m⟩ => m, fun m => ⟨h, m⟩⟩
  have hne : ¬ (p j1.1 ↔ p j2.1) := by
    rw [hp j1.1 j1.2, hp j2.1 j2.2]
    simp [hj1, hj2]
  obtain ⟨k, hk', hk3⟩ : ∃ k, k + 1 < L ∧ ¬ (p k ↔ p (k + 1)) := by
    have := j1.2
    have := j2.2
    rcases le_total j1.1 j2.1 with hle | hle
    · obtain ⟨k, _, hk2, hk3⟩ := Grid.exists_change p hle hne
      exact ⟨k, by omega, hk3⟩
    · obtain ⟨k, _, hk2, hk3⟩ := Grid.exists_change p hle (fun h => hne h.symm)
      exact ⟨k, by omega, hk3⟩
  have hk : k < L := by omega
  rw [hp k hk, hp (k + 1) hk'] at hk3
  have hadj : adjF (Function.update b i (⟨k, hk⟩ : Fin L)) (Function.update b i ⟨k + 1, hk'⟩) :=
    ⟨i, fun j hj => by simp [Function.update_of_ne hj], Or.inl (by simp)⟩
  by_cases hA : Function.update b i (⟨k, hk⟩ : Fin L) ∈ A
  · have hB : Function.update b i (⟨k + 1, hk'⟩ : Fin L) ∉ A := fun hb => hk3 ⟨fun _ => hb, fun _ => hA⟩
    exact ⟨(_, _), mem_filter.2 ⟨mem_univ _, hA, hB, hadj⟩, _, _, rfl, rfl⟩
  · have hB : Function.update b i (⟨k + 1, hk'⟩ : Fin L) ∈ A := by
      by_contra hb
      exact hk3 ⟨fun h => absurd h hA, fun h => absurd h hb⟩
    exact ⟨(_, _), mem_filter.2 ⟨mem_univ _, hB, hA, adjF_symm hadj⟩, _, _, rfl, rfl⟩

/-- A family of pairs whose vertex sets are pairwise disjoint (a matching). -/
def PairDisj {α : Type*} [DecidableEq α] (M : Finset (α × α)) : Prop :=
  ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}

/-- Lines in direction `i` meeting `A`: at most `|M| + |A| / L` for a matching `M ⊆ ∂A` (one boundary edge on each
line that meets `A` and is not contained in `A`; the lines contained in `A` are disjoint). -/
theorem card_proj_le_match (a₀ : Fin L) (A : Finset (Fin D → Fin L)) (i : Fin D) :
    ∃ M ⊆ bdF A, PairDisj M ∧ ((A.image (proj a₀ i)).card : ℝ) ≤ M.card + A.card / L := by
  have hL : 0 < L := a₀.pos
  have : Nonempty (Fin L) := ⟨a₀⟩
  set P := A.image (proj a₀ i) with hPdef
  have hfix : ∀ c ∈ P, Function.update c i a₀ = c := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := mem_image.1 hc
    simp [proj]
  have hline : ∀ c ∈ P, ∃ x ∈ A, Function.update c i (x i) = x := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    exact ⟨x, hx, by simp [proj]⟩
  set F := P.filter fun c => ∀ k, Function.update c i k ∈ A with hFdef
  set Q := P.filter fun c => ¬ ∀ k, Function.update c i k ∈ A with hQdef
  have hsplit : P.card = F.card + Q.card := (card_filter_add_card_filter_not _).symm
  have hQe : ∀ c ∈ Q, ∃ p ∈ bdF A, ∃ k k', p.1 = Function.update c i k ∧ p.2 = Function.update c i k' := by
    intro c hc
    rw [hQdef, mem_filter] at hc
    obtain ⟨hcP, hc2⟩ := hc
    push Not at hc2
    obtain ⟨x, hx, hxc⟩ := hline c hcP
    exact line_edge A c i ⟨x i, by rw [hxc]; exact hx⟩ hc2
  choose! g hgA k1 k2 hg1 hg2 using hQe
  have hback : ∀ c ∈ Q, ∀ v ∈ ({(g c).1, (g c).2} : Finset (Fin D → Fin L)), proj a₀ i v = c := by
    intro c hc v hv
    have hcP : c ∈ P := filter_subset _ _ hc
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hg1 c hc]; simp only [proj, Function.update_idem]; exact hfix c hcP
    · rw [hg2 c hc]; simp only [proj, Function.update_idem]; exact hfix c hcP
  have hinj : Set.InjOn g Q := by
    intro c hc c' hc' he
    have h1 := hback c hc (g c).1 (by simp)
    have h2 := hback c' hc' (g c').1 (by simp)
    rw [← h1, ← h2, he]
  refine ⟨Q.image g, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    exact hgA c hc
  · intro p hp p' hp' hne
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hp'
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne (by rw [← hback c hc v hv, hback c' hc' v hv'])
  · have hF : F.card * L ≤ A.card := by
      have hsub : (F ×ˢ (univ : Finset (Fin L))).image (fun ck => Function.update ck.1 i ck.2) ⊆ A := by
        intro y hy
        obtain ⟨⟨c, k⟩, hck, rfl⟩ := mem_image.1 hy
        rw [mem_product, hFdef, mem_filter] at hck
        exact hck.1.2 k
      have hinjF : Set.InjOn (fun ck : (Fin D → Fin L) × Fin L => Function.update ck.1 i ck.2)
          ((F ×ˢ (univ : Finset (Fin L))) : Finset _) := by
        rintro ⟨c, k⟩ hck ⟨c', k'⟩ hck' he
        simp only [coe_product, Set.mem_prod, mem_coe, hFdef, mem_filter] at hck hck'
        simp only at he
        have hk : k = k' := by
          have := congrFun he i
          simpa using this
        have hc : c = c' := by
          rw [← hfix c hck.1.1, ← hfix c' hck'.1.1]
          have := congrArg (fun z => Function.update z i a₀) he
          simpa using this
        rw [hc, hk]
      have := card_le_card hsub
      rw [card_image_of_injOn hinjF, card_product, card_univ, Fintype.card_fin] at this
      exact this
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hFr : (F.card : ℝ) ≤ A.card / L := by
      rw [le_div_iff₀ hLr]; exact_mod_cast hF
    have e : (P.card : ℝ) = F.card + Q.card := by exact_mod_cast hsplit
    rw [card_image_of_injOn hinj]
    linarith

/-- `r_D = 2^(1/D)`. -/
def rD (D : ℕ) : ℝ := (2 : ℝ) ^ ((D : ℝ)⁻¹)

theorem rD_pow (hD : 1 ≤ D) : rD D ^ D = 2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by omega)

/-- `2^(1/D) ≥ 1 + log 2 / D` (from `e^x ≥ 1 + x`). -/
theorem rD_ge (D : ℕ) : 1 + Real.log 2 / D ≤ rD D := by
  rw [rD, Real.rpow_def_of_pos (by norm_num), div_eq_mul_inv]
  linarith [Real.add_one_le_exp (Real.log 2 * (D : ℝ)⁻¹)]

theorem one_lt_rD (hD : 1 ≤ D) : 1 < rD D := by
  have h0 : 0 < Real.log 2 / D := div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast hD)
  linarith [rD_ge D]

theorem one_sub_rD_inv_pos (hD : 1 ≤ D) : 0 < 1 - (rD D)⁻¹ := by
  have := inv_lt_one_of_one_lt₀ (one_lt_rD hD)
  linarith

/-- `2^(1/D) m^(1/D) ≤ L` when `2 m ≤ L^D`. -/
theorem rD_mul_rpow_le (hD : 1 ≤ D) {m : ℝ} (hm : 0 ≤ m) (h : 2 * m ≤ (L : ℝ) ^ D) :
    rD D * m ^ ((D : ℝ)⁻¹) ≤ L := by
  have hr0 : 0 ≤ rD D := by unfold rD; positivity
  refine (pow_le_pow_iff_left₀ (mul_nonneg hr0 (Real.rpow_nonneg hm _)) (Nat.cast_nonneg L)
    (by omega : D ≠ 0)).1 ?_
  rw [mul_pow, rD_pow hD, Real.rpow_inv_natCast_pow hm (by omega)]
  exact h

/-- Edge isoperimetry with a matching, on `Fin D → Fin L` for `2 |A| ≤ L^D`: a matching `M ⊆ ∂A` (in a single
direction) with `(1 − 2^(−1/D)) |A|^((D−1)/D) ≤ |M|`. -/
theorem iso_match_F (hD : 1 ≤ D) (a₀ : Fin L) (A : Finset (Fin D → Fin L)) (hA : 1 ≤ A.card)
    (hA2 : 2 * A.card ≤ L ^ D) :
    ∃ M ⊆ bdF A, PairDisj M ∧ (1 - (rD D)⁻¹) * ((A.card : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ M.card := by
  have hL : 0 < L := a₀.pos
  choose Mi hMiA hMid hMic using fun i => card_proj_le_match a₀ A i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (univ : Finset (Fin D)) (fun i => (Mi i).card)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨Mi i₀, hMiA i₀, hMid i₀, ?_⟩
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA
  set m : ℝ := (A.card : ℝ) with hmdef
  set Q : ℝ := ((Mi i₀).card : ℝ) with hQdef
  set s : ℝ := m ^ ((D : ℝ)⁻¹) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  have hsD : s ^ D = m := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : 0 ≤ Q := by positivity
  have lw := loomisWhitney' a₀ hD A (card_pos.1 (by omega))
  have hprod : ∏ i, ((A.image (proj a₀ i)).card : ℝ) ≤ (Q + m / L) ^ D := by
    calc ∏ i, ((A.image (proj a₀ i)).card : ℝ) ≤ ∏ _i : Fin D, (Q + m / L) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hMic i).trans ?_)
          have : ((Mi i).card : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hi₀ i (mem_univ _)
          linarith
      _ = (Q + m / L) ^ D := by simp
  have h1 : (s ^ (D - 1)) ^ D ≤ (Q + m / L) ^ D := by
    calc (s ^ (D - 1)) ^ D = (s ^ D) ^ (D - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = m ^ (D - 1) := by rw [hsD]
      _ ≤ _ := lw.trans hprod
  have h2 : s ^ (D - 1) ≤ Q + m / L :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 h1
  have hr1 := one_lt_rD hD
  have hrs : rD D * s ≤ L := rD_mul_rpow_le hD (by linarith) (by rw [hmdef]; exact_mod_cast hA2)
  have hsL : s ≤ (rD D)⁻¹ * L := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  have h3 : m / L ≤ (rD D)⁻¹ * s ^ (D - 1) := by
    rw [div_le_iff₀ hLr, ← hsD]
    have e : s ^ D = s ^ (D - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    calc s ^ (D - 1) * s ≤ s ^ (D - 1) * ((rD D)⁻¹ * L) := mul_le_mul_of_nonneg_left hsL (pow_nonneg hs0 _)
      _ = (rD D)⁻¹ * s ^ (D - 1) * L := by ring
  rw [sub_mul, one_mul]
  linarith

/-- `iso_match_F` for `m = min(|A|, L^D − |A|)`. -/
theorem iso_match_F_min (hD : 1 ≤ D) (a₀ : Fin L) (A : Finset (Fin D → Fin L))
    (hm : 1 ≤ min A.card (L ^ D - A.card)) :
    ∃ M ⊆ bdF A, PairDisj M ∧
      (1 - (rD D)⁻¹) * (((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ M.card := by
  by_cases h : 2 * A.card ≤ L ^ D
  · rw [min_eq_left (by omega)]
    exact iso_match_F hD a₀ A (by omega) h
  · rw [min_eq_right (by omega)]
    have hc : (Aᶜ).card = L ^ D - A.card := by rw [card_compl]; simp
    obtain ⟨M, hMs, hMd, hMc⟩ := iso_match_F hD a₀ Aᶜ (by omega) (by omega)
    rw [hc] at hMc
    refine ⟨M.image Prod.swap, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      have := hMs hq
      simp only [bdF, mem_filter, mem_univ, true_and, mem_compl, not_not, Prod.fst_swap,
        Prod.snd_swap] at this ⊢
      exact ⟨this.2.1, this.1, adjF_symm this.2.2⟩
    · intro p hp p' hp' hne
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hp'
      have := hMd q hq q' hq' (fun h => hne (by rw [h]))
      rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, pair_comm q.2, pair_comm q'.2]
      exact this
    · rw [card_image_of_injective _ Prod.swap_injective]
      exact hMc

/-! ## Transfer to `Fin (L ^ D)` -/

/-- The adjacency of `GridDStatement.lean` is `adjF` on base-`L` digits. -/
theorem gridDAdj_iff (x y : Fin (L ^ D)) :
    gridDAdj L D x y ↔ adjF (finFunctionFinEquiv.symm x) (finFunctionFinEquiv.symm y) := by
  simp only [gridDAdj, adjF, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]

theorem gridDAdj_symm {x y : Fin (L ^ D)} (h : gridDAdj L D x y) : gridDAdj L D y x :=
  (gridDAdj_iff y x).2 (adjF_symm ((gridDAdj_iff x y).1 h))

theorem gridDAdj_ne {x y : Fin (L ^ D)} (h : gridDAdj L D x y) : x ≠ y := by
  rintro rfl
  exact adjF_ne ((gridDAdj_iff x x).1 h) rfl

/-- Boundary pairs `(x, y)`, `x ∈ A`, `y ∉ A`, grid-adjacent, on `Fin (L ^ D)`. -/
def bdGD (L D : ℕ) (A : Finset (Fin (L ^ D))) : Finset (Fin (L ^ D) × Fin (L ^ D)) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ gridDAdj L D p.1 p.2

/-- Edge isoperimetry of the `D`-dimensional grid with a matching: for `m = min(|A|, L^D − |A|) ≥ 1` there is a
matching `M ⊆ ∂A` with `(1 − 2^(−1/D)) m^((D−1)/D) ≤ |M|`. -/
theorem iso_match_gridD (hD : 1 ≤ D) (hL : 1 ≤ L) (A : Finset (Fin (L ^ D)))
    (hm : 1 ≤ min A.card (L ^ D - A.card)) :
    ∃ M ⊆ bdGD L D A, PairDisj M ∧
      (1 - (rD D)⁻¹) * (((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ M.card := by
  obtain ⟨M, hMs, hMd, hMc⟩ := iso_match_F_min hD (⟨0, hL⟩ : Fin L)
    (A.map (finFunctionFinEquiv (m := L) (n := D)).symm.toEmbedding) (by simpa using hm)
  simp only [card_map] at hMc
  have hpair : ∀ a b : Fin D → Fin L, ({finFunctionFinEquiv a, finFunctionFinEquiv b} : Finset (Fin (L ^ D))) =
      ({a, b} : Finset (Fin D → Fin L)).image finFunctionFinEquiv := by
    intro a b; rw [Finset.image_insert, Finset.image_singleton]
  refine ⟨M.image fun p => (finFunctionFinEquiv p.1, finFunctionFinEquiv p.2), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := hMs hq
    simp only [bdF, bdGD, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, gridDAdj_iff,
      Equiv.symm_apply_apply] at this ⊢
    exact this
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hp'
    have := hMd q hq q' hq' (fun h => hne (by rw [h]))
    rw [hpair, hpair, Finset.disjoint_image finFunctionFinEquiv.injective]
    exact this
  · rw [card_image_of_injective]
    · exact hMc
    · intro p q h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2

end StrongDesign.GridD
