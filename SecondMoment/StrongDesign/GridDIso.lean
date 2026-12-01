import StrongDesign.GridDStatement
import StrongDesign.GridDLW
import StrongDesign.GridIso

/-!
# Edge isoperimetry of the `D`-dimensional grid

The proof works on `Fin D → Fin L` (`adjF`, `bdF`) and transfers to the sites `Fin (L ^ D)` of `GridDStatement.lean`
through `finFunctionFinEquiv`, whose inverse sends `x` to its base-`L` digits `x / L ^ i % L`. `bdGD L D A` is the set
of ordered pairs `(x, y)` of grid-adjacent sites with `x ∈ A`, `y ∉ A` (one pair per boundary edge).

## Main results

* `StrongDesign.GridD.card_proj_le`: the number of lines in direction `i` that meet `A` is at most
  `|∂A| + |A| / L` (a line meeting `A` is either contained in `A`, and these lines are disjoint, or carries a boundary
  edge).
* `StrongDesign.GridD.iso_F`: for `1 ≤ D`, `1 ≤ |A|`, `2 |A| ≤ L^D`, `|A|^((D−1)/D) ≤ 2 D |∂A|`, from the discrete
  Loomis–Whitney inequality `|A|^(D−1) ≤ ∏_i |π_i A| ≤ (|∂A| + |A|/L)^D` and Bernoulli's inequality
  `(1 − 1/(2D))^D ≥ 1/2`.
* `StrongDesign.GridD.gridDAdj_iff`: the adjacency of `GridDStatement.lean` is `adjF` on digits.
* `StrongDesign.GridD.iso_gridD`: for `m = min(|A|, L^D − |A|) ≥ 1`, `m^((D−1)/D) ≤ 2 D |bdGD L D A|`.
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

/-- A line in direction `i` that meets `A` and is not contained in `A` carries a boundary pair. -/
theorem line_edge (A : Finset (Fin D → Fin L)) (b : Fin D → Fin L) (i : Fin D)
    (h1 : ∃ k, Function.update b i k ∈ A) (h2 : ∃ k, Function.update b i k ∉ A) :
    ∃ p ∈ bdF A, ∃ k, p.1 = Function.update b i k := by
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
    exact ⟨(_, _), mem_filter.2 ⟨mem_univ _, hA, hB, hadj⟩, _, rfl⟩
  · have hB : Function.update b i (⟨k + 1, hk'⟩ : Fin L) ∈ A := by
      by_contra hb
      exact hk3 ⟨fun h => absurd h hA, fun h => absurd h hb⟩
    exact ⟨(_, _), mem_filter.2 ⟨mem_univ _, hB, hA, adjF_symm hadj⟩, _, rfl⟩

/-- Lines in direction `i` meeting `A`: at most `|∂A| + |A| / L`. -/
theorem card_proj_le (a₀ : Fin L) (A : Finset (Fin D → Fin L)) (i : Fin D) :
    ((A.image (proj a₀ i)).card : ℝ) ≤ (bdF A).card + A.card / L := by
  have hL : 0 < L := a₀.pos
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
  have hQ : Q.card ≤ (bdF A).card := by
    refine card_le_card_of_surjOn (fun p => proj a₀ i p.1) ?_
    intro c hc
    rw [mem_coe, hQdef, mem_filter] at hc
    obtain ⟨hcP, hc2⟩ := hc
    push Not at hc2
    obtain ⟨x, hx, hxc⟩ := hline c hcP
    obtain ⟨p, hp, k, hpk⟩ := line_edge A c i ⟨x i, by rw [hxc]; exact hx⟩ hc2
    refine ⟨p, hp, ?_⟩
    simp only [proj, hpk, Function.update_idem]
    exact hfix c hcP
  have hF : F.card * L ≤ A.card := by
    have hsub : (F ×ˢ (univ : Finset (Fin L))).image (fun ck => Function.update ck.1 i ck.2) ⊆ A := by
      intro y hy
      obtain ⟨⟨c, k⟩, hck, rfl⟩ := mem_image.1 hy
      rw [mem_product, hFdef, mem_filter] at hck
      exact hck.1.2 k
    have hinj : Set.InjOn (fun ck : (Fin D → Fin L) × Fin L => Function.update ck.1 i ck.2)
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
    rw [card_image_of_injOn hinj, card_product, card_univ, Fintype.card_fin] at this
    exact this
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hFr : (F.card : ℝ) ≤ A.card / L := by
    rw [le_div_iff₀ hLr]; exact_mod_cast hF
  have e : (P.card : ℝ) = F.card + Q.card := by exact_mod_cast hsplit
  have hQr : (Q.card : ℝ) ≤ (bdF A).card := by exact_mod_cast hQ
  linarith

/-- Edge isoperimetry on `Fin D → Fin L` for `2 |A| ≤ L^D`: `|A|^((D−1)/D) ≤ 2 D |∂A|`. -/
theorem iso_F (hD : 1 ≤ D) (a₀ : Fin L) (A : Finset (Fin D → Fin L)) (hA : 1 ≤ A.card)
    (hA2 : 2 * A.card ≤ L ^ D) :
    ((A.card : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ 2 * D * (bdF A).card := by
  have hL : 0 < L := a₀.pos
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA
  set m : ℝ := (A.card : ℝ) with hmdef
  set P : ℝ := ((bdF A).card : ℝ) with hPdef
  set s : ℝ := m ^ ((D : ℝ)⁻¹) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  have hsD : s ^ D = m := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hm2 : 2 * m ≤ (L : ℝ) ^ D := by rw [hmdef]; exact_mod_cast hA2
  have hP0 : 0 ≤ P := by positivity
  have lw := loomisWhitney' a₀ hD A (card_pos.1 (by omega))
  have hprod : ∏ i, ((A.image (proj a₀ i)).card : ℝ) ≤ (P + m / L) ^ D := by
    calc ∏ i, ((A.image (proj a₀ i)).card : ℝ) ≤ ∏ _i : Fin D, (P + m / L) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => card_proj_le a₀ A i)
      _ = (P + m / L) ^ D := by simp
  have h1 : (s ^ (D - 1)) ^ D ≤ (P + m / L) ^ D := by
    calc (s ^ (D - 1)) ^ D = (s ^ D) ^ (D - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = m ^ (D - 1) := by rw [hsD]
      _ ≤ _ := lw.trans hprod
  have h2 : s ^ (D - 1) ≤ P + m / L :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 h1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set c : ℝ := 1 - 1 / (2 * D) with hcdef
  have hhalf : 1 / (2 * (D : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hc0 : 0 ≤ c := by linarith
  have hbern : (1 : ℝ) / 2 ≤ c ^ D := by
    have hb := one_add_mul_le_pow (a := -(1 / (2 * (D : ℝ)))) (by linarith) D
    have e1 : (1 : ℝ) + D * (-(1 / (2 * D))) = 1 / 2 := by field_simp; ring
    have e2 : (1 : ℝ) + -(1 / (2 * D)) = c := by rw [hcdef]; ring
    rw [e1, e2] at hb
    exact hb
  have hsc : s ≤ c * L := by
    by_contra hcon
    push Not at hcon
    have h5 : (c * L) ^ D < s ^ D := pow_lt_pow_left₀ hcon (by positivity) (by omega)
    rw [mul_pow, hsD] at h5
    have h6 : (L : ℝ) ^ D / 2 ≤ c ^ D * (L : ℝ) ^ D := by
      have : (0 : ℝ) ≤ (L : ℝ) ^ D := by positivity
      nlinarith
    linarith
  have h3 : m / L ≤ c * s ^ (D - 1) := by
    rw [div_le_iff₀ hLr, ← hsD]
    have e : s ^ D = s ^ (D - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    calc s ^ (D - 1) * s ≤ s ^ (D - 1) * (c * L) := mul_le_mul_of_nonneg_left hsc (pow_nonneg hs0 _)
      _ = c * s ^ (D - 1) * L := by ring
  set t : ℝ := s ^ (D - 1) with htdef
  have e5 : t - c * t = t / (2 * D) := by rw [hcdef]; ring
  have e4 : t = 2 * D * (t - c * t) := by
    rw [e5, mul_div_cancel₀ t (by positivity : (2 * (D : ℝ)) ≠ 0)]
  have h7 : t - c * t ≤ P := by linarith
  calc t = 2 * D * (t - c * t) := e4
    _ ≤ 2 * D * P := mul_le_mul_of_nonneg_left h7 (by positivity)

theorem card_bdF_compl (A : Finset (Fin D → Fin L)) : (bdF Aᶜ).card = (bdF A).card := by
  refine card_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [bdF, coe_filter, mem_univ, true_and, mem_compl, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨not_not.1 hp.2.1, hp.1, adjF_symm hp.2.2⟩
  · intro p hp
    simp only [bdF, coe_filter, mem_univ, true_and, mem_compl, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hp.2.1, not_not.2 hp.1, adjF_symm hp.2.2⟩
  · intro p _; simp
  · intro p _; simp

/-- Edge isoperimetry on `Fin D → Fin L`: `min(|A|, L^D − |A|)^((D−1)/D) ≤ 2 D |∂A|`. -/
theorem iso_F_min (hD : 1 ≤ D) (a₀ : Fin L) (A : Finset (Fin D → Fin L))
    (hm : 1 ≤ min A.card (L ^ D - A.card)) :
    (((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ 2 * D * (bdF A).card := by
  by_cases h : 2 * A.card ≤ L ^ D
  · rw [min_eq_left (by omega)]
    exact iso_F hD a₀ A (by omega) h
  · rw [min_eq_right (by omega)]
    have hc : (Aᶜ).card = L ^ D - A.card := by rw [card_compl]; simp
    have := iso_F hD a₀ Aᶜ (by omega) (by omega)
    rw [hc, card_bdF_compl] at this
    exact this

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

theorem card_bdGD (A : Finset (Fin (L ^ D))) :
    (bdGD L D A).card = (bdF (A.map (finFunctionFinEquiv (m := L) (n := D)).symm.toEmbedding)).card := by
  refine card_nbij' (fun p => (finFunctionFinEquiv.symm p.1, finFunctionFinEquiv.symm p.2))
    (fun p => (finFunctionFinEquiv p.1, finFunctionFinEquiv p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [bdGD, bdF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_map_equiv, Equiv.symm_symm,
      Equiv.apply_symm_apply, ← gridDAdj_iff] at hp ⊢
    exact hp
  · intro p hp
    simp only [bdGD, bdF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_map_equiv, Equiv.symm_symm,
      gridDAdj_iff, Equiv.symm_apply_apply] at hp ⊢
    exact hp
  · intro p _; exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  · intro p _; exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

/-- Edge isoperimetry of the `D`-dimensional grid: `min(|A|, L^D − |A|)^((D−1)/D) ≤ 2 D |∂A|`. -/
theorem iso_gridD (hD : 1 ≤ D) (hL : 1 ≤ L) (A : Finset (Fin (L ^ D)))
    (hm : 1 ≤ min A.card (L ^ D - A.card)) :
    (((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ 2 * D * (bdGD L D A).card := by
  rw [card_bdGD]
  have := iso_F_min hD (⟨0, hL⟩ : Fin L) (A.map (finFunctionFinEquiv (m := L) (n := D)).symm.toEmbedding)
    (by simpa using hm)
  simpa using this

end StrongDesign.GridD
