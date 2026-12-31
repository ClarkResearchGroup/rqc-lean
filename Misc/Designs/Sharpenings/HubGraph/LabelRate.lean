import Misc.Designs.Sharpenings.HubGraph.PolicyTools
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRate

/-!
# The same direction: the rate of the label chain

**`labelRough : LabelRough`**: the proof of `RoughRate` for the laws of `GoodWeight`.

## Proof

`exists_expansion`: a random edge leaves a set of `a ≤ N/2` sites with probability of order `a/N`, because the graph of the
blocks is connected. A part of the partition with less than `b` sites is joined to a large part at the sharp rate, because few
sites are in small parts. A part with at least `b` sites, except the largest one, is left at a rate that exceeds what the
potential needs, if `b` is large. This gives `exists_wMean_fac_le`. The three phases of the circuit are those of `roughRate`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

open private nonempty_edge gate_step rho_pow_le steps_ge from Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRate

variable {n N m : ℕ}

/-! ## Sums over the edges between two sets of sites -/

/-- The indicator of the sites of `A`. -/
private def siteInd (A : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ A then 1 else 0

private theorem siteInd_mem {A : Finset (Fin n)} {x : Fin n} (h : x ∈ A) : siteInd A x = 1 := ite_eq_left h

private theorem siteInd_not_mem {A : Finset (Fin n)} {x : Fin n} (h : x ∉ A) : siteInd A x = 0 := ite_eq_right h

private theorem siteInd_nonneg (A : Finset (Fin n)) (x : Fin n) : 0 ≤ siteInd A x := by
  unfold siteInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem sum_siteInd (A : Finset (Fin n)) : ∑ x, siteInd A x = A.card := by
  unfold siteInd
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

private theorem sum_sites_rect (v : ℝ) (A B : Finset (Fin n)) :
    ∑ i, ∑ j, v * (siteInd A i * siteInd B j) = v * ((A.card : ℝ) * B.card) := by
  have h : ∀ i, ∑ j, v * (siteInd A i * siteInd B j) = v * B.card * siteInd A i := by
    intro i
    rw [← sum_siteInd B, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i _ => h i, ← mul_sum, sum_siteInd]
  ring

private theorem sum_edge_le_sum {F : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ F i j) :
    ∑ e : Edge n, F e.1.1 e.1.2 ≤ ∑ i, ∑ j, F i j := by
  have h1 : ∑ e : Edge n, F e.1.1 e.1.2 = ∑ i, ∑ j, if i = j then 0 else F i j := by
    rw [← StrongDesign.sum_edge (fun i j => if i = j then 0 else F i j) fun i => ite_eq_left (rfl : i = i)]
    exact sum_congr rfl fun e _ => (ite_eq_right e.2).symm
  rw [h1]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs
  · exact h i j
  · exact le_rfl

/-- The edges from `A` to `B` have at most the probability `v |A| |B|`, if every edge has at most the probability `v`. -/
private theorem sum_rect_le {w : Edge n → ℝ} {v : ℝ} (hv : 0 ≤ v) (h : ∀ e, w e ≤ v) (A B : Finset (Fin n)) :
    ∑ e : Edge n, w e * (siteInd A e.1.1 * siteInd B e.1.2) ≤ v * ((A.card : ℝ) * B.card) := by
  have hp : ∀ i j, 0 ≤ siteInd A i * siteInd B j := fun i j =>
    mul_nonneg (siteInd_nonneg A i) (siteInd_nonneg B j)
  rw [← sum_sites_rect]
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h e) (hp e.1.1 e.1.2)).trans ?_
  exact sum_edge_le_sum (F := fun i j => v * (siteInd A i * siteInd B j)) fun i j => mul_nonneg hv (hp i j)

/-- A function with values at least `v` on the edges from `A` to `B` has at least the sum `v |A| |B|`. -/
private theorem rect_le_sum {v : ℝ} {A B : Finset (Fin n)} (hAB : ∀ i ∈ A, i ∉ B) {G : Edge n → ℝ}
    (hG : ∀ e, v * (siteInd A e.1.1 * siteInd B e.1.2) ≤ G e) : v * ((A.card : ℝ) * B.card) ≤ ∑ e, G e := by
  have hz : ∀ i, v * (siteInd A i * siteInd B i) = 0 := by
    intro i
    by_cases hi : i ∈ A
    · rw [siteInd_not_mem (hAB i hi), mul_zero, mul_zero]
    · rw [siteInd_not_mem hi, zero_mul, mul_zero]
  rw [← sum_sites_rect, ← StrongDesign.sum_edge (fun i j => v * (siteInd A i * siteInd B j)) hz]
  exact sum_le_sum fun e _ => hG e

/-- The sum of the hitting probabilities of the sites of `A`, edge by edge. -/
private theorem sum_siteRate_ends (w : Edge n → ℝ) (A : Finset (Fin n)) :
    ∑ x ∈ A, siteRate w x = ∑ e : Edge n, w e * (siteInd A e.1.1 + siteInd A e.1.2) := by
  unfold siteRate
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h : ∀ x : Fin n, (if Ends x e then w e else 0) =
      (if e.1.1 = x then w e else 0) + if e.1.2 = x then w e else 0 := by
    intro x
    have he : ¬ e.1.1 = e.1.2 := e.2
    by_cases h1 : e.1.1 = x
    · have h2 : ¬ e.1.2 = x := fun h2 => he (h1.trans h2.symm)
      have h3 : Ends x e := Or.inl h1
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, add_zero]
    · by_cases h2 : e.1.2 = x
      · have h3 : Ends x e := Or.inr h2
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, zero_add]
      · have h3 : ¬ Ends x e := fun h3 => h3.elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
  have h4 : ∀ y : Fin n, (if y ∈ A then w e else 0) = w e * siteInd A y := by
    intro y
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy, siteInd_mem hy, mul_one]
    · rw [ite_eq_right hy, siteInd_not_mem hy, mul_zero]
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_ite_eq, sum_ite_eq, h4, h4, mul_add]

/-! ## Expansion -/

private theorem mem_cell_iff {blk : Fin N → Fin m} {b : Fin m} {x : Fin N} : x ∈ cell blk b ↔ blk x = b := by
  simp [cell]

/-- The number of sites of `D` is the sum over the blocks. -/
private theorem card_eq_sum_cells (blk : Fin N → Fin m) (D : Finset (Fin N)) :
    D.card = ∑ b, (D ∩ cell blk b).card := by
  rw [card_eq_sum_card_fiberwise (f := blk) (s := D) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => congrArg card ?_
  ext x
  rw [mem_filter, mem_inter, mem_cell_iff]

open Classical in
/-- **An edge class that leaves `A`.** There are two blocks, joined by edges of positive probability, such that the first
one contains a fixed fraction of `A`, and `A` contains at most half of the second one. -/
private theorem exists_edge_class {c C : ℝ} (hc : 0 < c) {blk : Fin N → Fin m} {w : Edge N → ℝ} (hN : 1 ≤ N)
    (hw : GoodWeight c C (1 / 4) 0 blk w) {A : Finset (Fin N)} (hA : 2 * A.card ≤ N) :
    ∃ e₀ : Edge N, w e₀ ≠ 0 ∧ min (c / 2) (1 / ((m : ℝ) + 1)) * A.card ≤ ((A ∩ cell blk (blk e₀.1.1)).card : ℝ) ∧
      ((cell blk (blk e₀.1.2)).card : ℝ) ≤ 2 * ((cell blk (blk e₀.1.2) \ A).card : ℝ) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (c / 2) (1 / ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min (half_pos hc) (one_div_pos.2 hm)
  have hc₂1 : c₂ ≤ c / 2 := by
    rw [hc₂]
    exact min_le_left _ _
  have hc₂2 : c₂ * ((m : ℝ) + 1) ≤ 1 := by
    rw [← le_div_iff₀ hm, hc₂]
    exact min_le_right _ _
  rw [← hc₂]
  -- the blocks of which `A` contains more than half
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin m), ∀ b, b ∈ F ↔ (cell blk b).card < 2 * (A ∩ cell blk b).card :=
    ⟨univ.filter fun b => (cell blk b).card < 2 * (A ∩ cell blk b).card, fun b => by simp⟩
  have hnot : ∀ b, b ∉ F → ((cell blk b).card : ℝ) ≤ 2 * ((cell blk b \ A).card : ℝ) := by
    intro b hb
    have h1 : ¬ (cell blk b).card < 2 * (A ∩ cell blk b).card := fun h => hb ((hF b).2 h)
    have h2 := card_sdiff_add_card_inter (cell blk b) A
    rw [inter_comm] at h2
    have h3 : (cell blk b).card ≤ 2 * (cell blk b \ A).card := by omega
    exact_mod_cast h3
  by_cases hne : F.Nonempty
  · have hFu : F ≠ univ := by
      intro h
      obtain ⟨b₀, -⟩ := hne
      have h1 : ∑ b, (cell blk b).card < ∑ b, 2 * (A ∩ cell blk b).card :=
        sum_lt_sum_of_nonempty ⟨b₀, mem_univ b₀⟩ fun b _ => (hF b).1 (by rw [h]; exact mem_univ b)
      have h2 := card_eq_sum_cells blk (univ : Finset (Fin N))
      simp only [univ_inter, card_univ, Fintype.card_fin] at h2
      rw [← h2, ← mul_sum, ← card_eq_sum_cells] at h1
      omega
    obtain ⟨e₀, h1, h2, h3⟩ := hw.conn F hne hFu
    refine ⟨e₀, h3, ?_, hnot _ h2⟩
    have h4 : ((cell blk (blk e₀.1.1)).card : ℝ) < 2 * ((A ∩ cell blk (blk e₀.1.1)).card : ℝ) := by
      exact_mod_cast (hF _).1 h1
    have h5 := hw.card_ge (blk e₀.1.1)
    have h6 : (A.card : ℝ) ≤ N := by exact_mod_cast (by omega : A.card ≤ N)
    have h7 := mul_le_mul_of_nonneg_right hc₂1 (Nat.cast_nonneg (α := ℝ) A.card)
    have h8 := mul_le_mul_of_nonneg_left h6 (half_pos hc).le
    linarith only [h4, h5, h7, h8]
  · have hall : ∀ b, b ∉ F := fun b hb => hne ⟨b, hb⟩
    have : Nonempty (Fin m) := ⟨blk ⟨0, by omega⟩⟩
    obtain ⟨b, hb⟩ := Finite.exists_max fun b : Fin m => (A ∩ cell blk b).card
    have hAb : A.card ≤ m * (A ∩ cell blk b).card := by
      have h1 : ∑ b', (A ∩ cell blk b').card ≤ ∑ _b' : Fin m, (A ∩ cell blk b).card := sum_le_sum fun b' _ => hb b'
      rw [← card_eq_sum_cells, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact h1
    obtain ⟨e₀, he, he0⟩ : ∃ e₀ : Edge N, blk e₀.1.1 = b ∧ w e₀ ≠ 0 := by
      by_cases hbu : ({b} : Finset (Fin m)) = univ
      · by_contra hcon
        have h1 : ∀ e, w e = 0 := by
          intro e
          by_contra he
          have h2 : blk e.1.1 ∈ ({b} : Finset (Fin m)) := by
            rw [hbu]
            exact mem_univ _
          exact hcon ⟨e, mem_singleton.1 h2, he⟩
        have h2 := hw.sum_one
        rw [sum_eq_zero fun e _ => h1 e] at h2
        exact zero_ne_one h2
      · obtain ⟨e, h1, -, h3⟩ := hw.conn {b} (singleton_nonempty b) hbu
        exact ⟨e, mem_singleton.1 h1, h3⟩
    refine ⟨e₀, he0, ?_, hnot _ (hall _)⟩
    rw [he]
    have hAb' : (A.card : ℝ) ≤ m * ((A ∩ cell blk b).card : ℝ) := by exact_mod_cast hAb
    have h0 : (0 : ℝ) ≤ ((A ∩ cell blk b).card : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hAb' hc₂0.le
    have h2 := mul_le_mul_of_nonneg_right hc₂2 h0
    have h3 := mul_nonneg hc₂0.le h0
    linarith only [h1, h2, h3]

open Classical in
/-- **Expansion.** A set of at most half of the sites is left by the random edge with probability at least `c₁ |A|/N`. -/
theorem exists_expansion (m : ℕ) {c C : ℝ} (hc : 0 < c) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (N : ℕ) (blk : Fin N → Fin m)
    (w : Edge N → ℝ), 1 ≤ N → GoodWeight c C (1 / 4) 0 blk w → ∀ A : Finset (Fin N), 2 * A.card ≤ N →
      c₁ * A.card / N ≤ ∑ e : Edge N, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (c / 2) (1 / ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min (half_pos hc) (one_div_pos.2 hm)
  refine ⟨c₂ * c ^ 2 / 2, by positivity, fun N blk w hN hw A hA => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨e₀, he0, hX, hY⟩ := exists_edge_class hc hN hw hA
  rw [← hc₂] at hX
  have hv := (hw.ge e₀).resolve_left he0
  have hY' : c * N / 2 ≤ ((cell blk (blk e₀.1.2) \ A).card : ℝ) := by
    linarith only [hw.card_ge (blk e₀.1.2), hY]
  have h2 : c / (N : ℝ) ^ 2 * (((A ∩ cell blk (blk e₀.1.1)).card : ℝ) * (cell blk (blk e₀.1.2) \ A).card) ≤
      ∑ e : Edge N, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
    refine rect_le_sum (fun i hi h => (mem_sdiff.1 h).2 (mem_inter.1 hi).1) fun e => ?_
    have h0 : 0 ≤ if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
      split_ifs
      · exact le_rfl
      · exact hw.nonneg e
    by_cases hx : e.1.1 ∈ A ∩ cell blk (blk e₀.1.1)
    · by_cases hy : e.1.2 ∈ cell blk (blk e₀.1.2) \ A
      · obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
        obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
        have hne : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => hy2 (h.1 hx1)
        rw [siteInd_mem hx, siteInd_mem hy, ite_eq_right hne, mul_one, mul_one,
          hw.blocks e e₀ (mem_cell_iff.1 hx2) (mem_cell_iff.1 hy1)]
        exact hv
      · rw [siteInd_not_mem hy, mul_zero, mul_zero]
        exact h0
    · rw [siteInd_not_mem hx, zero_mul, mul_zero]
      exact h0
  refine le_trans ?_ h2
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h3 : c₂ * A.card * (c * N / 2) ≤ ((A ∩ cell blk (blk e₀.1.1)).card : ℝ) * (cell blk (blk e₀.1.2) \ A).card :=
    mul_le_mul hX hY' (by positivity) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c / (N : ℝ) ^ 2)
  refine le_trans (le_of_eq ?_) h4
  have hi : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
  linear_combination -(c₂ * c ^ 2 / 2 * A.card * (N : ℝ)⁻¹) * hi

/-! ## The sum over the edges between different parts -/

open Classical in
/-- **Every part gets its share.** `a k` is the size of the part `k` of `X`. A gate between a part `k` and a part of size at
least `b` contributes at most `-(κ'/2) x k/a k - θ δ`, and no gate contributes a positive number. Every site is hit with
probability at least `r`, at most `s` sites are in parts smaller than `b`, and a part other than `g` is left with probability at
least `γ a k`. Then every part except `g` gets the share `-K x k`. -/
private theorem sum_share_le {w : Edge n → ℝ} {v : ℝ} (hw0 : ∀ e, 0 ≤ w e) (hv0 : 0 ≤ v) (hv : ∀ e, w e ≤ v) (X : SLab n)
    {x : Fin n → ℝ} {ρ : Fin n → Fin n → ℝ} {θ δ κ' B γ r s K : ℝ} {b : ℕ} {g : Fin n} (hκ' : 0 ≤ κ') (hθ : 0 ≤ θ)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hx0 : ∀ k, 0 ≤ x k) (hxz : ∀ k, (X.fib k).card = 0 → x k = 0)
    (hxu : ∀ k, x k ≤ θ * B) (hs : ∀ k l, ρ k l = ρ l k)
    (h1 : ∀ k l, 1 ≤ (X.fib k).card → b ≤ (X.fib l).card → ρ k l ≤ -(κ' / 2 * (x k / (X.fib k).card) + θ * δ))
    (h2 : ∀ k l, 1 ≤ (X.fib k).card → 1 ≤ (X.fib l).card → ρ k l ≤ 0) (hrate : ∀ y, r ≤ siteRate w y)
    (hexp : ∀ k, k ≠ g → γ * (X.fib k).card ≤
      ∑ e : Edge n, if (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k) then 0 else w e)
    (hsm : ((univ.filter fun y => (X.fib (X.l y)).card < b).card : ℝ) ≤ s) (c1 : K ≤ κ' / 2 * (r - 2 * (v * s)))
    (c2 : K * (θ * B) ≤ θ * δ / 2 * (γ * b)) :
    ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else ρ (X.l e.1.1) (X.l e.1.2)) ≤
      -(K * ∑ k ∈ univ.erase g, x k) := by
  have hθδ : 0 ≤ θ * δ := mul_nonneg hθ hδ
  have hxa : ∀ k, 0 ≤ κ' / 2 * (x k / (X.fib k).card) := fun k =>
    mul_nonneg (div_nonneg hκ' zero_le_two) (div_nonneg (hx0 k) (Nat.cast_nonneg _))
  -- the share of `k` in the contribution of an edge between the parts `k` and `l`
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → ℝ, ∀ k l, f k l = if b ≤ (X.fib k).card then θ * δ / 2 else
      if b ≤ (X.fib l).card then κ' / 2 * (x k / (X.fib k).card) else 0 := ⟨_, fun _ _ => rfl⟩
  have hf0 : ∀ k l, 0 ≤ f k l := by
    intro k l
    rw [hf]
    split_ifs
    · exact div_nonneg hθδ zero_le_two
    · exact hxa k
    · exact le_rfl
  have hρ : ∀ k l, 1 ≤ (X.fib k).card → 1 ≤ (X.fib l).card → ρ k l ≤ -(f k l + f l k) := by
    intro k l hk hl
    rw [hf, hf]
    by_cases hkb : b ≤ (X.fib k).card
    · by_cases hlb : b ≤ (X.fib l).card
      · simp only [hkb, hlb, ite_true]
        linarith only [h1 k l hk hlb, hxa k]
      · simp only [hkb, hlb, ite_true, ite_false]
        rw [hs k l]
        linarith only [h1 l k hl hkb, hθδ]
    · by_cases hlb : b ≤ (X.fib l).card
      · simp only [hkb, hlb, ite_true, ite_false]
        linarith only [h1 k l hk hlb, hθδ]
      · simp only [hkb, hlb, ite_false]
        linarith only [h2 k l hk hl]
  -- the share of `k` in the contribution of the edge `e`
  obtain ⟨D, hD⟩ : ∃ D : Edge n → Fin n → ℝ, ∀ e k, D e k = if X.l e.1.1 = X.l e.1.2 then 0 else
      (if X.l e.1.1 = k then f k (X.l e.1.2) else 0) + if X.l e.1.2 = k then f k (X.l e.1.1) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hD0 : ∀ e k, 0 ≤ D e k := by
    intro e k
    have h3 : ∀ (l l' : Fin n) (y : ℝ), 0 ≤ y → 0 ≤ if l = l' then y else 0 := by
      intro l l' y hy
      split_ifs
      · exact hy
      · exact le_rfl
    rw [hD]
    by_cases h : X.l e.1.1 = X.l e.1.2
    · exact (ite_eq_left h).ge
    · rw [ite_eq_right h]
      exact add_nonneg (h3 _ _ _ (hf0 _ _)) (h3 _ _ _ (hf0 _ _))
  have hDsum : ∀ e, ∑ k, D e k = if X.l e.1.1 = X.l e.1.2 then 0 else
      f (X.l e.1.1) (X.l e.1.2) + f (X.l e.1.2) (X.l e.1.1) := by
    intro e
    rw [sum_congr rfl fun k _ => hD e k]
    by_cases h : X.l e.1.1 = X.l e.1.2
    · rw [ite_eq_left h]
      exact sum_eq_zero fun k _ => ite_eq_left h
    · rw [ite_eq_right h]
      refine (sum_congr rfl fun k _ => ite_eq_right h).trans ?_
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  have hfib : ∀ y, 1 ≤ (X.fib (X.l y)).card := fun y => card_pos.2 ⟨y, SLab.mem_fib.2 rfl⟩
  have htotal : ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else ρ (X.l e.1.1) (X.l e.1.2)) ≤
      -∑ k, ∑ e, w e * D e k := by
    have t1 : ∀ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else ρ (X.l e.1.1) (X.l e.1.2)) ≤
        -∑ k, w e * D e k := by
      intro e
      rw [← mul_sum, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 e)
      rw [hDsum]
      by_cases h : X.l e.1.1 = X.l e.1.2
      · rw [ite_eq_left h, ite_eq_left h, neg_zero]
      · rw [ite_eq_right h, ite_eq_right h]
        exact hρ _ _ (hfib _) (hfib _)
    refine (sum_le_sum fun e _ => t1 e).trans (le_of_eq ?_)
    rw [sum_neg_distrib, sum_comm]
  have hrow : ∀ k, (if k = g then 0 else K * x k) ≤ ∑ e, w e * D e k := by
    intro k
    have hS0 : 0 ≤ ∑ e, w e * D e k := sum_nonneg fun e _ => mul_nonneg (hw0 e) (hD0 e k)
    by_cases hkg : k = g
    · rw [ite_eq_left hkg]
      exact hS0
    rw [ite_eq_right hkg]
    by_cases hkb : b ≤ (X.fib k).card
    · -- a large part
      have t1 : ∀ e, θ * δ / 2 * (if (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k) then 0 else w e) ≤ w e * D e k := by
        intro e
        have hfk : ∀ l, f k l = θ * δ / 2 := fun l => (hf k l).trans (ite_eq_left hkb)
        by_cases e1 : X.l e.1.1 = k
        · by_cases e2 : X.l e.1.2 = k
          · have hiff : e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k :=
              ⟨fun _ => SLab.mem_fib.2 e2, fun _ => SLab.mem_fib.2 e1⟩
            rw [ite_eq_left hiff, mul_zero]
            exact mul_nonneg (hw0 e) (hD0 e k)
          · have hiff : ¬ (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k) := fun h => e2 (SLab.mem_fib.1 (h.1 (SLab.mem_fib.2 e1)))
            have hne : ¬ X.l e.1.1 = X.l e.1.2 := fun h => e2 (h.symm.trans e1)
            rw [ite_eq_right hiff, hD, ite_eq_right hne, ite_eq_left e1, ite_eq_right e2, hfk]
            linarith only
        · by_cases e2 : X.l e.1.2 = k
          · have hiff : ¬ (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k) := fun h => e1 (SLab.mem_fib.1 (h.2 (SLab.mem_fib.2 e2)))
            have hne : ¬ X.l e.1.1 = X.l e.1.2 := fun h => e1 (h.trans e2)
            rw [ite_eq_right hiff, hD, ite_eq_right hne, ite_eq_right e1, ite_eq_left e2, hfk]
            linarith only
          · have hiff : e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k :=
              ⟨fun h => absurd (SLab.mem_fib.1 h) e1, fun h => absurd (SLab.mem_fib.1 h) e2⟩
            rw [ite_eq_left hiff, mul_zero]
            exact mul_nonneg (hw0 e) (hD0 e k)
      have t2 := sum_le_sum fun e (_ : e ∈ (univ : Finset (Edge n))) => t1 e
      rw [← mul_sum] at t2
      have hθδ2 : 0 ≤ θ * δ / 2 := div_nonneg hθδ zero_le_two
      have t3 := mul_le_mul_of_nonneg_left (hexp k hkg) hθδ2
      have hbk : (b : ℝ) ≤ (X.fib k).card := by exact_mod_cast hkb
      have t4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbk hγ) hθδ2
      have t5 := mul_le_mul_of_nonneg_left (hxu k) hK
      linarith only [t2, t3, t4, t5, c2]
    · -- a small part
      rcases Nat.eq_zero_or_pos (X.fib k).card with hk | hk
      · rw [hxz k hk, mul_zero]
        exact hS0
      have hk' : (0 : ℝ) < (X.fib k).card := by exact_mod_cast hk
      obtain ⟨A, hA⟩ : ∃ A, A = κ' / 2 * (x k / (X.fib k).card) := ⟨_, rfl⟩
      have hA0 : 0 ≤ A := by
        rw [hA]
        exact hxa k
      have hAk : A * (X.fib k).card = κ' / 2 * x k := by
        rw [hA, mul_assoc, div_mul_cancel₀ _ hk'.ne']
      obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin n), Z = univ.filter fun y => (X.fib (X.l y)).card < b := ⟨_, rfl⟩
      have hZmem : ∀ y, y ∈ Z ↔ (X.fib (X.l y)).card < b := fun y => by
        rw [hZ, mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ y, h⟩⟩
      rw [← hZ] at hsm
      have hfk : ∀ y, y ∉ Z → f k (X.l y) = A := by
        intro y hy
        have hyb : b ≤ (X.fib (X.l y)).card := not_lt.1 fun h => hy ((hZmem y).2 h)
        rw [hf, ite_eq_right hkb, ite_eq_left hyb, hA]
      have t1 : ∀ e, A * ((siteInd (X.fib k) e.1.1 + siteInd (X.fib k) e.1.2) -
          (siteInd (X.fib k) e.1.1 * siteInd Z e.1.2 + siteInd Z e.1.1 * siteInd (X.fib k) e.1.2)) ≤ D e k := by
        intro e
        by_cases e1 : X.l e.1.1 = k
        · by_cases e2 : X.l e.1.2 = k
          · have z1 : e.1.1 ∈ Z := (hZmem _).2 (by rw [e1]; exact not_le.1 hkb)
            have z2 : e.1.2 ∈ Z := (hZmem _).2 (by rw [e2]; exact not_le.1 hkb)
            rw [siteInd_mem (SLab.mem_fib.2 e1), siteInd_mem (SLab.mem_fib.2 e2), siteInd_mem z1, siteInd_mem z2]
            linarith only [hD0 e k]
          · have hn2 : e.1.2 ∉ X.fib k := fun h => e2 (SLab.mem_fib.1 h)
            by_cases z2 : e.1.2 ∈ Z
            · rw [siteInd_mem (SLab.mem_fib.2 e1), siteInd_not_mem hn2, siteInd_mem z2]
              linarith only [hD0 e k]
            · have hne : ¬ X.l e.1.1 = X.l e.1.2 := fun h => e2 (h.symm.trans e1)
              rw [siteInd_mem (SLab.mem_fib.2 e1), siteInd_not_mem hn2, siteInd_not_mem z2, hD, ite_eq_right hne,
                ite_eq_left e1, ite_eq_right e2, hfk _ z2]
              linarith only
        · have hn1 : e.1.1 ∉ X.fib k := fun h => e1 (SLab.mem_fib.1 h)
          by_cases e2 : X.l e.1.2 = k
          · by_cases z1 : e.1.1 ∈ Z
            · rw [siteInd_mem (SLab.mem_fib.2 e2), siteInd_not_mem hn1, siteInd_mem z1]
              linarith only [hD0 e k]
            · have hne : ¬ X.l e.1.1 = X.l e.1.2 := fun h => e1 (h.trans e2)
              rw [siteInd_mem (SLab.mem_fib.2 e2), siteInd_not_mem hn1, siteInd_not_mem z1, hD, ite_eq_right hne,
                ite_eq_right e1, ite_eq_left e2, hfk _ z1]
              linarith only
          · have hn2 : e.1.2 ∉ X.fib k := fun h => e2 (SLab.mem_fib.1 h)
            rw [siteInd_not_mem hn1, siteInd_not_mem hn2]
            linarith only [hD0 e k]
      have t2 : A * (∑ y ∈ X.fib k, siteRate w y -
          (∑ e, w e * (siteInd (X.fib k) e.1.1 * siteInd Z e.1.2) +
            ∑ e, w e * (siteInd Z e.1.1 * siteInd (X.fib k) e.1.2))) ≤ ∑ e, w e * D e k := by
        rw [sum_siteRate_ends, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
        refine sum_le_sum fun e _ => ?_
        have := mul_le_mul_of_nonneg_left (t1 e) (hw0 e)
        linarith only [this]
      have t3 : ((X.fib k).card : ℝ) * r ≤ ∑ y ∈ X.fib k, siteRate w y := by
        have := sum_le_sum fun y (_ : y ∈ X.fib k) => hrate y
        rwa [sum_const, nsmul_eq_mul] at this
      have t4 := sum_rect_le hv0 hv (X.fib k) Z
      have t5 := sum_rect_le hv0 hv Z (X.fib k)
      have t6 : A * (((X.fib k).card : ℝ) * r - (v * (((X.fib k).card : ℝ) * Z.card) +
          v * ((Z.card : ℝ) * (X.fib k).card))) ≤ ∑ e, w e * D e k :=
        (mul_le_mul_of_nonneg_left (sub_le_sub t3 (add_le_add t4 t5)) hA0).trans t2
      have t7 : A * (((X.fib k).card : ℝ) * r - (v * (((X.fib k).card : ℝ) * Z.card) +
          v * ((Z.card : ℝ) * (X.fib k).card))) = x k * (κ' / 2 * (r - 2 * (v * Z.card))) := by
        linear_combination (r - 2 * (v * Z.card)) * hAk
      have t8 : κ' / 2 * (r - 2 * (v * s)) ≤ κ' / 2 * (r - 2 * (v * Z.card)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hκ' zero_le_two)
        have := mul_le_mul_of_nonneg_left hsm hv0
        linarith only [this]
      have t9 := mul_le_mul_of_nonneg_left (c1.trans t8) (hx0 k)
      rw [t7] at t6
      linarith only [t6, t9]
  have hfin : ∑ k, (if k = g then 0 else K * x k) = K * ∑ k ∈ univ.erase g, x k := by
    rw [mul_sum, ← sum_erase_add _ _ (mem_univ g), ite_eq_left (rfl : g = g), add_zero]
    exact sum_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)
  rw [← hfin]
  exact htotal.trans (neg_le_neg (sum_le_sum fun k _ => hrow k))

/-! ## One gate on the sharp potential -/

/-- **A random gate**: the mean of a product over the parts. -/
private theorem wMean_partProd {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (q : ℝ) {Φ : ℕ → Bool → ℝ} (h0 : Φ 0 true = 2)
    (hΦ : ∀ a t, 1 ≤ a → 0 < Φ a t) (X : SLab n) : wMean w q (partProd Φ) X = partProd Φ X *
      (1 + ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else gainRatio q Φ X (X.l e.1.1) (X.l e.1.2))) := by
  have h : ∀ e, w e * gateMean q (partProd Φ) e X = partProd Φ X * w e + partProd Φ X *
      (w e * (if X.l e.1.1 = X.l e.1.2 then 0 else gainRatio q Φ X (X.l e.1.1) (X.l e.1.2))) := by
    intro e
    rw [gateMean_partProd q h0 hΦ]
    ring
  unfold wMean
  rw [sum_congr rfl fun e _ => h e, sum_add_distrib, ← mul_sum, ← mul_sum, hw1]
  ring

/-- The number of sites in parts with less than `b` sites. -/
private theorem card_small_le (X : SLab n) (b : ℕ) :
    ((univ.filter fun y => (X.fib (X.l y)).card < b).card : ℝ) ≤ b * X.parts := by
  have h1 : (univ.filter fun y => (X.fib (X.l y)).card < b).card ≤
      b * ((univ.filter fun y => (X.fib (X.l y)).card < b).image X.l).card := by
    refine card_le_mul_card_image _ b fun k hk => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
    refine le_trans (card_le_card fun z hz => ?_) (mem_filter.1 hy).2.le
    exact SLab.mem_fib.2 (mem_filter.1 hz).2
  have h2 : ((univ.filter fun y => (X.fib (X.l y)).card < b).image X.l).card ≤ X.parts :=
    card_le_card (image_subset_image (filter_subset _ _))
  exact_mod_cast h1.trans (Nat.mul_le_mul_left b h2)

/-- Every part except a largest one has at most half of the sites. -/
private theorem two_mul_card_fib_le (X : SLab n) {g k : Fin n} (hg : ∀ k, (X.fib k).card ≤ (X.fib g).card) (hk : k ≠ g) :
    2 * (X.fib k).card ≤ n := by
  have h1 : ((X.fib k).card : ℝ) + (X.fib g).card ≤ n := by
    have h0 : ∑ l ∈ ({k, g} : Finset (Fin n)), ((X.fib l).card : ℝ) = (X.fib k).card + (X.fib g).card := Finset.sum_pair hk
    rw [← h0, ← sum_card_fib X]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => Nat.cast_nonneg _
  have h2 : (X.fib k).card + (X.fib g).card ≤ n := by exact_mod_cast h1
  have h3 := hg k
  omega

/-- **One gate** lowers the potential at the sharp rate while there are few parts: `exists_pairMean_fac_le` for `w`. The weight
`P` does not depend on `w`. In the proof a part counts as large from a size `b ≥ P.b₀` on, chosen after the expansion of `w`. -/
theorem exists_wMean_fac_le {q : ℝ} (hq : 2 ≤ q) {κ κ' : ℝ} (P : PartWeight q κ') (hκ0 : 0 ≤ κ) (hκ : κ < κ')
    (hκ2 : κ ≤ 2) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c →
      ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ), 2 ≤ N →
        GoodWeight c C ε₀ 0 blk w → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab N, (X.parts : ℝ) ≤ η * N →
          wMean w q (partProd (P.fac θ)) X / (1 + θ) ≤
            partProd (P.fac (θ * (1 - κ / N))) X / (1 + θ * (1 - κ / N)) := by
  have hB := P.one_le_B
  have hκ'0 : 0 < κ' := hκ0.trans_lt hκ
  have hκκ : 0 < κ' - κ := sub_pos.2 hκ
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = min (1 / 4) ((κ' - κ) / (2 * κ')) := ⟨_, rfl⟩
  have hε0 : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min (by norm_num) (div_pos hκκ (mul_pos two_pos hκ'0))
  have hε1 : ε₀ ≤ 1 / 4 := by
    rw [hε₀]
    exact min_le_left _ _
  have hεκ : ε₀ * (2 * κ') ≤ κ' - κ := by
    rw [← le_div_iff₀ (mul_pos two_pos hκ'0), hε₀]
    exact min_le_right _ _
  refine ⟨ε₀, hε0, hε1, fun m c C hc => ?_⟩
  obtain ⟨c₁, hc₁, hexpand⟩ := exists_expansion (C := C) m hc
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = P.δ / (2 + P.B) := ⟨_, rfl⟩
  have h2B : 0 < 2 + P.B := by linarith only [hB]
  have hδB : δ * (2 + P.B) = P.δ := by
    rw [hδ]
    exact div_mul_cancel₀ _ h2B.ne'
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos P.δ_pos h2B
  -- the size from which a part counts as large
  obtain ⟨b, hb⟩ := exists_nat_ge (max (P.b₀ : ℝ) (4 * κ * P.B / (c₁ * δ)))
  have hbb : P.b₀ ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := P.one_le_b₀.trans hbb
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith only [hbR]
  have hbκ : 4 * κ * P.B ≤ b * (c₁ * δ) := by
    have := (le_max_right _ _).trans hb
    rwa [div_le_iff₀ (mul_pos hc₁ hδ0)] at this
  have hC1 : 0 < |C| + 1 := by linarith only [abs_nonneg C]
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * (κ' * ((|C| + 1) * b)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact mul_pos two_pos (mul_pos hκ'0 (mul_pos hC1 hb0))
  have h4b : (0 : ℝ) < 4 * b := by linarith only [hb0]
  refine ⟨min (1 / (4 * b)) ((κ' - κ) / E), lt_min (one_div_pos.2 h4b) (div_pos hκκ hE0), ?_⟩
  intro n blk w hn hw θ hθ hθ1 X hX
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hM1 : (X.parts : ℝ) * (4 * b) ≤ n := by
    have := hX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h4b] at this
    exact this
  have hM2 : (X.parts : ℝ) * E ≤ (κ' - κ) * n := by
    have := hX.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
    rwa [div_mul_eq_mul_div, le_div_iff₀ hE0] at this
  -- a part of largest size
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun k => (X.fib k).card
  have hgb : b ≤ (X.fib g).card := by
    by_contra hlt
    have h1 : (n : ℝ) ≤ X.parts * b := by
      rw [← sum_card_fib X, ← card_nonempty_fib X, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun k _ => ?_
      split_ifs with h
      · exact_mod_cast (hg k).trans (not_le.1 hlt).le
      · exact_mod_cast (by omega : (X.fib k).card ≤ 0)
    linarith only [h1, hM1, hn0]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → Bool → ℝ, Φ = P.fac θ := ⟨_, rfl⟩
  have hΦe : ∀ a t, Φ a t = partH q a t + θ * P.ψ a t := fun a t => by
    rw [hΦ]
    rfl
  have hfac : ∀ a t, 1 ≤ a → 0 < Φ a t := by
    rw [hΦ]
    exact P.fac_pos hq hθ
  have hΦ0 : ∀ a t, 0 ≤ Φ a t := fun a t => by
    rw [hΦ]
    exact (partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _)
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, ∀ k, x k = θ * P.ψ (X.fib k).card (X.t k) / Φ (X.fib k).card (X.t k) :=
    ⟨_, fun _ => rfl⟩
  have hΦ2 : ∀ a t, Φ a t ≤ 2 + P.B := fun a t => by
    have h1 := mul_le_of_le_one_left (P.ψ_nonneg hq a t) hθ1
    have h2 := P.ψ_le a t
    have h3 := partH_le_two hq a t
    rw [hΦe]
    linarith only [h1, h2, h3]
  have hΦh : ∀ a t, 1 ≤ a → 1 / 2 ≤ Φ a t := fun a t ha => by
    rw [hΦ]
    exact (half_le_partH hq ha t).trans (P.partH_le_fac hq hθ a t)
  have hx0 : ∀ k, 0 ≤ x k := fun k => by
    rw [hx]
    exact div_nonneg (mul_nonneg hθ (P.ψ_nonneg hq _ _)) (hΦ0 _ _)
  have hxz : ∀ k, (X.fib k).card = 0 → x k = 0 := fun k hk => by
    rw [hx, hk, P.ψ_zero, mul_zero, zero_div]
  have hxΦ : ∀ k, 1 ≤ (X.fib k).card →
      x k * Φ (X.fib k).card (X.t k) = θ * P.ψ (X.fib k).card (X.t k) := fun k hk => by
    rw [hx]
    exact div_mul_cancel₀ _ (hfac _ _ hk).ne'
  have hxu : ∀ k, x k ≤ θ * (2 * P.B) := by
    intro k
    rcases Nat.eq_zero_or_pos (X.fib k).card with hk | hk
    · rw [hxz k hk]
      exact mul_nonneg hθ (by linarith only [hB])
    · rw [hx, div_le_iff₀ (hfac _ _ hk), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hθ
      have h1 := mul_le_mul_of_nonneg_left (hΦh _ (X.t k) hk) (by linarith only [hB] : 0 ≤ 2 * P.B)
      linarith only [h1, P.ψ_le (X.fib k).card (X.t k)]
  have hsymm : ∀ k l, gainRatio q Φ X k l = gainRatio q Φ X l k := by
    intro k l
    rw [gainRatio, gainRatio, pairGain_comm, mul_comm (Φ (X.fib k).card (X.t k))]
  -- against a large part
  have hlarge : ∀ k l, 1 ≤ (X.fib k).card → b ≤ (X.fib l).card →
      gainRatio q Φ X k l ≤ -(κ' / 2 * (x k / (X.fib k).card) + θ * δ) := by
    intro k l hk hl
    have hl1 : 1 ≤ (X.fib l).card := hb1.trans hl
    have h1 := hfac _ (X.t k) hk
    have h2 := hfac _ (X.t l) hl1
    have h3 : pairGain q Φ (X.fib k).card (X.t k) (X.fib l).card (X.t l) ≤
        -(θ * (κ' / 2 * (P.ψ (X.fib k).card (X.t k) / (X.fib k).card) + P.δ) * Φ (X.fib l).card (X.t l)) := by
      rw [hΦ]
      exact P.gain_large θ hθ _ (X.t k) _ (X.t l) hk (hbb.trans hl)
    rw [gainRatio, div_le_iff₀ (mul_pos h1 h2)]
    refine h3.trans ?_
    have h4 : δ * Φ (X.fib k).card (X.t k) ≤ P.δ := by
      rw [← hδB]
      exact mul_le_mul_of_nonneg_left (hΦ2 _ _) hδ0.le
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hθ) h2.le
    have e : κ' / 2 * (x k / (X.fib k).card) * Φ (X.fib k).card (X.t k) * Φ (X.fib l).card (X.t l) =
        θ * (κ' / 2 * (P.ψ (X.fib k).card (X.t k) / (X.fib k).card)) * Φ (X.fib l).card (X.t l) := by
      linear_combination κ' / 2 * ((X.fib k).card : ℝ)⁻¹ * Φ (X.fib l).card (X.t l) * hxΦ k hk
    linarith only [h5, e]
  -- any two parts
  have hany : ∀ k l, 1 ≤ (X.fib k).card → 1 ≤ (X.fib l).card → gainRatio q Φ X k l ≤ 0 := by
    intro k l hk hl
    have h1 : pairGain q Φ (X.fib k).card (X.t k) (X.fib l).card (X.t l) ≤ 0 := by
      rw [hΦ]
      exact P.gain_nonpos θ hθ _ (X.t k) _ (X.t l) hk hl
    rw [gainRatio]
    exact div_nonpos_of_nonpos_of_nonneg h1 (mul_pos (hfac _ (X.t k) hk) (hfac _ (X.t l) hl)).le
  -- the conditions on the constants
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn0 2
  have hi : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
  have hi0 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
  have hv0 : 0 ≤ |C| / (n : ℝ) ^ 2 := div_nonneg (abs_nonneg C) hn2.le
  have hv : ∀ e, w e ≤ |C| / (n : ℝ) ^ 2 := fun e =>
    (hw.le e).trans (div_le_div_of_nonneg_right (le_abs_self C) hn2.le)
  have hc1 : κ / n ≤ κ' / 2 * ((1 - ε₀) * (2 / n) - 2 * (|C| / (n : ℝ) ^ 2 * (b * X.parts))) := by
    have t1 : κ' * (|C| * b * X.parts) ≤ (κ' - κ) / 2 * n := by
      have t2 : 0 ≤ κ' * (b * X.parts) := mul_nonneg hκ'0.le (mul_nonneg hb0.le (Nat.cast_nonneg _))
      rw [hE] at hM2
      linarith only [t2, hM2]
    have t3 := mul_le_mul_of_nonneg_right t1 (mul_nonneg hi0.le hi0.le)
    have t4 : (κ' - κ) / 2 * n * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) = (κ' - κ) / 2 * (n : ℝ)⁻¹ := by
      linear_combination (κ' - κ) / 2 * (n : ℝ)⁻¹ * hi
    have t5 := mul_le_mul_of_nonneg_right hεκ hi0.le
    have e1 : κ / n = κ * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
    have e2 : κ' / 2 * ((1 - ε₀) * (2 / n) - 2 * (|C| / (n : ℝ) ^ 2 * (b * X.parts))) =
        κ' * (n : ℝ)⁻¹ - κ' * ε₀ * (n : ℝ)⁻¹ - κ' * (|C| * b * X.parts) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by ring
    rw [e1, e2]
    rw [t4] at t3
    linarith only [t3, t5]
  have hc2 : κ / n * (θ * (2 * P.B)) ≤ θ * δ / 2 * (c₁ / n * b) := by
    have t1 := mul_le_mul_of_nonneg_right hbκ (mul_nonneg hθ hi0.le)
    have e1 : κ / n * (θ * (2 * P.B)) = 4 * κ * P.B * (θ * (n : ℝ)⁻¹) / 2 := by ring
    have e2 : θ * δ / 2 * (c₁ / n * b) = b * (c₁ * δ) * (θ * (n : ℝ)⁻¹) / 2 := by ring
    rw [e1, e2]
    linarith only [t1]
  have hκn0 : 0 ≤ κ / n := div_nonneg hκ0 hn0.le
  have hcharge := sum_share_le (w := w) (v := |C| / (n : ℝ) ^ 2) hw.nonneg hv0 hv X (x := x) (ρ := gainRatio q Φ X)
    (θ := θ) (δ := δ) (κ' := κ') (B := 2 * P.B) (γ := c₁ / n) (r := (1 - ε₀) * (2 / n)) (s := b * X.parts)
    (K := κ / n) (b := b) (g := g) hκ'0.le hθ hδ0.le (div_nonneg hc₁.le hn0.le) hκn0 hx0 hxz hxu hsymm hlarge hany
    hw.rate_ge (fun k hk => by
      have h1 := hexpand n blk w (by omega) (hw.mono hε1 le_rfl) (X.fib k) (two_mul_card_fib_le X hg hk)
      refine le_trans (le_of_eq ?_) h1
      ring) (card_small_le X b) hc1 hc2
  -- the potential
  have hW0 : 0 ≤ partProd Φ X := prod_nonneg fun k _ => hΦ0 _ _
  have hκn : κ / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith only [hκ2, hn']
  have hx1 : ∀ k, x k ≤ 1 := fun k => by
    rw [hx]
    refine div_le_one_of_le₀ ?_ (hΦ0 _ _)
    rw [hΦe]
    exact le_add_of_nonneg_left (partH_nonneg hq _ _)
  have hy0 : ∀ k, 0 ≤ κ / n * x k := fun k => mul_nonneg hκn0 (hx0 k)
  have hy1 : ∀ k, κ / n * x k ≤ 1 := fun k => (mul_le_of_le_one_left (hx0 k) hκn).trans (hx1 k)
  have hmean : wMean w q (partProd Φ) X ≤ partProd Φ X * (1 - ∑ k ∈ univ.erase g, κ / n * x k) := by
    have h0 : Φ 0 true = 2 := by
      rw [hΦ]
      exact P.fac_zero_true θ
    rw [wMean_partProd hw.sum_one q h0 hfac]
    refine mul_le_mul_of_nonneg_left ?_ hW0
    have h1 : ∑ k ∈ univ.erase g, κ / n * x k = κ / n * ∑ k ∈ univ.erase g, x k := by rw [mul_sum]
    rw [h1]
    linarith only [hcharge]
  have hprod : partProd (P.fac (θ * (1 - κ / n))) X =
      partProd Φ X * ((1 - κ / n * x g) * ∏ k ∈ univ.erase g, (1 - κ / n * x k)) := by
    rw [mul_prod_erase univ (fun k => 1 - κ / n * x k) (mem_univ g), partProd, partProd, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    have e' : P.fac (θ * (1 - κ / n)) (X.fib k).card (X.t k) =
        partH q (X.fib k).card (X.t k) + θ * (1 - κ / n) * P.ψ (X.fib k).card (X.t k) := rfl
    rw [e', hΦe]
    rcases Nat.eq_zero_or_pos (X.fib k).card with hk | hk
    · rw [hxz k hk, hk, P.ψ_zero]
      ring
    · have e := hxΦ k hk
      rw [hΦe] at e
      linear_combination κ / n * e
  have hxg : 1 + θ * (1 - κ / n) = (1 + θ) * (1 - κ / n * x g) := by
    have hgl := P.ψ_large _ (X.t g) (hbb.trans hgb)
    have hh := half_le_partH hq (hb1.trans hgb) (X.t g)
    have e := hxΦ g (hb1.trans hgb)
    rw [hΦe, hgl] at e
    have h2 : x g * (1 + θ) = θ := by
      have h3 : partH q (X.fib g).card (X.t g) ≠ 0 := by
        have : 0 < partH q (X.fib g).card (X.t g) := by linarith only [hh]
        exact this.ne'
      refine mul_right_cancel₀ h3 ?_
      linear_combination e
    linear_combination κ / n * h2
  have h1θ : 0 < 1 + θ := by linarith only [hθ]
  have hpos : 0 < 1 - κ / n * x g := by
    have h1 : 0 < (1 + θ) * (1 - κ / n * x g) := by
      rw [← hxg]
      have := mul_nonneg hθ (sub_nonneg.2 hκn)
      linarith only [this]
    exact (mul_pos_iff_of_pos_left h1θ).1 h1
  rw [← hΦ, hprod, hxg, div_le_div_iff₀ h1θ (mul_pos h1θ hpos)]
  have h2 := hmean.trans (mul_le_mul_of_nonneg_left (StrongDesign.one_sub_sum_le_prod (univ.erase g) hy0 hy1) hW0)
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos h1θ hpos).le
  linarith only [h3]

/-! ## One gate on the number of parts -/

open Classical in
/-- A random gate acts on two different parts with a probability of order `parts - 1`, if every part other than `g` is left
with a probability of order its size. -/
private theorem crossing_labels_ge {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (X : SLab n) {γ : ℝ} (hγ : 0 ≤ γ) {g : Fin n}
    (hg : 1 ≤ (X.fib g).card) (hexp : ∀ k, k ≠ g → γ * (X.fib k).card ≤
      ∑ e : Edge n, if (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k) then 0 else w e) :
    γ / 2 * ((X.parts : ℝ) - 1) ≤ ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) := by
  obtain ⟨D, hD⟩ : ∃ D : Edge n → Fin n → ℝ, ∀ e k, D e k = if X.l e.1.1 = X.l e.1.2 then 0 else
      (if X.l e.1.1 = k then 1 else 0) + if X.l e.1.2 = k then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hD0 : ∀ e k, 0 ≤ D e k := by
    intro e k
    rw [hD]
    split_ifs <;> norm_num
  have hDsum : ∀ e, ∑ k, D e k = 2 * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) := by
    intro e
    rw [sum_congr rfl fun k _ => hD e k]
    by_cases h : X.l e.1.1 = X.l e.1.2
    · rw [ite_eq_left h, mul_zero]
      exact sum_eq_zero fun k _ => ite_eq_left h
    · rw [ite_eq_right h]
      refine (sum_congr rfl fun k _ => ite_eq_right h).trans ?_
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
      norm_num
  have hrow : ∀ k, γ * (if 1 ≤ (X.fib k).card then 1 else 0) - (if k = g then γ else 0) ≤ ∑ e, w e * D e k := by
    intro k
    have hS0 : 0 ≤ ∑ e, w e * D e k := sum_nonneg fun e _ => mul_nonneg (hw0 e) (hD0 e k)
    by_cases hkg : k = g
    · have h1 : 1 ≤ (X.fib k).card := by
        rw [hkg]
        exact hg
      rw [ite_eq_left h1, ite_eq_left hkg]
      linarith only [hS0]
    · rw [ite_eq_right hkg, sub_zero]
      have h1 : γ * (if 1 ≤ (X.fib k).card then 1 else 0) ≤ γ * (X.fib k).card := by
        refine mul_le_mul_of_nonneg_left ?_ hγ
        split_ifs with h
        · exact_mod_cast h
        · exact Nat.cast_nonneg _
      refine h1.trans ((hexp k hkg).trans (sum_le_sum fun e _ => ?_))
      by_cases hiff : (e.1.1 ∈ X.fib k ↔ e.1.2 ∈ X.fib k)
      · rw [ite_eq_left hiff]
        exact mul_nonneg (hw0 e) (hD0 e k)
      · rw [ite_eq_right hiff]
        rw [SLab.mem_fib, SLab.mem_fib] at hiff
        have h2 : 1 ≤ D e k := by
          have hne : ¬ X.l e.1.1 = X.l e.1.2 := fun h => hiff (by rw [h])
          rw [hD, ite_eq_right hne]
          by_cases e1 : X.l e.1.1 = k
          · rw [ite_eq_left e1]
            split_ifs <;> norm_num
          · by_cases e2 : X.l e.1.2 = k
            · rw [ite_eq_right e1, ite_eq_left e2]
              norm_num
            · exact absurd ⟨fun h => absurd h e1, fun h => absurd h e2⟩ hiff
        exact le_mul_of_one_le_right (hw0 e) h2
  have h1 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin n))) => hrow k
  have h2 : ∑ k, (γ * (if 1 ≤ (X.fib k).card then 1 else 0) - (if k = g then γ else 0)) = γ * (X.parts - 1) := by
    rw [sum_sub_distrib, ← mul_sum, sum_boole, card_nonempty_fib, sum_ite_eq', ite_eq_left (mem_univ _)]
    ring
  have h3 : ∑ k, ∑ e, w e * D e k = 2 * ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum, hDsum]
    ring
  rw [h2, h3] at h1
  linarith only [h1]

/-- **One gate** joins two parts with probability at least of order `(parts - 1)/N`: `pairMean_powParts_le` for `w`. -/
theorem exists_wMean_powParts_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) {c C : ℝ} (hc : 0 < c) : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧
    ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ), 2 ≤ N → GoodWeight c C (1 / 4) 0 blk w → ∀ a : ℝ, 0 ≤ a →
      ∀ X : SLab N, wMean w q (powParts q a) X ≤ powParts q (a * (1 - c₂ / N)) X := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨c₁, hc₁, hexpand⟩ := exists_expansion (C := C) m hc
  have hp : 0 < pPrime q := pow_pos (div_pos (by linarith only [hq]) (by linarith only [hq])) 2
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min 1 (pPrime q * (c₁ / 2)) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min one_pos (mul_pos hp (half_pos hc₁))
  have hc₂1 : c₂ ≤ 1 := by
    rw [hc₂]
    exact min_le_left _ _
  have hc₂2 : c₂ ≤ pPrime q * (c₁ / 2) := by
    rw [hc₂]
    exact min_le_right _ _
  refine ⟨c₂, hc₂0, hc₂1, fun n blk w hn hw a ha X => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hi0 : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
  have h1a : 0 < 1 + a := by linarith only [ha]
  have hh := X.h_nonneg hq1
  have hparts := X.one_le_parts (show 1 ≤ n by omega)
  obtain ⟨m', hm⟩ : ∃ m', m' = X.parts - 1 := ⟨_, rfl⟩
  have hmR : (X.parts : ℝ) - 1 = m' := by rw [hm, Nat.cast_sub hparts, Nat.cast_one]
  -- the crossing probability
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun k => (X.fib k).card
  have hg1 : 1 ≤ (X.fib g).card := by
    have h1 : 1 ≤ (X.fib (X.l ⟨0, by omega⟩)).card := card_pos.2 ⟨_, SLab.mem_fib.2 rfl⟩
    exact h1.trans (hg _)
  have hcr := crossing_labels_ge hw.nonneg X (γ := c₁ / n) (div_nonneg hc₁.le hn0.le) hg1 fun k hk => by
    have h1 := hexpand n blk w (by omega) hw (X.fib k) (two_mul_card_fib_le X hg hk)
    refine le_trans (le_of_eq ?_) h1
    ring
  rw [hmR] at hcr
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ e, w e * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) := ⟨_, rfl⟩
  rw [← hI] at hcr
  obtain ⟨u, hu⟩ : ∃ u, u = a / (1 + a) := ⟨_, rfl⟩
  have hu1 : u * (1 + a) = a := by
    rw [hu]
    exact div_mul_cancel₀ _ h1a.ne'
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact div_nonneg ha h1a.le
  have hule : u ≤ 1 := by
    rw [hu, div_le_one h1a]
    linarith only
  have hpow : 0 ≤ (1 + a) ^ m' * X.h q := mul_nonneg (pow_nonneg h1a.le _) hh
  have h1 : wMean w q (powParts q a) X ≤ (1 + a) ^ m' * X.h q * (1 - pPrime q * u * I) := by
    have hgate : ∀ e : Edge n, w e * gateMean q (powParts q a) e X ≤ (1 + a) ^ m' * X.h q * w e -
        (1 + a) ^ m' * X.h q * (pPrime q * u) * (w e * (if X.l e.1.1 = X.l e.1.2 then 0 else 1)) := by
      intro e
      have h2 := mul_le_mul_of_nonneg_left (gateMean_powParts_le_sub (by omega) hq ha X e) (hw.nonneg e)
      rw [← hm, mul_div_assoc, ← hu] at h2
      refine h2.trans (le_of_eq ?_)
      ring
    refine (sum_le_sum fun e _ => hgate e).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hI, hw.sum_one]
    ring
  refine h1.trans ?_
  have hyn : u * c₂ * (n : ℝ)⁻¹ ≤ 1 := by
    have h2 := mul_le_mul hule hc₂1 hc₂0.le zero_le_one
    have h3 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hn'])
    have h4 := mul_le_mul h2 h3 hi0.le (by norm_num)
    linarith only [h4]
  have h2 := one_add_mul_le_pow (show -2 ≤ -(u * c₂ * (n : ℝ)⁻¹) by linarith only [hyn]) m'
  have e2 : (1 + a) * (1 + -(u * c₂ * (n : ℝ)⁻¹)) = 1 + a * (1 - c₂ / n) := by
    linear_combination -(c₂ * (n : ℝ)⁻¹) * hu1
  unfold powParts
  rw [← hm, ← e2, mul_pow]
  have h3 := mul_le_mul_of_nonneg_left h2 hpow
  have h4 : u * c₂ * (n : ℝ)⁻¹ * m' ≤ pPrime q * u * I := by
    have t1 := mul_le_mul_of_nonneg_left hcr (mul_nonneg hp.le hu0)
    have t2 := mul_le_mul_of_nonneg_right hc₂2 (mul_nonneg (mul_nonneg hu0 hi0.le) (Nat.cast_nonneg (α := ℝ) m'))
    have t3 : pPrime q * u * (c₁ / n / 2 * m') = pPrime q * (c₁ / 2) * (u * (n : ℝ)⁻¹ * m') := by ring
    rw [t3] at t1
    linarith only [t1, t2]
  have h5 := mul_le_mul_of_nonneg_left h4 hpow
  linarith only [h3, h5]

/-! ## The rough mean -/

section Rough

variable {q ε : ℝ} {w : Edge n → ℝ}

/-- Only partitions with at most as many parts matter. -/
private theorem wMean_mono_parts (hw0 : ∀ e, 0 ≤ w e) (hq : 2 ≤ q) {G G' : SLab n → ℝ} {X : SLab n}
    (h : ∀ Y : SLab n, Y.parts ≤ X.parts → G Y ≤ G' Y) : wMean w q G X ≤ wMean w q G' X :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateMean_mono_parts hq h e) (hw0 e)

private theorem wMean_monotone (hw0 : ∀ e, 0 ≤ w e) (hq : 2 ≤ q) :
    Monotone (wMean w q : (SLab n → ℝ) → SLab n → ℝ) :=
  fun _ _ h _ => wMean_mono_parts hw0 hq fun Y _ => h Y

private theorem wMean_add_mul (w : Edge n → ℝ) (q c d : ℝ) (G G' : SLab n → ℝ) :
    wMean w q (fun Y => c * G Y + d * G' Y) = fun X => c * wMean w q G X + d * wMean w q G' X := by
  funext X
  unfold wMean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [gateMean_add_mul]
  ring

private theorem wMean_h (hw1 : ∑ e, w e = 1) (hq : 2 ≤ q) : wMean w q (SLab.h q : SLab n → ℝ) = SLab.h q := by
  funext X
  have h : ∀ e, w e * gateMean q (SLab.h q) e X = w e * X.h q := fun e => by rw [gateMean_h hq e X]
  unfold wMean
  rw [sum_congr rfl fun e _ => h e, ← sum_mul, hw1, one_mul]

private theorem roughW_mono (hw0 : ∀ e, 0 ≤ w e) (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Monotone (roughW w q ε : (SLab n → ℝ) → SLab n → ℝ) := by
  intro G G' h X
  have h1 := wMean_monotone hw0 hq h X
  have h2 : ⨆ e : Edge n, gateMean q G e X ≤ ⨆ e : Edge n, gateMean q G' e X :=
    iSup_gateMean_le hn fun e => (gateMean_mono hq h e X).trans (gateMean_le_iSup q G' e X)
  unfold roughW
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hε1)) (mul_le_mul_of_nonneg_left h2 hε0)

/-- One gate lowers `θ` to `θ (1 - κ/n)`, for any number of parts. The hypothesis `hstep` is the conclusion of
`exists_wMean_fac_le`. -/
private theorem wMean_cutPot_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 2 ≤ q) {κ κ' η₁ θ : ℝ}
    (P : PartWeight q κ')
    (hstep : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab n, (X.parts : ℝ) ≤ η₁ * n →
      wMean w q (partProd (P.fac θ)) X / (1 + θ) ≤
        partProd (P.fac (θ * (1 - κ / n))) X / (1 + θ * (1 - κ / n)))
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (Y : SLab n) :
    wMean w q (cutPot P η₁ θ) Y ≤ cutPot P η₁ (θ * (1 - κ / n)) Y := by
  have hq1 : 1 < q := by linarith only [hq]
  by_cases hY : (Y.parts : ℝ) ≤ η₁ * n
  · have h2 : wMean w q (cutPot P η₁ θ) Y ≤
        wMean w q (fun Z => (1 / (1 + θ)) * partProd (P.fac θ) Z + 0 * Z.h q) Y := by
      refine wMean_mono_parts hw0 hq fun Z hZ => ?_
      have hZ' : (Z.parts : ℝ) ≤ η₁ * n := (Nat.cast_le.2 hZ).trans hY
      rw [cutPot_of_le P hZ']
      exact le_of_eq (by ring)
    have e := congrFun (wMean_add_mul w q (1 / (1 + θ)) 0 (partProd (P.fac θ)) (SLab.h q)) Y
    refine h2.trans (e.le.trans ?_)
    change 1 / (1 + θ) * wMean w q (partProd (P.fac θ)) Y + 0 * wMean w q (SLab.h q) Y ≤ _
    have h3 := hstep θ h0 h1 Y hY
    rw [cutPot_of_le P hY]
    refine le_trans (le_of_eq ?_) h3
    ring
  · have h2 : wMean w q (cutPot P η₁ θ) Y ≤
        wMean w q (fun Z => (1 + 2 * P.B) ^ Y.parts * Z.h q + 0 * Z.h q) Y := by
      refine wMean_mono_parts hw0 hq fun Z hZ => (cutPot_le hq P η₁ h0 h1 Z).trans ?_
      change (1 + 2 * P.B) ^ Z.parts * Z.h q ≤ (1 + 2 * P.B) ^ Y.parts * Z.h q + 0 * Z.h q
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cutBase P) hZ) (Z.h_nonneg hq1)
      linarith only [h3]
    have e : wMean w q (fun Z => (1 + 2 * P.B) ^ Y.parts * Z.h q + 0 * Z.h q) Y =
        (1 + 2 * P.B) ^ Y.parts * wMean w q (SLab.h q) Y + 0 * wMean w q (SLab.h q) Y :=
      congrFun (wMean_add_mul w q ((1 + 2 * P.B) ^ Y.parts) 0 (SLab.h q) (SLab.h q)) Y
    rw [e, wMean_h hw1 hq] at h2
    rw [cutPot_of_not_le P hY]
    linarith only [h2]

/-- The rough mean preserves the weight `h`. -/
private theorem roughW_h (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hq : 2 ≤ q) (ε : ℝ) :
    roughW w q ε (SLab.h q : SLab n → ℝ) = SLab.h q := by
  funext X
  obtain ⟨e₀⟩ := nonempty_edge hn
  have h1 : (⨆ e : Edge n, gateMean q (SLab.h q) e X) = X.h q := by
    refine le_antisymm (iSup_gateMean_le hn fun e => (gateMean_h hq e X).le) ?_
    exact (gateMean_h hq e₀ X).ge.trans (gateMean_le_iSup q (SLab.h q) e₀ X)
  have h2 : wMean w q (SLab.h q) X = X.h q := congrFun (wMean_h hw1 hq) X
  unfold roughW
  rw [h1, h2]
  ring

private theorem roughW_iterate_h (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hq : 2 ≤ q) (ε : ℝ) (k : ℕ) (X : SLab n) :
    (roughW w q ε)^[k] (SLab.h q) X = X.h q :=
  congrFun (Function.iterate_fixed (roughW_h hw1 hn hq ε) k) X

/-- The rough mean is sublinear. -/
private theorem roughW_add_mul_le (hn : 2 ≤ n) (hε0 : 0 ≤ ε) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (G G' : SLab n → ℝ)
    (X : SLab n) :
    roughW w q ε (fun Y => c * G Y + d * G' Y) X ≤ c * roughW w q ε G X + d * roughW w q ε G' X := by
  have h1 : (⨆ e : Edge n, gateMean q (fun Y => c * G Y + d * G' Y) e X) ≤
      c * (⨆ e : Edge n, gateMean q G e X) + d * (⨆ e : Edge n, gateMean q G' e X) := by
    refine iSup_gateMean_le hn fun e => ?_
    rw [gateMean_add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (gateMean_le_iSup q G e X) hc)
      (mul_le_mul_of_nonneg_left (gateMean_le_iSup q G' e X) hd)
  have h2 : wMean w q (fun Y => c * G Y + d * G' Y) X = c * wMean w q G X + d * wMean w q G' X :=
    congrFun (wMean_add_mul w q c d G G') X
  have h3 := mul_le_mul_of_nonneg_left h1 hε0
  unfold roughW
  rw [h2]
  linarith only [h3]

private theorem roughW_iterate_add_mul_le (hw0 : ∀ e, 0 ≤ w e) (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (G G' : SLab n → ℝ) (k : ℕ) (X : SLab n) :
    (roughW w q ε)^[k] (fun Y => c * G Y + d * G' Y) X ≤
      c * (roughW w q ε)^[k] G X + d * (roughW w q ε)^[k] G' X := by
  induction k generalizing X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (roughW_mono hw0 hn hq hε0 hε1 ih X).trans (roughW_add_mul_le hn hε0 hc hd _ _ X)

/-- If no gate raises `G`, then the mean over the law `w` does not raise it. -/
private theorem wMean_le_of_gate (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {G : SLab n → ℝ} {X : SLab n}
    (h : ∀ e, gateMean q G e X ≤ G X) : wMean w q G X ≤ G X := by
  have h1 : wMean w q G X ≤ ∑ e : Edge n, w e * G X :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hw0 e)
  rwa [← sum_mul, hw1, one_mul] at h1

/-- If no gate raises `G`, then the rough mean does not raise it. -/
private theorem roughW_le_of_gate (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {G : SLab n → ℝ} {X : SLab n} (h : ∀ e, gateMean q G e X ≤ G X) : roughW w q ε G X ≤ G X := by
  have h1 := mul_le_mul_of_nonneg_left (wMean_le_of_gate hw0 hw1 h) (sub_nonneg.2 hε1)
  have h2 := mul_le_mul_of_nonneg_left (iSup_gateMean_le hn h) hε0
  unfold roughW
  linarith only [h1, h2]

private theorem roughW_iterate_le_self (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ} (h : ∀ e X, gateMean q G e X ≤ G X) (k : ℕ) (X : SLab n) :
    (roughW w q ε)^[k] G X ≤ G X := by
  induction k generalizing X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (roughW_mono hw0 hn hq hε0 hε1 ih X).trans (roughW_le_of_gate hw0 hw1 hn hε0 hε1 fun e => h e X)

/-- One step of `roughW_iterate_le` for the law `w`. -/
private theorem w_step (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hq : 2 ≤ q) {G H H' F₀ : SLab n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ Y, G Y ≤ H Y + c * F₀ Y) (hH : ∀ X, wMean w q H X ≤ H' X) (hF : ∀ e X, gateMean q F₀ e X ≤ F₀ X)
    (X : SLab n) : wMean w q G X ≤ H' X + c * F₀ X := by
  have h3 : ∀ Y, G Y ≤ 1 * H Y + c * F₀ Y := fun Y => by
    rw [one_mul]
    exact hG Y
  have h1 : wMean w q G X ≤ wMean w q (fun Y => 1 * H Y + c * F₀ Y) X := wMean_monotone hw0 hq h3 X
  have h0 : wMean w q (fun Y => 1 * H Y + c * F₀ Y) X = 1 * wMean w q H X + c * wMean w q F₀ X :=
    congrFun (wMean_add_mul w q 1 c H F₀) X
  rw [h0] at h1
  have h2 := mul_le_mul_of_nonneg_left (wMean_le_of_gate hw0 hw1 fun e => hF e X) hc
  linarith only [h1, h2, hH X]

/-- **Rough gates on a decreasing family of potentials.** The law `w` brings `F j` to `F (j + 1)`, and no gate
raises `F j`. -/
private theorem roughW_iterate_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (F : ℕ → SLab n → ℝ) (h0 : ∀ j X, 0 ≤ F j X) (hM : ∀ j X, wMean w q (F j) X ≤ F (j + 1) X)
    (hg : ∀ j e X, gateMean q (F j) e X ≤ F j X) (i j : ℕ) (X : SLab n) :
    (roughW w q ε)^[i] (F 0) X ≤ F j X + ((1 + ε) / 2) ^ i * 2 ^ j * F 0 X := by
  induction i generalizing j X with
  | zero =>
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (h0 0 X)
    change F 0 X ≤ _
    rw [pow_zero, one_mul]
    linarith only [h2, h0 j X]
  | succ i ih =>
    have hρ : 0 ≤ ((1 + ε) / 2) ^ i := pow_nonneg (by linarith only [hε0]) i
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 := roughW_iterate_le_self hw0 hw1 hn hq hε0 hε1 (hg 0) (i + 1) X
      have h2 : 0 ≤ ((1 + ε) / 2) ^ (i + 1) * 2 ^ 0 * F 0 X :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hε0]) _) (by norm_num)) (h0 0 X)
      linarith only [h1, h2]
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hc : 0 ≤ ((1 + ε) / 2) ^ i * 2 ^ j := mul_nonneg hρ (by positivity)
    have hc' : 0 ≤ ((1 + ε) / 2) ^ i * 2 ^ (j + 1) := mul_nonneg hρ (by positivity)
    have h1 := w_step hw0 hw1 hq hc (ih j) (hM j) (hg 0) X
    have h2 : (⨆ e : Edge n, gateMean q ((roughW w q ε)^[i] (F 0)) e X) ≤
        F (j + 1) X + ((1 + ε) / 2) ^ i * 2 ^ (j + 1) * F 0 X :=
      iSup_gateMean_le hn fun e => gate_step hq hc' (ih (j + 1)) (hg (j + 1)) (hg 0) e X
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hε1)
    have h4 := mul_le_mul_of_nonneg_left h2 hε0
    have e1 : ((1 + ε) / 2) ^ (i + 1) * 2 ^ (j + 1) * F 0 X =
        (1 + ε) * (((1 + ε) / 2) ^ i * 2 ^ j * F 0 X) := by
      rw [pow_succ, pow_succ]
      ring
    have e2 : ((1 + ε) / 2) ^ i * 2 ^ (j + 1) * F 0 X = 2 * (((1 + ε) / 2) ^ i * 2 ^ j * F 0 X) := by
      rw [pow_succ]
      ring
    rw [e2] at h4
    rw [Function.iterate_succ_apply', e1]
    change (1 - ε) * wMean w q ((roughW w q ε)^[i] (F 0)) X +
      ε * (⨆ e : Edge n, gateMean q ((roughW w q ε)^[i] (F 0)) e X) ≤ _
    linarith only [h3, h4]

/-! ## Order `n` gates lower the base of `powParts` -/

/-- `2 j` rough gates lower `a` to `a (1 - γ/n)^j`, up to the factor `(18/25)^j`. -/
private theorem roughW_powParts_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) (hq : 2 ≤ q) {γ : ℝ} (hγ1 : γ ≤ 1)
    (hγ : ∀ a : ℝ, 0 ≤ a → ∀ X : SLab n, wMean w q (powParts q a) X ≤ powParts q (a * (1 - γ / n)) X)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (X : SLab n) : (roughW w q ε)^[2 * j] (powParts q a) X ≤
      powParts q (a * (1 - γ / n) ^ j) X + (18 / 25) ^ j * powParts q a X := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ 1 - γ / n := by
    rw [sub_nonneg, div_le_one (by linarith only [hn'])]
    linarith only [hγ1, hn']
  have ha' : ∀ j : ℕ, 0 ≤ a * (1 - γ / n) ^ j := fun j => mul_nonneg ha (pow_nonneg hr j)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → SLab n → ℝ, ∀ j, F j = powParts q (a * (1 - γ / n) ^ j) := ⟨_, fun _ => rfl⟩
  have hF0 : F 0 = powParts q a := by rw [hF, pow_zero, mul_one]
  have h := roughW_iterate_le hw0 hw1 hn hq hε0 (hε1.trans (by norm_num)) F
    (fun j X => by
      rw [hF]
      exact powParts_nonneg hq (ha' j) X)
    (fun j X => by
      rw [hF, hF, pow_succ, ← mul_assoc]
      exact hγ _ (ha' j) X)
    (fun j e X => by
      rw [hF]
      exact gateMean_powParts_le (by omega) hq (ha' j) e X) (2 * j) j X
  rw [hF0, hF] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (powParts_nonneg hq ha X)))
  rw [pow_mul, ← mul_pow]
  have h1 : 0 ≤ (1 + ε) / 2 := by linarith only [hε0]
  have h2 : (1 + ε) / 2 ≤ 3 / 5 := by linarith only [hε1]
  have h3 : ((1 + ε) / 2) ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ h1 h2 2
  refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg h1 2) zero_le_two) ?_ j
  have h4 : ((3 : ℝ) / 5) ^ 2 = 9 / 25 := by norm_num
  rw [h4] at h3
  linarith only [h3]

/-- **Order `n` rough gates lower the base of `powParts`** from `1 + a` to `1 + s`, for any `s > 0`. -/
private theorem exists_phaseW (hq : 2 ≤ q) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ∃ C : ℕ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (n : ℕ) (w : Edge n → ℝ), 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
      (∀ a : ℝ, 0 ≤ a → ∀ X : SLab n, wMean w q (powParts q a) X ≤ powParts q (a * (1 - γ / n)) X) → ∀ X : SLab n,
      (roughW w q ε)^[2 * (C * n)] (powParts q a) X ≤ powParts q s X + Real.exp (-(n : ℝ)) * X.h q := by
  have e1 : ∀ᶠ C : ℕ in Filter.atTop, a * Real.exp (-(γ * C)) ≤ s := by
    have h1 : Filter.Tendsto (fun C : ℕ => a * Real.exp (-(γ * C))) Filter.atTop (nhds (a * 0)) := by
      refine Filter.Tendsto.const_mul a (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact Filter.Tendsto.const_mul_atTop hγ0 tendsto_natCast_atTop_atTop
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hs)
  have e2 : ∀ᶠ C : ℕ in Filter.atTop, (1 + a) * (18 / 25 : ℝ) ^ C ≤ Real.exp (-1) := by
    have h1 : Filter.Tendsto (fun C : ℕ => (1 + a) * (18 / 25 : ℝ) ^ C) Filter.atTop (nhds ((1 + a) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 + a)
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (Real.exp_pos (-1)))
  obtain ⟨C, hC1, hC2⟩ := (e1.and e2).exists
  refine ⟨C, fun ε hε0 hε1 n w hn hw0 hw1 hγ X => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hX := X.h_nonneg (q := q) (by linarith only [hq])
  have hr : 0 ≤ 1 - γ / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [hγ1, hn']
  refine (roughW_powParts_le hw0 hw1 hn hq hγ1 hγ hε0 hε1 ha (C * n) X).trans (add_le_add ?_ ?_)
  · refine powParts_mono_left hq (mul_nonneg ha (pow_nonneg hr _)) (le_trans ?_ hC1) X
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc (1 - γ / n) ^ (C * n) ≤ Real.exp (-(γ / n)) ^ (C * n) :=
          pow_le_pow_left₀ hr (by linarith only [Real.add_one_le_exp (-(γ / n))]) _
      _ = Real.exp (-(γ * C)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  · have h1 := mul_le_mul_of_nonneg_left (powParts_le_pow hq ha X) (by positivity : (0 : ℝ) ≤ (18 / 25) ^ (C * n))
    refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hX
    have h2 : (18 / 25 : ℝ) ^ (C * n) * (1 + a) ^ n = ((1 + a) * (18 / 25 : ℝ) ^ C) ^ n := by
      rw [pow_mul, mul_pow]
      ring
    have h3 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2, h3]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith only [ha]) (by positivity)) hC2 n

/-! ## The three phases -/

/-- **The three phases of the circuit**, for given constants. The hypothesis `hstep` is the conclusion of
`exists_wMean_fac_le`; `hA` and `hD` come from `exists_phaseW`; `hρ` says that the `m` gates of the middle phase are
enough for `j` steps of the potential. -/
private theorem roughW_phases (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {κ κ' η₁ : ℝ} (hn : 2 ≤ n)
    (hq : 2 ≤ q) (P : PartWeight q κ') (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hη₁ : 0 ≤ η₁)
    (hstep : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab n, (X.parts : ℝ) ≤ η₁ * n →
      wMean w q (partProd (P.fac θ)) X / (1 + θ) ≤
        partProd (P.fac (θ * (1 - κ / n))) X / (1 + θ * (1 - κ / n)))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {A D m j : ℕ}
    (hA : ∀ X : SLab n, (roughW w q ε)^[A] (powParts q (Real.exp 1 * (1 + 2 * P.B) - 1)) X ≤
      powParts q (η₁ / 2) X + Real.exp (-(n : ℝ)) * X.h q)
    (hD : ∀ X : SLab n, (roughW w q ε)^[D] (powParts q 15) X ≤ powParts q 1 X + Real.exp (-(n : ℝ)) * X.h q)
    (hρ : ((1 + ε) / 2) ^ m * 2 ^ j * (1 + 2 * P.B) ^ n ≤ Real.exp (-(n : ℝ))) (X : SLab n) :
    (roughW w q ε)^[A + (m + D)] (powParts q 15) X ≤
      (Real.exp (2 * P.B * (1 - κ / n) ^ j * n) + 2 * Real.exp (-(n : ℝ)) +
        Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * n)) * (Real.exp (η₁ / 2 * n) + 1)) * X.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hr0 : 0 ≤ 1 - κ / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [hκ2, hn']
  have hr1 : 1 - κ / n ≤ 1 := sub_le_self _ (div_nonneg hκ0 hn0.le)
  have hΛ := one_le_cutBase P
  have hθ0 : ∀ i : ℕ, 0 ≤ (1 - κ / n) ^ i := fun i => pow_nonneg hr0 i
  have hθ1 : ∀ i : ℕ, (1 - κ / n) ^ i ≤ 1 := fun i => pow_le_one₀ hr0 hr1
  have hmono : Monotone (roughW w q ε : (SLab n → ℝ) → SLab n → ℝ) := roughW_mono hw0 hn hq hε0 hε1
  -- the middle phase
  obtain ⟨F, hF⟩ : ∃ F : ℕ → SLab n → ℝ, ∀ i, F i = cutPot P η₁ ((1 - κ / n) ^ i) := ⟨_, fun _ => rfl⟩
  have hF0 : F 0 = cutPot P η₁ 1 := by rw [hF, pow_zero]
  have h7 : ∀ Y : SLab n, (roughW w q ε)^[m] (cutPot P η₁ 1) Y ≤
      cutPot P η₁ ((1 - κ / n) ^ j) Y + ((1 + ε) / 2) ^ m * 2 ^ j * cutPot P η₁ 1 Y := by
    intro Y
    have h := roughW_iterate_le hw0 hw1 hn hq hε0 hε1 F
      (fun i Z => by
        rw [hF]
        exact cutPot_nonneg hq P (hθ0 i) Z)
      (fun i Z => by
        rw [hF, hF, pow_succ]
        exact wMean_cutPot_le hw0 hw1 hq P hstep (hθ0 i) (hθ1 i) Z)
      (fun i e Z => by
        rw [hF]
        exact gateMean_cutPot_le hq P (hθ0 i) (hθ1 i) e Z) m j Y
    rwa [hF0, hF] at h
  -- the constants
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(n : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact Real.exp_le_one_iff.2 (by linarith only [hn0])
  rw [← hδ] at hA hD hρ ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * P.B * (1 - κ / n) ^ j * n) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * n)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans hΛ)) (Real.exp_pos _).le
  rw [← hE, ← hZ]
  -- the end of the circuit
  have s1 : ∀ Y : SLab n, (roughW w q ε)^[D] (powParts q 15) Y ≤ 1 * cutPot P η₁ 1 Y + δ * Y.h q := by
    intro Y
    have h1 := hD Y
    have h2 := powParts_one_le_cutPot (by omega) hq P η₁ Y
    linarith only [h1, h2]
  have s2 : ∀ Y : SLab n, (roughW w q ε)^[m] ((roughW w q ε)^[D] (powParts q 15)) Y ≤
      (E + 2 * δ) * Y.h q + Z * powParts q (Real.exp 1 * (1 + 2 * P.B) - 1) Y := by
    intro Y
    have hY := Y.h_nonneg hq1
    have h1 : (roughW w q ε)^[m] ((roughW w q ε)^[D] (powParts q 15)) Y ≤
        (roughW w q ε)^[m] (fun W : SLab n => 1 * cutPot P η₁ 1 W + δ * SLab.h q W) Y :=
      hmono.iterate m s1 Y
    have h2 := roughW_iterate_add_mul_le hw0 hn hq hε0 hε1 zero_le_one hδ0 (cutPot P η₁ 1) (SLab.h q) m Y
    rw [roughW_iterate_h hw1 hn hq] at h2
    have h3 := h7 Y
    have h4 := cutPot_le_exp (by omega) hq P η₁ (hθ0 j) Y
    rw [← hE, ← hZ] at h4
    have h5 : cutPot P η₁ 1 Y ≤ (1 + 2 * P.B) ^ n * Y.h q :=
      (cutPot_le hq P η₁ zero_le_one le_rfl Y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (parts_le_sites Y)) hY)
    have h6 : 0 ≤ ((1 + ε) / 2) ^ m * 2 ^ j :=
      mul_nonneg (pow_nonneg (by linarith only [hε0]) _) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 h6
    have h9 := mul_le_mul_of_nonneg_right hρ hY
    linarith only [h1, h2, h3, h4, h8, h9]
  -- the beginning of the circuit
  have hX := X.h_nonneg hq1
  have t1 : (roughW w q ε)^[A] ((roughW w q ε)^[m] ((roughW w q ε)^[D] (powParts q 15))) X ≤
      (roughW w q ε)^[A] (fun W : SLab n => (E + 2 * δ) * SLab.h q W +
        Z * powParts q (Real.exp 1 * (1 + 2 * P.B) - 1) W) X :=
    hmono.iterate A s2 X
  have t2 := roughW_iterate_add_mul_le hw0 hn hq hε0 hε1 (by linarith only [hE0, hδ0] : 0 ≤ E + 2 * δ) hZ0 (SLab.h q)
    (powParts q (Real.exp 1 * (1 + 2 * P.B) - 1)) A X
  rw [roughW_iterate_h hw1 hn hq] at t2
  have t3 : powParts q (η₁ / 2) X ≤ Real.exp (η₁ / 2 * n) * X.h q := by
    refine (powParts_le_pow hq (by linarith only [hη₁]) X).trans (mul_le_mul_of_nonneg_right ?_ hX)
    calc (1 + η₁ / 2) ^ n ≤ Real.exp (η₁ / 2) ^ n :=
          pow_le_pow_left₀ (by linarith only [hη₁]) (by linarith only [Real.add_one_le_exp (η₁ / 2)]) n
      _ = Real.exp (η₁ / 2 * n) := by rw [← Real.exp_nat_mul, mul_comm]
  have t4 : δ * X.h q ≤ 1 * X.h q := mul_le_mul_of_nonneg_right hδ1 hX
  have t5 := mul_le_mul_of_nonneg_left (hA X) hZ0
  have t6 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) hZ0
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  linarith only [t1, t2, t5, t6]

end Rough

/-! ## The constants -/

/-- **The rate of the label chain.** -/
theorem labelRough : LabelRough := by
  intro q η δ hq hη hδ
  have hA : 0 < q ^ 2 - 1 := by nlinarith only [hq]
  have hB : 0 < q ^ 2 + 1 := by positivity
  -- the sharp rate, and a slightly smaller one
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = 2 * (q ^ 2 - 1) / (q ^ 2 + 1) := ⟨_, rfl⟩
  have hκsB : κs * (q ^ 2 + 1) = 2 * (q ^ 2 - 1) := by
    rw [hκs]
    exact div_mul_cancel₀ _ hB.ne'
  have hκs0 : 0 < κs := by
    rw [hκs]
    exact div_pos (mul_pos two_pos hA) hB
  have hκs2 : κs ≤ 2 := by
    rw [hκs, div_le_iff₀ hB]
    linarith only
  obtain ⟨d, hd⟩ : ∃ d, d = η / (8 * (1 + η)) := ⟨_, rfl⟩
  have h8 : 0 < 8 * (1 + η) := by linarith only [hη]
  have hd0 : 0 < d := by
    rw [hd]
    exact div_pos hη h8
  have hdη : d * (8 * (1 + η)) = η := by
    rw [hd]
    exact div_mul_cancel₀ _ h8.ne'
  have hd1 : d ≤ 1 / 8 := by
    rw [hd, div_le_iff₀ h8]
    linarith only [hη]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - d) * κs := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (by linarith only [hd1]) hκs0
  have hκlt : κ < κs := by
    have h := mul_pos hd0 hκs0
    rw [hκ]
    linarith only [h]
  have hκ2 : κ ≤ 2 := hκlt.le.trans hκs2
  obtain ⟨κ', hκκ', hκ'⟩ := exists_between hκlt
  obtain ⟨P⟩ := exists_partWeight hq (hκ0.trans hκκ') (hκ'.trans_eq hκs)
  obtain ⟨ε₀, hε₀0, hε₀1, hfac⟩ := exists_wMean_fac_le hq P hκ0.le hκκ' hκ2
  refine ⟨ε₀, hε₀0, hε₀1, fun μ c C hc => ?_⟩
  obtain ⟨η₁, hη₁, hstep⟩ := hfac μ c C hc
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_wMean_powParts_le (C := C) hq μ hc
  have hPB := P.one_le_B
  have hΛ := one_le_cutBase P
  have hz1 : 1 ≤ Real.exp 1 * (1 + 2 * P.B) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΛ
  have hlogΛ : 0 ≤ Real.log (1 + 2 * P.B) := Real.log_nonneg hΛ
  -- the short phases
  obtain ⟨C₂, hC₂⟩ := exists_phaseW hq hγ0 hγ1 (by norm_num : (0 : ℝ) ≤ 15) one_pos
  obtain ⟨Cₐ, hCₐ⟩ := exists_phaseW hq hγ0 hγ1 (sub_nonneg.2 hz1) (half_pos hη₁)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 * ((Cₐ : ℝ) + C₂) := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by
    rw [hB₀]
    positivity
  -- the roughness
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = d * Real.log 2 / 2 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hc₀]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 5) c₀ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) hc₀0
  have hε5 : ε ≤ 1 / 5 := by
    rw [hε]
    exact min_le_left _ _
  have hεc : ε ≤ d * Real.log 2 / 2 := by
    rw [hε, ← hc₀]
    exact min_le_right _ _
  refine ⟨ε, hε0, hε5, ?_⟩
  -- the conditions on the number of sites
  obtain ⟨G, hG⟩ : ∃ G, G = κs * (1 + Real.log (1 + 2 * P.B)) / c₀ := ⟨_, rfl⟩
  have hGc : G * c₀ = κs * (1 + Real.log (1 + 2 * P.B)) := by
    rw [hG]
    exact div_mul_cancel₀ _ hc₀0.ne'
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact div_nonneg (mul_nonneg hκs0.le (by linarith only [hlogΛ])) hc₀0.le
  have hδ2 : 0 < Real.log (1 + δ / 2) := Real.log_pos (by linarith only [hδ])
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, G + κs * B₀ ≤ Real.log (N : ℝ) := hlog.eventually_ge_atTop _
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, 2 * P.B * Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * Real.log (N : ℝ))) ≤
      Real.log (1 + δ / 2) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => 2 * P.B * Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * Real.log (N : ℝ)))) Filter.atTop
        (nhds (2 * P.B * Real.exp (κs * B₀ + 2) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop (half_pos hη))).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hδ2)
  have hexp : ∀ c s : ℝ, 0 < s → ∀ᶠ N : ℕ in Filter.atTop, c * Real.exp (-(s * (N : ℝ))) ≤ δ / 4 := by
    intro c s hs
    have h1 : Filter.Tendsto (fun N : ℕ => c * Real.exp (-(s * (N : ℝ)))) Filter.atTop (nhds (c * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hs tendsto_natCast_atTop_atTop)).const_mul c
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by linarith only [hδ] : (0 : ℝ) < δ / 4))
  have e3 := hexp (2 * (Real.exp 1 * (1 + 2 * P.B))) (η₁ / 2) (half_pos hη₁)
  have e4 := hexp 2 1 one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((e1.and e2).and ((e3.and e4).and (Filter.eventually_ge_atTop 2)))
  refine ⟨N₀, fun N T blk w hN hw hT X => ?_⟩
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, hN2⟩ := hN₀ N hN
  rw [one_mul] at f4
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith only [hN']
  have hX := X.h_nonneg (q := q) (by linarith only [hq])
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  have hexpL : Real.exp L = N := by
    rw [hL]
    exact Real.exp_log hNpos
  rw [← hL] at f1 f2
  have hL0 : 0 ≤ L := by
    have := mul_nonneg hκs0.le hB₀0
    linarith only [this, f1, hG0]
  -- the number of gates
  have hT2 : (1 + η) * (N * L) ≤ κs * (2 * T) := by
    unfold pairCount at hT
    rw [← hL] at hT
    obtain ⟨u, hu⟩ : ∃ u, u = (q ^ 2 + 1) / (4 * (q ^ 2 - 1)) := ⟨_, rfl⟩
    have hu1 : u * (4 * (q ^ 2 - 1)) = q ^ 2 + 1 := by
      rw [hu]
      exact div_mul_cancel₀ _ (by linarith only [hA] : (0 : ℝ) < 4 * (q ^ 2 - 1)).ne'
    rw [← hu] at hT
    have hone : 2 * κs * u = 1 := by
      refine mul_right_cancel₀ (by linarith only [hA] : (0 : ℝ) < 2 * (q ^ 2 - 1)).ne' ?_
      linear_combination κs * hu1 + hκsB
    have h1 := mul_le_mul_of_nonneg_left hT (by linarith only [hκs0] : 0 ≤ 2 * κs)
    have h2 : 2 * κs * ((1 + η) * (u * N * L)) = (1 + η) * (N * L) := by
      linear_combination (1 + η) * N * L * hone
    rw [h2] at h1
    linarith only [h1]
  have hNG : N * (G + κs * B₀) ≤ N * L := mul_le_mul_of_nonneg_left f1 hNpos.le
  have hηNL : 0 ≤ η * (N * L) := mul_nonneg hη.le (mul_nonneg hNpos.le hL0)
  have hNG0 : 0 ≤ N * G := mul_nonneg hNpos.le hG0
  have hle : 2 * (Cₐ * N) + 2 * (C₂ * N) ≤ 2 * T := by
    have h1 : B₀ * N ≤ 2 * (T : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hκs0
      linarith only [hT2, hNG, hηNL, hNG0]
    rw [hB₀] at h1
    have h2 : 2 * ((Cₐ : ℝ) * N) + 2 * ((C₂ : ℝ) * N) ≤ 2 * (T : ℝ) := by linarith only [h1]
    exact_mod_cast h2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have hmR : 2 * (T : ℝ) = B₀ * N + m := by
    have h1 : 2 * (T : ℝ) = 2 * ((Cₐ : ℝ) * N) + 2 * ((C₂ : ℝ) * N) + m := by exact_mod_cast hm
    rw [h1, hB₀]
    ring
  have hκm : (1 + η) * (N * L) - κs * (B₀ * N) ≤ κs * m := by
    rw [hmR] at hT2
    linarith only [hT2]
  -- the number of steps
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(1 - d) * m⌋₊ := ⟨_, rfl⟩
  have hdm : 0 ≤ (1 - d) * (m : ℝ) := mul_nonneg (by linarith only [hd1]) (Nat.cast_nonneg m)
  have hj1 : (j : ℝ) ≤ (1 - d) * m := by
    rw [hj]
    exact Nat.floor_le hdm
  have hj2 : (1 - d) * m ≤ (j : ℝ) + 1 := by
    rw [hj]
    exact (Nat.lt_floor_add_one _).le
  have hρ : ((1 + ε) / 2) ^ m * 2 ^ j * (1 + 2 * P.B) ^ N ≤ Real.exp (-(N : ℝ)) := by
    refine rho_pow_le hε0.le hεc hΛ hj1 ?_
    rw [← hc₀]
    refine le_of_mul_le_mul_left ?_ hκs0
    have h1 : N * G ≤ κs * m := by linarith only [hκm, hNG, hηNL]
    have h2 := mul_le_mul_of_nonneg_left h1 hc₀0.le
    have h3 : G * c₀ * N = κs * (1 + Real.log (1 + 2 * P.B)) * N := by rw [hGc]
    linarith only [h2, h3]
  have hsteps := steps_ge hη.le hd0.le (hd1.trans (by norm_num)) hdη hκ hκ0.le hκ2 hκs0.le hB₀0 hL0
    (by linarith only [hN'] : (1 : ℝ) ≤ N) hκm hj2
  -- the main term
  have hr0 : 0 ≤ 1 - κ / N := by
    rw [sub_nonneg, div_le_one hNpos]
    linarith only [hκ2, hN']
  have hθ : (1 - κ / N) ^ j * N ≤ Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * L)) := by
    have h1 : (1 - κ / N) ^ j ≤ Real.exp (-((1 + η / 2) * L - (κs * B₀ + 2))) := by
      calc (1 - κ / N) ^ j ≤ Real.exp (-(κ / N)) ^ j :=
            pow_le_pow_left₀ hr0 (by linarith only [Real.add_one_le_exp (-(κ / N))]) _
        _ = Real.exp (-(κ * j / N)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-((1 + η / 2) * L - (κs * B₀ + 2))) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            rw [le_div_iff₀ hNpos]
            exact hsteps
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    refine h2.trans (le_of_eq ?_)
    rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE : Real.exp (2 * P.B * (1 - κ / N) ^ j * N) ≤ 1 + δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hθ (by linarith only [hPB] : 0 ≤ 2 * P.B)
    have h2 : 2 * P.B * (1 - κ / N) ^ j * N ≤ Real.log (1 + δ / 2) := by linarith only [h1, f2]
    calc Real.exp (2 * P.B * (1 - κ / N) ^ j * N) ≤ Real.exp (Real.log (1 + δ / 2)) := Real.exp_le_exp.2 h2
      _ = 1 + δ / 2 := Real.exp_log (by linarith only [hδ])
  -- the exponentially small terms
  have hz0 : 0 ≤ Real.exp 1 * (1 + 2 * P.B) := zero_le_one.trans hz1
  have hZ : Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * N)) * (Real.exp (η₁ / 2 * N) + 1) ≤ δ / 4 := by
    have h1 : Real.exp (-(η₁ * N)) * Real.exp (η₁ / 2 * N) = Real.exp (-(η₁ / 2 * N)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(η₁ * N)) ≤ Real.exp (-(η₁ / 2 * N)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_pos hη₁ hNpos
      linarith only [this]
    have h3 : Real.exp (-(η₁ * N)) * (Real.exp (η₁ / 2 * N) + 1) ≤ 2 * Real.exp (-(η₁ / 2 * N)) := by
      rw [mul_add, h1, mul_one]
      linarith only [h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hz0
    linarith only [h4, f3]
  have hγw := hγ N blk w hN2 (hw.mono hε₀1 le_rfl)
  have hmain := roughW_phases hw.nonneg hw.sum_one hN2 hq P hκ0.le hκ2 hη₁.le (hstep N blk w hN2 hw) hε0.le
    (hε5.trans (by norm_num)) (hCₐ ε hε0.le hε5 N w hN2 hw.nonneg hw.sum_one hγw)
    (hC₂ ε hε0.le hε5 N w hN2 hw.nonneg hw.sum_one hγw) hρ X
  have hcount : 2 * T = 2 * (Cₐ * N) + (m + 2 * (C₂ * N)) := hm.trans (by ring)
  rw [hcount]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hX)
  linarith only [hE, hZ, f4]

end StrongDesign.HubGraph

end
