import Architectures.Star.StarStatement
import StrongKDesign.RandomEdge.Witness.Dom
import StrongKDesign.Middle.ArbBlock
import StrongKDesign.RandomEdge.Exp.Graph

/-!
# The star against the complete graph

For the star `starGraph c` (`StrongKDesign/StarStatement.lean`), the entropy produced by a gate on a uniformly
random pair of sites is at most `starC = 2 arbK4` times the entropy produced by a gate on a uniformly random
ordered edge of the star. A leaf pair `(i, j)` is compared with the path `i – c – j` (`Drel_gateCE_le_seg` on three
sites): `D(ρ‖E_{ij} ρ) ≤ arbK4 (D(ρ‖E_{ic} ρ) + D(ρ‖E_{cj} ρ))`. The star also has cut constant `1/(n − 1)²`.

## Main results

* `starGraph_adj`, `reE_starGraph` (`n − 1` edges), `starGraph_connected`.
* `star_sum_le`: the counting step, for any swap-invariant nonnegative `D` obeying the path comparison,
  `Σ_e D e ≤ 2 K (n − 1) Σ_{e.2 = c} D e`.
* **`gDomLe_star`**: `GDomLe n q k (reW (starGraph c)) (starC q k Δ)`.
* **`starGraph_cut`**: `(1/(n − 1)²) |A| (n − |A|) ≤ cutW (reW (starGraph c)) A` for every non-absorbed `A`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open scoped ComplexOrder

variable {n : ℕ}

theorem starGraph_adj (c i j : Fin n) : (starGraph c).Adj i j ↔ i ≠ j ∧ (i = c ∨ j = c) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The star is connected. -/
theorem starGraph_connected (c : Fin n) : (starGraph c).Connected := by
  have h : ∀ u, (starGraph c).Reachable u c := fun u => by
    by_cases hu : u = c
    · subst hu; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((starGraph_adj c u c).2 ⟨hu, Or.inr rfl⟩)
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h u).trans (h v).symm, ⟨c⟩⟩

/-- There are `n − 1` ordered edges ending at a given site. -/
theorem card_edge_snd (i : Fin n) : (Finset.univ.filter fun e : Edge n => e.1.2 = i).card = n - 1 := by
  have ht : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← ht]
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_erase.2 ⟨fun h => e.2 (h.trans he.symm), Finset.mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext (Prod.ext h (he₁.trans he₂.symm))
  · intro j hj
    exact ⟨⟨(j, i), (Finset.mem_erase.1 hj).1⟩, by simp, rfl⟩

theorem sum_ite_snd (i : Fin n) : ∑ e : Edge n, (if e.1.2 = i then (1 : ℝ) else 0) = ((n - 1 : ℕ) : ℝ) := by
  rw [← card_edge_snd i, Finset.natCast_card_filter]

theorem sum_ite_fst (i : Fin n) : ∑ e : Edge n, (if e.1.1 = i then (1 : ℝ) else 0) = ((n - 1 : ℕ) : ℝ) := by
  rw [← sum_ite_snd i]
  exact Fintype.sum_equiv edgeSwapEquiv _ _ fun _ => rfl

/-- An ordered edge of the star starts or ends at the centre, not both. -/
theorem star_ite (c : Fin n) (f : Edge n → ℝ) (e : Edge n) :
    (if (starGraph c).Adj e.1.1 e.1.2 then f e else 0) =
      (if e.1.1 = c then f e else 0) + (if e.1.2 = c then f e else 0) := by
  have hne := e.2
  by_cases h1 : e.1.1 = c <;> by_cases h2 : e.1.2 = c
  · exact absurd (h1.trans h2.symm) hne
  · rw [ite_eq_left ((starGraph_adj c _ _).2 ⟨hne, Or.inl h1⟩), ite_eq_left h1, ite_eq_right h2, add_zero]
  · rw [ite_eq_left ((starGraph_adj c _ _).2 ⟨hne, Or.inr h2⟩), ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right (fun h => ((starGraph_adj c _ _).1 h).2.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The star has `n − 1` edges. -/
theorem reE_starGraph (c : Fin n) : reE (starGraph c) = n - 1 := by
  have h := reCard_filter_adj (starGraph c)
  have h2 : ((Finset.univ.filter fun e : Edge n => (starGraph c).Adj e.1.1 e.1.2).card : ℝ) =
      2 * ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.natCast_card_filter]
    calc ∑ e : Edge n, (if (starGraph c).Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
        = ∑ e : Edge n, ((if e.1.1 = c then (1 : ℝ) else 0) + (if e.1.2 = c then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun e _ => star_ite c (fun _ => 1) e
      _ = 2 * ((n - 1 : ℕ) : ℝ) := by rw [Finset.sum_add_distrib, sum_ite_fst, sum_ite_snd]; ring
  rw [h] at h2
  have h3 : 2 * reE (starGraph c) = 2 * (n - 1) := by exact_mod_cast h2
  omega

/-- **Counting step.** If `D ≥ 0` is swap invariant and every leaf pair obeys the path comparison
`D(i, j) ≤ K (D(i, c) + D(c, j))` with `K ≥ 1`, then `Σ_e D e ≤ 2 K (n − 1) Σ_{e.2 = c} D e`. -/
theorem star_sum_le (c : Fin n) {K : ℝ} (hK : 1 ≤ K) (D : Edge n → ℝ) (h0 : ∀ e, 0 ≤ D e)
    (hs : ∀ e, D (edgeSwap e) = D e)
    (hleaf : ∀ e f g : Edge n, e.1.1 ≠ c → e.1.2 ≠ c → f.1 = (e.1.1, c) → g.1 = (c, e.1.2) →
      D e ≤ K * (D f + D g)) :
    ∑ e, D e ≤ 2 * K * ((n - 1 : ℕ) : ℝ) * ∑ e, (if e.1.2 = c then D e else 0) := by
  set a : Fin n → ℝ := fun i => ∑ f : Edge n, if f.1.1 = i ∧ f.1.2 = c then D f else 0 with ha
  have ha_eq : ∀ f : Edge n, f.1.2 = c → a f.1.1 = D f := by
    intro f hf
    refine (Finset.sum_eq_single f (fun g _ hg => ite_eq_right fun h => hg (Subtype.ext (Prod.ext h.1 (h.2.trans hf.symm))))
      (fun h => absurd (Finset.mem_univ f) h)).trans (ite_eq_left ⟨rfl, hf⟩)
  have ha0 : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg fun f _ => by
    split_ifs
    exacts [h0 f, le_rfl]
  have h1 : ∀ e : Edge n, D e ≤ K * (a e.1.1 + a e.1.2) := by
    intro e
    have hKs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ K * (x + y) := fun x y hx hy =>
      le_mul_of_one_le_left (add_nonneg hx hy) hK
    by_cases hx : e.1.1 = c
    · have hD : D e = a e.1.2 := by rw [← hs e]; exact (ha_eq (edgeSwap e) hx).symm
      rw [hD]
      exact (le_add_of_nonneg_left (ha0 _)).trans (hKs _ _ (ha0 _) (ha0 _))
    · by_cases hy : e.1.2 = c
      · rw [← ha_eq e hy]
        exact (le_add_of_nonneg_right (ha0 _)).trans (hKs _ _ (ha0 _) (ha0 _))
      · have h := hleaf e ⟨(e.1.1, c), hx⟩ ⟨(c, e.1.2), Ne.symm hy⟩ hx hy rfl rfl
        have hf : D ⟨(e.1.1, c), hx⟩ = a e.1.1 := (ha_eq ⟨(e.1.1, c), hx⟩ rfl).symm
        have hg : D ⟨(c, e.1.2), Ne.symm hy⟩ = a e.1.2 := by
          rw [← hs]; exact (ha_eq (edgeSwap ⟨(c, e.1.2), Ne.symm hy⟩) rfl).symm
        rwa [hf, hg] at h
  have h2 : ∑ e : Edge n, a e.1.2 = ∑ e : Edge n, a e.1.1 :=
    Fintype.sum_equiv edgeSwapEquiv _ _ fun _ => rfl
  have h3 : ∑ e : Edge n, a e.1.1 = ((n - 1 : ℕ) : ℝ) * ∑ f, (if f.1.2 = c then D f else 0) := by
    calc ∑ e : Edge n, a e.1.1
        = ∑ e : Edge n, ∑ f : Edge n, (if f.1.1 = e.1.1 ∧ f.1.2 = c then D f else 0) := rfl
      _ = ∑ f : Edge n, ∑ e : Edge n, (if f.1.1 = e.1.1 ∧ f.1.2 = c then D f else 0) := Finset.sum_comm
      _ = ∑ f : Edge n, ((n - 1 : ℕ) : ℝ) * (if f.1.2 = c then D f else 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← sum_ite_fst f.1.1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : e.1.1 = f.1.1
        · rw [ite_eq_left h1, one_mul]
          by_cases h2 : f.1.2 = c
          · rw [ite_eq_left ⟨h1.symm, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1.symm)]
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc ∑ e, D e ≤ ∑ e : Edge n, K * (a e.1.1 + a e.1.2) := Finset.sum_le_sum fun e _ => h1 e
    _ = K * (2 * ∑ e : Edge n, a e.1.1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]; ring
    _ = _ := by rw [h3]; ring

/-- **Domination of the uniform production by the star production**, constant `starC = 2 arbK4`. -/
theorem gDomLe_star {q k : ℕ} {Δ : ℝ} (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (c : Fin n) : GDomLe n q k (reW (starGraph c)) (starC q k Δ) := by
  intro p p' hpk α _ _ ρ hρ htr
  set D : Edge n → ℝ := fun e => Rqc.Drel ρ (gateCE p p' α e ρ) with hD
  have h0 : ∀ e, 0 ≤ D e := fun e => by
    have hG := isCondExp_gateCE (q := q) p p' α e
    exact Rqc.Drel_nonneg hρ.posSemidef (hG.posDef hρ) htr (by rw [hG.trace]; exact htr)
  have hs : ∀ e, D (edgeSwap e) = D e := fun e => by simp only [hD, gateCE_edgeSwap]
  have hK4 := arbK4_ge_four (k := k) hq hΔ
  have hleaf : ∀ e f g : Edge n, e.1.1 ≠ c → e.1.2 ≠ c → f.1 = (e.1.1, c) → g.1 = (c, e.1.2) →
      D e ≤ arbK4 q k Δ * (D f + D g) := by
    intro e f g hx hy hf hg
    have hxy := e.2
    have hx' := Ne.symm hx
    have hy' := Ne.symm hy
    have hxy' := Ne.symm hxy
    let s : Fin 3 ↪ Fin n := ⟨![e.1.1, c, e.1.2], by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp_all⟩
    have h := Drel_gateCE_le_seg p p' α hq hΔ hgap hpk s (by norm_num) (by norm_num) e ⟨0, rfl⟩ ⟨2, rfl⟩ hρ htr
    have hsum : ∑ i : Fin (3 - 1), Rqc.Drel ρ (gateCE p p' α (blockEdge s i) ρ) = D f + D g := by
      show ∑ i : Fin 2, Rqc.Drel ρ (gateCE p p' α (blockEdge s i) ρ) = D f + D g
      rw [Fin.sum_univ_two]
      have e0 : blockEdge s (0 : Fin 2) = f := Subtype.ext (by rw [hf]; rfl)
      have e1 : blockEdge s (1 : Fin 2) = g := Subtype.ext (by rw [hg]; rfl)
      rw [e0, e1]
    rw [hsum] at h
    exact h
  have hT := star_sum_le c (by linarith) D h0 hs hleaf
  set S := ∑ e : Edge n, (if e.1.2 = c then D e else 0) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => by
    split_ifs
    exacts [h0 e, le_rfl]
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hA : gAvg (n := n) (q := q) p p' α ρ = 1 / ((n : ℝ) * (n - 1)) * ∑ e, D e := by
    unfold gAvg unifW
    rw [Finset.mul_sum]
  have hW : gAvgW (n := n) (q := q) p p' α (reW (starGraph c)) ρ = S / ((n : ℝ) - 1) := by
    unfold gAvgW
    set w : ℝ := 1 / (2 * (reE (starGraph c) : ℝ)) with hw
    have hsw : ∑ e : Edge n, (if e.1.1 = c then w * D e else 0) =
        ∑ e : Edge n, (if e.1.2 = c then w * D e else 0) :=
      Fintype.sum_equiv edgeSwapEquiv _ _ fun e => by
        show _ = (if e.1.1 = c then w * D (edgeSwap e) else 0)
        rw [hs]
    calc ∑ e : Edge n, reW (starGraph c) e * Rqc.Drel ρ (gateCE p p' α e ρ)
        = ∑ e : Edge n, ((if e.1.1 = c then w * D e else 0) + (if e.1.2 = c then w * D e else 0)) :=
          Finset.sum_congr rfl fun e _ => by
            rw [← star_ite c (fun e => w * D e) e]
            simp only [reW, ite_mul, zero_mul, hw, hD]
      _ = 2 * w * S := by
          rw [Finset.sum_add_distrib, hsw, hS, Finset.mul_sum]
          rw [← two_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
      _ = S / ((n : ℝ) - 1) := by
          rw [hw, reE_starGraph, hN1]
          have : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp
  rw [hA, hW]
  unfold starC
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  rw [hN1] at hT
  calc 1 / ((n : ℝ) * (n - 1)) * ∑ e, D e
      ≤ 1 / ((n : ℝ) * (n - 1)) * (2 * arbK4 q k Δ * ((n : ℝ) - 1) * S) :=
        mul_le_mul_of_nonneg_left hT (one_div_pos.2 (mul_pos hnpos hpos)).le
    _ = 2 * arbK4 q k Δ * S / n := by field_simp
    _ ≤ 2 * arbK4 q k Δ * S / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hS0) hpos (by linarith)
    _ = 2 * arbK4 q k Δ * (S / ((n : ℝ) - 1)) := mul_div_assoc _ _ _

/-- **The cut constant of the star.** Every non-absorbed `A` has
`(1/(n − 1)²) |A| (n − |A|) ≤ cutW (reW (starGraph c)) A`. -/
theorem starGraph_cut (hn : 2 ≤ n) (c : Fin n) : ∀ A : Finset (Fin n), ¬ Absorbed A →
    (1 / ((n : ℝ) - 1) ^ 2) * (A.card * (n - A.card : ℝ)) ≤ cutW (reW (starGraph c)) A := by
  intro A hA
  rw [cutW_reW, reE_starGraph, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hne : A ≠ ∅ := fun h => hA (Or.inl h)
  have hnu : A ≠ Finset.univ := fun h => hA (Or.inr h)
  have hlt : A.card < n := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hnu)
    simpa using this
  have hpos : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
  have hcompl : ((Aᶜ).card : ℝ) = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hlt.le]
  set B := (A ×ˢ Aᶜ).filter fun x => (starGraph c).Adj x.1 x.2 with hB
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hpos
  have hmn : (A.card : ℝ) ≤ n - 1 := by
    have : ((A.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
    push_cast at this
    linarith
  have key : (A.card : ℝ) * (n - A.card) ≤ ((n : ℝ) - 1) * B.card := by
    by_cases hc : c ∈ A
    · have hcard : (Aᶜ).card ≤ B.card := by
        refine Finset.card_le_card_of_injOn (fun j => (c, j)) ?_ ?_
        · intro j hj
          have hj' : j ∉ A := Finset.mem_compl.1 (Finset.mem_coe.1 hj)
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, Finset.mem_compl.2 hj'⟩, ?_⟩)
          exact (starGraph_adj c _ _).2 ⟨fun h => hj' (by rw [← show c = j from h]; exact hc), Or.inl rfl⟩
        · intro x _ y _ h
          exact (Prod.mk.inj h).2
      have hcR : (n : ℝ) - A.card ≤ B.card := by rw [← hcompl]; exact_mod_cast hcard
      calc (A.card : ℝ) * (n - A.card) ≤ ((n : ℝ) - 1) * (n - A.card) :=
            mul_le_mul_of_nonneg_right hmn (by linarith)
        _ ≤ ((n : ℝ) - 1) * B.card := mul_le_mul_of_nonneg_left hcR (by linarith)
    · have hcard : A.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i, c)) ?_ ?_
        · intro i hi
          have hi' : i ∈ A := Finset.mem_coe.1 hi
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi', Finset.mem_compl.2 hc⟩, ?_⟩)
          exact (starGraph_adj c _ _).2 ⟨fun h => hc (by rw [← show i = c from h]; exact hi'), Or.inr rfl⟩
        · intro x _ y _ h
          exact (Prod.mk.inj h).1
      have hcR : (A.card : ℝ) ≤ B.card := by exact_mod_cast hcard
      calc (A.card : ℝ) * (n - A.card) ≤ A.card * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ ((n : ℝ) - 1) * B.card := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcR (by linarith)
  have hpos1 : 0 < (n : ℝ) - 1 := by linarith
  calc 1 / ((n : ℝ) - 1) ^ 2 * (A.card * (n - A.card))
      ≤ 1 / ((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) * B.card) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (B.card : ℝ) / ((n : ℝ) - 1) := by field_simp

end StrongKDesign

end
