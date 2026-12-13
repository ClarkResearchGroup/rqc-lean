import StrongDesign.RandomEdge.AnnealedLyap
import StrongDesign.RandomEdge.Annealed

/-!
# Uniformly sampled ordered pairs: counting lemmas

For the uniform weight `w ≡ 1/(n(n − 1))` on the ordered pairs of distinct sites.

## Main results (namespace `StrongDesign`)

* `card_conflicts`: `V` has `2 |V| (n − |V|)` conflicting ordered edges.
* `cutW_uniform`: `cutW w V = 2 |V| (n − |V|)/(n(n − 1))` for the uniform weight.
* `card_edge`: there are `n(n − 1)` ordered edges.
-/

open Finset

noncomputable section

namespace StrongDesign

/-- Cardinality of the conflicting ordered edges. -/
theorem card_conflicts {n : ℕ} (V : Finset (Fin n)) :
    (Finset.univ.filter (fun e : Edge n => IsConflict V e)).card = 2 * (V.card * (n - V.card)) := by
  have h : (Finset.univ.filter (fun e : Edge n => IsConflict V e)).map (Function.Embedding.subtype _) =
      V ×ˢ Vᶜ ∪ Vᶜ ×ˢ V := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_union, Finset.mem_product,
      Finset.mem_compl]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, hab⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h' := (Finset.mem_filter.1 h).2
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1, h'.2⟩
    · intro h
      have hne : a ≠ b := by
        rintro rfl; tauto
      refine ⟨⟨(a, b), hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      show (a ∈ V ∧ b ∉ V) ∨ (a ∉ V ∧ b ∈ V)
      tauto
  have hd : Disjoint (V ×ˢ Vᶜ) (Vᶜ ×ˢ V) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1
  rw [← Finset.card_map, h, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_compl, Fintype.card_fin]
  ring

theorem cutW_uniform {n : ℕ} (V : Finset (Fin n)) :
    cutW (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) V =
      2 * (V.card * ((n : ℝ) - V.card)) / ((n : ℝ) * (n - 1)) := by
  unfold cutW
  rw [Finset.sum_const, card_conflicts, nsmul_eq_mul]
  have : V.card ≤ n := by simpa using Finset.card_le_univ V
  push_cast [Nat.cast_sub this]
  ring

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card]
  simp [Nat.mul_sub]

end StrongDesign
