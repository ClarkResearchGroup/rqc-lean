import Misc.Designs.Sharpenings.GridWeakAdditive.GridTranslates
import Misc.Designs.Sharpenings.GridWeakAdditive.GridUpper
import Misc.Designs.Sharpenings.GridWeakAdditive.OpenUpper
import Misc.Designs.Sharpenings.GridWeakAdditive.TorusUpper
import Misc.Designs.Sharpenings.TorusWeakRel.Bound

/-!
# Brickwork on grids, two queries, weak additive error: the theorems

* `gridWeakAdditive : GridWeakAdditive` is in `GridUpper.lean`.
* **`torusWeakAdditiveSharp : TorusWeakAdditiveSharp`**.
* **`gridWeakAdditiveLower : GridWeakAdditiveLower`**.
* `gridWeakAdditiveSharp_of_bounds`: `GridWeakAdditiveSharp` follows from `InteriorBound` and `SideBound`.
-/

noncomputable section

namespace StrongDesign.GridAdditive

open StrongKDesign (WeakErrLe lawAvg torusBrickwork)
open StrongDesign (Edge brickwork)
open GridWeak (slab)
open TorusWeak (Paired decayRate decayRate_lt_one isDecayRate_decayRate two_div_le_decayRate torusBrickwork_eq)

variable {n : ℕ}

private theorem exists_append (lay : ℕ → List (Edge n)) {T T' : ℕ} (h : T ≤ T') :
    ∃ S, (List.range T').flatMap lay = (List.range T).flatMap lay ++ S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, by rw [List.range_add, List.flatMap_append]⟩

/-- **The sharp depth of weak additive-error 2-designs from brickwork on the periodic grid.** -/
theorem torusWeakAdditiveSharp : StrongKDesign.TorusWeakAdditiveSharp := by
  intro q D σ hq hD hσ hpair
  have h : Paired D σ := ⟨hσ, hpair⟩
  refine ⟨decayRate q σ, isDecayRate_decayRate hq hD h, two_div_le_decayRate hq hD h, decayRate_lt_one hq hD h,
    fun η hη => torusAdditive_upper hq hD h hη, fun η ε hη hε => ?_⟩
  refine additive_lower hq hD h Even (fun L T => torusBrickwork L D T σ) (fun L T T' hT => exists_append _ hT)
    (fun L P hL he => ?_) hη hε
  have : NeZero L := ⟨by omega⟩
  intro A R d M hA hne hd hdT hM
  obtain ⟨B, h1, h2, h3⟩ := hasTranslates_tslab (q := q) (σ := revOrder σ) he (2 * D * P) A R d M hA hne hd hdT hM
  refine ⟨B, h1, h2, fun I => ?_⟩
  rw [torusBrickwork_eq, schedAct_tslab_reverse he h]
  exact h3 I

/-- **Lower bound on the open grid**: no depth below `(1 - η) log n / (2 log (1/b))`, `b = decayRate q σ`, has constant
error `ε < 1`. -/
theorem openAdditive_lower {q D : ℕ} {σ : ℕ → Fin D × Fin 2} (hq : 2 ≤ q) (hD : 2 ≤ D) (h : Paired D σ) {η ε : ℝ}
    (hη : 0 < η) (hε : ε < 1) : ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k →
      WeakErrLe (lawAvg (q := q) (brickwork L D T σ).get) k ε →
        (1 - η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (1 / decayRate q σ))) ≤ T := by
  have key := additive_lower hq hD h (fun _ => True) (fun L T => brickwork L D T σ)
    (fun L T T' hT => exists_append _ hT) (fun L P hL _ => ?_) hη hε
  · obtain ⟨L₀, hL₀⟩ := key
    exact ⟨L₀, fun L T k hL hk hw => hL₀ L T k hL trivial hk hw⟩
  intro A R d M hA hne hd hdT hM
  obtain ⟨B, h1, h2, h3⟩ := hasTranslates_slab (q := q) (σ := revOrder σ) hL (2 * D * P) A R d M hA hne hd hdT hM
  refine ⟨B, h1, h2, fun I => ?_⟩
  have e : brickwork L D (2 * D * P) σ = slab L D σ 0 (2 * D * P) := by
    rw [brickwork, slab, List.range_eq_range']
  rw [e, schedAct_slab_reverse h]
  exact h3 I

/-- **The lower bound for weak additive error on the open grid.** -/
theorem gridWeakAdditiveLower : StrongKDesign.GridWeakAdditiveLower := by
  intro q D σ hq hD hσ hpair
  have h : Paired D σ := ⟨hσ, hpair⟩
  exact ⟨decayRate q σ, isDecayRate_decayRate hq hD h, two_div_le_decayRate hq hD h, decayRate_lt_one hq hD h,
    fun _ _ hη hε => openAdditive_lower hq hD h hη hε⟩

/-- **The sharp depth on the open two-dimensional grid**, from the bounds on the weight in the interior and near a
side. -/
theorem gridWeakAdditiveSharp_of_bounds (hint : ∀ q, 2 ≤ q → InteriorBound q) (hside : ∀ q, 2 ≤ q → SideBound q) :
    StrongKDesign.GridWeakAdditiveSharp := by
  intro q σ hq hσ hpair
  have h : Paired 2 σ := ⟨hσ, hpair⟩
  exact ⟨decayRate q σ, isDecayRate_decayRate hq le_rfl h, two_div_le_decayRate hq le_rfl h,
    decayRate_lt_one hq le_rfl h, fun _ hη => openAdditive_upper hq h (hint q hq) (hside q hq) hη,
    fun _ _ hη hε => openAdditive_lower hq le_rfl h hη hε⟩

end StrongDesign.GridAdditive

end
