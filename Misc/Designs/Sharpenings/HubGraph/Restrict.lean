import Misc.Designs.Sharpenings.HubGraph.Defs
import Misc.Designs.Sharpenings.PairsStrong.Proof
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCoverRestrict

/-!
# Random edges of a hub graph: reduction to the touched sites

**`listRestrictionW`**, **`restrictSame`**, **`restrictOpposite`**: the untouched sites belong to the memory of the experiment.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

-- The equality test on the enlarged memory of `restrictExp`.
attribute [local instance] WeakPairs.instDecidableEqMemory

/-- A query to the unitary on the sites `s` is the query to the small unitary, on the sites `s`. -/
theorem query_embedBlock (Q : Query) (s : Fin N ↪ Fin n) (U : Matrix (Reg N q) (Reg N q) ℂ) :
    Q.apply (embedBlock s U) = embedBlock s (Q.apply U) := by
  have hc : ∀ x y : Reg n q, (if ∀ o : OutSite s, y o.1 = x o.1 then (1 : ℂ) else 0) =
      if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0 := fun x y =>
    if_congr (forall_congr' fun _ => eq_comm) rfl rfl
  have hs : ∀ x y : Reg n q, star (if ∀ o : OutSite s, x o.1 = y o.1 then (1 : ℂ) else 0) =
      if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0 := fun x y => by
    rw [apply_ite star, star_one, star_zero]
  have hconj : ∀ x y : Reg n q, star (embedBlock s U x y) =
      star (U (fun j => x (s j)) (fun j => y (s j))) * if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0 := fun x y => by
    rw [embedBlock_apply', star_mul', hs]
  cases Q
  · rfl
  · ext x y
    refine (embedBlock_apply' s U y x).trans (Eq.trans ?_ (embedBlock_apply' s Uᵀ x y).symm)
    exact congrArg (fun z => U (fun j => y (s j)) (fun j => x (s j)) * z) (hc x y)
  · ext x y
    refine (hconj y x).trans (Eq.trans ?_ (embedBlock_apply' s Uᴴ x y).symm)
    exact congrArg (fun z => star (U (fun j => y (s j)) (fun j => x (s j))) * z) (hc x y)
  · ext x y
    exact (hconj x y).trans (embedBlock_apply' s (U.map star) x y).symm

section Accept

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem trace_submatrix_conj₂ {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (A B V ρ E : Matrix J J ℂ) :
    (E.submatrix e e * ((B.submatrix e e * V.submatrix e e * A.submatrix e e) * ρ.submatrix e e *
      (B.submatrix e e * V.submatrix e e * A.submatrix e e)ᴴ)).trace =
      (E * ((B * V * A) * ρ * (B * V * A)ᴴ)).trace := by
  simp only [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Rqc.trace_submatrix_equiv]

private theorem submatrix_symm_self₂ {I J : Type*} (e : I ≃ J) (M : Matrix I I ℂ) :
    (M.submatrix e.symm e.symm).submatrix e e = M := by
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- The acceptance probability of the restricted experiment, for all types of queries. -/
theorem accept_restrictExpQ (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n)
    (U : Matrix (Reg N q) (Reg N q) ℂ) : accept Q₁ Q₂ x (embedBlock s U) = accept Q₁ Q₂ (restrictExp x s) U := by
  have hρ : (restrictExp x s).ρ.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.ρ :=
    submatrix_symm_self₂ (splitEquiv s q α) x.ρ
  have hV : (restrictExp x s).V.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.V :=
    submatrix_symm_self₂ (splitEquiv s q α) x.V
  have hE : (restrictExp x s).E.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.E :=
    submatrix_symm_self₂ (splitEquiv s q α) x.E
  have h := trace_submatrix_conj₂ (splitEquiv s q α)
    (Q₁.apply U ⊗ₖ (1 : Matrix ((OutSite s → Fin q) × α) ((OutSite s → Fin q) × α) ℂ))
    (Q₂.apply U ⊗ₖ (1 : Matrix ((OutSite s → Fin q) × α) ((OutSite s → Fin q) × α) ℂ))
    (restrictExp x s).V (restrictExp x s).ρ (restrictExp x s).E
  rw [← embedBlock_kron s (Q₁.apply U), ← embedBlock_kron s (Q₂.apply U), hρ, hV, hE,
    ← query_embedBlock Q₁, ← query_embedBlock Q₂] at h
  exact congrArg Complex.re h

/-- An integral over the gates depends on the schedule only through its values, not through the form of its length. -/
private theorem integral_congr_length₂ {T : ℕ} (S : Fin T → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ)
    (L : ℕ) (h : L = T) (S' : Fin L → Edge n) (hS : ∀ i, S' i = S (i.cast h)) :
    ∫ g, F (circuit S' g) ∂gateMeasure q L = ∫ g, F (circuit S g) ∂gateMeasure q T := by
  subst h
  obtain rfl : S' = S := funext hS
  rfl

theorem circAccQ_map (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) (S : List (Edge N)) :
    circAccQ Q₁ Q₂ x (S.map (mapEdge s)) = circAccQ Q₁ Q₂ (restrictExp x s) S := by
  have h1 := integral_congr_length₂ (fun i => mapEdge s (S.get i)) (accept Q₁ Q₂ x)
    (S.map (mapEdge s)).length (by rw [List.length_map]) (S.map (mapEdge s)).get
    fun i => by exact List.getElem_map (mapEdge s)
  unfold circAccQ
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
  change accept Q₁ Q₂ x (circuit (fun i => mapEdge s (S.get i)) g) = accept Q₁ Q₂ (restrictExp x s) (circuit S.get g)
  rw [circuit_mapEdge s S.get g, accept_restrictExpQ]

theorem embAccQ_eq (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) :
    embAccQ Q₁ Q₂ x s = haarAccQ Q₁ Q₂ (restrictExp x s) := by
  unfold embAccQ haarAccQ
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    accept_restrictExpQ Q₁ Q₂ x s (U : Matrix (Reg N q) (Reg N q) ℂ))

end Accept

/-! ## The untouched set -/

theorem mean_edges_zero {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 0).mean f = f [] :=
  RandomSchedule.mean_concat_nil f

/-- The first edge of a list of random edges. -/
theorem mean_edges_succ {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (k : ℕ) (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 (k + 1)).mean f = ∑ e, w e * (randomEdges w h0 h1 k).mean fun S => f (e :: S) :=
  RandomSchedule.mean_concat_cons (edgeBlock w h0 h1) (List.replicate k (edgeBlock w h0 h1)) f

/-- **The mean of a function that vanishes on the lists with an edge outside the range of `s`**: `mean_mapEdge` for every
law of the edges. -/
theorem mean_mapEdgeW (s : Fin N ↪ Fin n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (h0' : ∀ e, 0 ≤ restrictW w s e) (h1' : ∑ e, restrictW w s e = 1) (hm : 0 < massIn w s) (k : ℕ) :
    ∀ f : List (Edge n) → ℝ, (∀ S, (∃ e ∈ S, ∀ e', mapEdge s e' ≠ e) → f S = 0) →
      (randomEdges w h0 h1 k).mean f =
        massIn w s ^ k * (randomEdges (restrictW w s) h0' h1' k).mean fun S => f (S.map (mapEdge s)) := by
  have hW : ∀ e' : Edge N, w (mapEdge s e') = massIn w s * restrictW w s e' := fun e' => by
    unfold restrictW
    rw [mul_comm, div_mul_cancel₀ _ hm.ne']
  induction k with
  | zero =>
    intro f _
    have h2 := mean_edges_zero h0' h1' fun S => f (S.map (mapEdge s))
    refine (mean_edges_zero h0 h1 f).trans ?_
    rw [pow_zero, one_mul]
    exact h2.symm
  | succ k ih =>
    intro f hf
    have hR : (randomEdges (restrictW w s) h0' h1' (k + 1)).mean (fun S => f (S.map (mapEdge s))) =
        ∑ e' : Edge N, restrictW w s e' *
          (randomEdges (restrictW w s) h0' h1' k).mean fun S => f (mapEdge s e' :: S.map (mapEdge s)) :=
      mean_edges_succ h0' h1' k fun S => f (S.map (mapEdge s))
    rw [mean_edges_succ h0 h1 k f, hR, sum_mapEdge s, Finset.mul_sum]
    · refine sum_congr rfl fun e' _ => ?_
      have h2 : (randomEdges w h0 h1 k).mean (fun S => f (mapEdge s e' :: S)) =
          massIn w s ^ k *
            (randomEdges (restrictW w s) h0' h1' k).mean fun S => f (mapEdge s e' :: S.map (mapEdge s)) := by
        refine ih (fun S => f (mapEdge s e' :: S)) fun S hS => ?_
        obtain ⟨e, he, h3⟩ := hS
        exact hf _ ⟨e, List.mem_cons_of_mem _ he, h3⟩
      rw [h2, hW e', pow_succ]
      ring
    · intro e he
      have h2 : (randomEdges w h0 h1 k).mean (fun S => f (e :: S)) = (randomEdges w h0 h1 k).mean fun _ => (0 : ℝ) :=
        congrArg (randomEdges w h0 h1 k).mean (funext fun S => hf _ ⟨e, List.mem_cons_self, he⟩)
      rw [h2, RandomSchedule.mean_const, mul_zero]

/-- **The untouched set.** -/
theorem listRestrictionW : ListRestrictionW := by
  intro n N T s w h0 h1 h0' h1' hm f
  have h2 := mean_mapEdgeW s h0 h1 h0' h1' hm T (fun S => if untouched S = (univ.map s)ᶜ then f S else 0)
    fun S hS => ite_eq_right (untouched_ne_of_not_range s hS)
  refine h2.trans (congrArg (fun x => massIn w s ^ T * x) ?_)
  refine congrArg (randomEdges (restrictW w s) h0' h1' T).mean (funext fun S => ?_)
  by_cases hS : untouched S = ∅
  · exact (ite_eq_left ((untouched_map_eq_iff s S).2 hS)).trans (ite_eq_left hS).symm
  · exact (ite_eq_right fun h => hS ((untouched_map_eq_iff s S).1 h)).trans (ite_eq_right hS).symm

/-! ## The advantage -/

theorem mean_untouchedInd_nonpos (X : RandomSchedule N)
    (h0 : X.mean (fun S => if untouched S = ∅ then 0 else 1) = 0) : X.mean untouchedInd ≤ 0 := by
  refine le_trans (b := X.mean fun S => if untouched S = ∅ then 0 else 1) (X.mean_mono fun S => ?_) h0.le
  unfold untouchedInd
  by_cases hS : untouched S = ∅
  · exact le_of_eq (by rw [ite_eq_left (everyTouched_of_untouched hS), ite_eq_left hS])
  · rw [ite_eq_right hS]
    split_ifs <;> norm_num

/-- The difference of the acceptance probabilities is the advantage of the restricted experiment. -/
theorem abs_mean_sub_embAccQ (Q₁ Q₂ : Query) (s : Fin N ↪ Fin n) (X : RandomSchedule N) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    |X.mean (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge s))) - embAccQ Q₁ Q₂ x s| =
      X.advantage Q₁ Q₂ (restrictExp x s) := by
  have h5 : (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge s))) = fun S => circAccQ Q₁ Q₂ (restrictExp x s) S :=
    funext (circAccQ_map Q₁ Q₂ x s)
  rw [h5, embAccQ_eq]
  rfl

/-- **Reduction to the label chain.** -/
theorem restrictSame : RestrictSame := by
  intro n q N s Q₁ Q₂ hq hN hQ X δ h0 h1 h2 α _ _ x
  have : NeZero q := ⟨by omega⟩
  have h3 : X.advantage Q₁ Q₂ (restrictExp x s) ≤ δ + X.mean untouchedInd :=
    advantage_same_le_labelKernel hq hN X Q₁ Q₂ hQ (restrictExp x s) h1 h2
  rw [abs_mean_sub_embAccQ]
  linarith only [h3, mean_untouchedInd_nonpos X h0]

/-- **Reduction to the averaged support chain.** -/
theorem restrictOpposite : RestrictOpposite := by
  intro n q N s Q₁ Q₂ hq hN hQ X δ h0 h1 α _ _ x
  have : NeZero q := ⟨by omega⟩
  have h3 := X.advantage_opposite_le_osc_add hq hN hQ h1 (restrictExp x s)
  rw [abs_mean_sub_embAccQ]
  linarith only [h3, mean_untouchedInd_nonpos X h0]

end StrongDesign.HubGraph

end
