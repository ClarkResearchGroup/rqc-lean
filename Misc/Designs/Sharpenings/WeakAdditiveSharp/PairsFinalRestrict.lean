import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsDefs

/-!
# Random pairs without one-site gates: the reduction to the label chain on a part of the sites

A circuit whose gates act on the sites `s : Fin N ↪ Fin n` is the circuit on `N` sites, tensored with the identity on the
other sites. In an experiment on `n` sites the other sites can be given to the memory. This turns the experiment into one on
`N` sites (`restrictExp`), and `advantage_same_le_labelKernel` applies to it.

## Main results

* `embedBlock_mul`, `embedBlock_one`, `embedBlock_mem_unitary`, `continuous_embedBlock`: `U ↦ embedBlock s U` is a
  continuous homomorphism of the unitary groups.
* `circuit_mapEdge`: the circuit of the gates `mapEdge s (S i)` is `embedBlock s` of the circuit of the gates `S i`.
* `accept_restrictExp`: the acceptance probability of the restricted experiment.
* **`restrictedAdvantage : RestrictedAdvantage`**.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

open private mem_untouched from Designs.Weak.Relative.SecondMoments.ChannelComparison

variable {n N q : ℕ}

/-! ## Operators on a part of the sites -/

section Embed

variable (s : Fin N ↪ Fin n)

private theorem mem_range_iff (k : Fin n) : k ∈ univ.map s ↔ ∃ j, s j = k := by
  simp

theorem embedBlock_mul (U V : Matrix (Reg N q) (Reg N q) ℂ) :
    embedBlock s (U * V) = embedBlock s U * embedBlock s V := by
  rw [embedBlock_eq_embedRegion s (mem_range_iff s) U, embedBlock_eq_embedRegion s (mem_range_iff s) V,
    embedBlock_eq_embedRegion s (mem_range_iff s) (U * V), embedRegion_mul]
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem embedBlock_one : embedBlock s (1 : Matrix (Reg N q) (Reg N q) ℂ) = 1 := by
  rw [embedBlock_eq_embedRegion s (mem_range_iff s), Matrix.reindex_apply, Matrix.submatrix_one_equiv, embedRegion_one]

theorem embedBlock_mem_unitary {U : Matrix (Reg N q) (Reg N q) ℂ} (hU : U ∈ unitary (Matrix (Reg N q) (Reg N q) ℂ)) :
    embedBlock s U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [embedBlock_eq_embedRegion s (mem_range_iff s)]
  exact embedRegion_mem_unitary _ (Rqc.reindex_mem_unitary _ hU)

theorem continuous_embedBlock : Continuous fun U : Matrix (Reg N q) (Reg N q) ℂ => embedBlock s U := by
  refine continuous_matrix fun x y => ?_
  change Continuous fun U : Matrix (Reg N q) (Reg N q) ℂ =>
    if ∀ o : OutSite s, x o.1 = y o.1 then U (fun j => x (s j)) (fun j => y (s j)) else 0
  exact Continuous.if_const _ (continuous_id.matrix_elem _ _) continuous_const

theorem continuous_embedBlock_haar :
    Continuous fun U : UG (Reg N q) => embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ) :=
  (continuous_embedBlock s).comp continuous_subtype_val

/-- `U ↦ embedBlock s U` as a homomorphism of monoids. -/
private def embedHom : Matrix (Reg N q) (Reg N q) ℂ →* Matrix (Reg n q) (Reg n q) ℂ where
  toFun := embedBlock s
  map_one' := embedBlock_one s
  map_mul' := embedBlock_mul s

/-- The circuit of gates on the sites `s`. -/
theorem circuit_mapEdge {L : ℕ} (S : Fin L → Edge N) (g : Fin L → UG (Fin q × Fin q)) :
    circuit (fun i => mapEdge s (S i)) g = embedBlock s (circuit S g) := by
  have h1 : (fun k => embedGate (mapEdge s (S k)) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      embedHom (q := q) s ∘ fun k => embedGate (S k) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
    funext fun k => embedGate_mapEdge_eq s (S k) _
  change (List.ofFn fun k => embedGate (mapEdge s (S k))
      (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).reverse.prod =
    embedHom (q := q) s (List.ofFn fun k => embedGate (S k) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).reverse.prod
  rw [h1, map_list_prod, List.map_reverse, List.map_ofFn]

end Embed

/-! ## The restricted experiment -/

/-- The equality test on the enlarged memory, assembled by hand as in `PathBlockRegister.lean`. -/
local instance instDecidableEqMemory (s : Fin N ↪ Fin n) (q : ℕ) (α : Type) [DecidableEq α] :
    DecidableEq ((OutSite s → Fin q) × α) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

section Restrict

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The sites outside `s` are given to the memory. -/
def splitEquiv (s : Fin N ↪ Fin n) (q : ℕ) (α : Type) :
    Reg n q × α ≃ Reg N q × ((OutSite s → Fin q) × α) :=
  ((siteEquiv (q := q) s).prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc _ _ _)

omit [Fintype α] [DecidableEq α] in
theorem splitEquiv_apply (s : Fin N ↪ Fin n) (a : Reg n q × α) :
    splitEquiv s q α a = (fun j => a.1 (s j), (fun o => a.1 o.1, a.2)) := rfl

omit [Fintype α] in
/-- `U` on the sites `s` and the identity on the memory, in the two forms. -/
theorem embedBlock_kron (s : Fin N ↪ Fin n) (U : Matrix (Reg N q) (Reg N q) ℂ) :
    embedBlock s U ⊗ₖ (1 : Matrix α α ℂ) =
      (U ⊗ₖ (1 : Matrix ((OutSite s → Fin q) × α) ((OutSite s → Fin q) × α) ℂ)).submatrix
        (splitEquiv s q α) (splitEquiv s q α) := by
  ext ⟨x, c⟩ ⟨y, d⟩
  change embedBlock s U x y * (1 : Matrix α α ℂ) c d = U (fun j => x (s j)) (fun j => y (s j)) *
    (1 : Matrix ((OutSite s → Fin q) × α) ((OutSite s → Fin q) × α) ℂ)
      ((fun o : OutSite s => x o.1), c) ((fun o : OutSite s => y o.1), d)
  rw [embedBlock_apply', mul_assoc]
  congr 1
  by_cases h1 : ∀ o : OutSite s, x o.1 = y o.1
  · rw [ite_eq_left h1, one_mul]
    have h2 : (fun o : OutSite s => x o.1) = fun o : OutSite s => y o.1 := funext h1
    rw [h2]
    by_cases h3 : c = d
    · subst h3
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have h4 : ((fun o : OutSite s => y o.1), c) ≠ ((fun o : OutSite s => y o.1), d) := fun h =>
        h3 (congrArg Prod.snd h)
      rw [Matrix.one_apply_ne h3, Matrix.one_apply_ne h4]
  · have h4 : ((fun o : OutSite s => x o.1), c) ≠ ((fun o : OutSite s => y o.1), d) := fun h =>
      h1 (congrFun (congrArg Prod.fst h))
    rw [ite_eq_right h1, zero_mul, Matrix.one_apply_ne h4]

/-- The experiment on the sites `s`, with the other sites in the memory. -/
def restrictExp (x : Experiment n q α) (s : Fin N ↪ Fin n) : Experiment N q ((OutSite s → Fin q) × α) where
  ρ := x.ρ.submatrix (splitEquiv s q α).symm (splitEquiv s q α).symm
  ρ_psd := x.ρ_psd.submatrix _
  ρ_trace := (Rqc.trace_submatrix_equiv x.ρ (splitEquiv s q α).symm).trans x.ρ_trace
  V := x.V.submatrix (splitEquiv s q α).symm (splitEquiv s q α).symm
  V_unitary := Rqc.reindex_mem_unitary (splitEquiv s q α) x.V_unitary
  E := x.E.submatrix (splitEquiv s q α).symm (splitEquiv s q α).symm
  E_psd := x.E_psd.submatrix _
  E_le_one := by
    have e : (1 : Matrix (Reg N q × ((OutSite s → Fin q) × α)) (Reg N q × ((OutSite s → Fin q) × α)) ℂ) -
        x.E.submatrix (splitEquiv s q α).symm (splitEquiv s q α).symm =
        (1 - x.E).submatrix (splitEquiv s q α).symm (splitEquiv s q α).symm := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    rw [e]
    exact x.E_le_one.submatrix _

private theorem trace_submatrix_conj {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (A V ρ E : Matrix J J ℂ) :
    (E.submatrix e e * ((A.submatrix e e * V.submatrix e e * A.submatrix e e) * ρ.submatrix e e *
      (A.submatrix e e * V.submatrix e e * A.submatrix e e)ᴴ)).trace =
      (E * ((A * V * A) * ρ * (A * V * A)ᴴ)).trace := by
  simp only [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Rqc.trace_submatrix_equiv]

private theorem submatrix_symm_self {I J : Type*} (e : I ≃ J) (M : Matrix I I ℂ) :
    (M.submatrix e.symm e.symm).submatrix e e = M := by
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **The restricted experiment** has the acceptance probabilities of `x` for the unitaries on the sites `s`. -/
theorem accept_restrictExp (x : Experiment n q α) (s : Fin N ↪ Fin n) (U : Matrix (Reg N q) (Reg N q) ℂ) :
    accept Query.fwd Query.fwd x (embedBlock s U) = accept Query.fwd Query.fwd (restrictExp x s) U := by
  have hρ : (restrictExp x s).ρ.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.ρ :=
    submatrix_symm_self (splitEquiv s q α) x.ρ
  have hV : (restrictExp x s).V.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.V :=
    submatrix_symm_self (splitEquiv s q α) x.V
  have hE : (restrictExp x s).E.submatrix (splitEquiv s q α) (splitEquiv s q α) = x.E :=
    submatrix_symm_self (splitEquiv s q α) x.E
  have h := trace_submatrix_conj (splitEquiv s q α)
    (U ⊗ₖ (1 : Matrix ((OutSite s → Fin q) × α) ((OutSite s → Fin q) × α) ℂ))
    (restrictExp x s).V (restrictExp x s).ρ (restrictExp x s).E
  rw [← embedBlock_kron, hρ, hV, hE] at h
  exact congrArg Complex.re h

theorem embAcc_eq (x : Experiment n q α) (s : Fin N ↪ Fin n) : embAcc x s = haarAcc (restrictExp x s) := by
  unfold embAcc haarAcc
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    accept_restrictExp x s (U : Matrix (Reg N q) (Reg N q) ℂ))

/-- An integral over the gates depends on the schedule only through its values, not through the form of its length. -/
private theorem integral_congr_length {T : ℕ} (S : Fin T → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ)
    (L : ℕ) (h : L = T) (S' : Fin L → Edge n) (hS : ∀ i, S' i = S (i.cast h)) :
    ∫ g, F (circuit S' g) ∂gateMeasure q L = ∫ g, F (circuit S g) ∂gateMeasure q T := by
  subst h
  obtain rfl : S' = S := funext hS
  rfl

theorem circAcc_map (x : Experiment n q α) (s : Fin N ↪ Fin n) (S : List (Edge N)) :
    circAcc x (S.map (mapEdge s)) = circAcc (restrictExp x s) S := by
  have h1 := integral_congr_length (fun i => mapEdge s (S.get i)) (accept Query.fwd Query.fwd x)
    (S.map (mapEdge s)).length (by rw [List.length_map]) (S.map (mapEdge s)).get
    fun i => by first | exact List.getElem_map (mapEdge s) | simp
  unfold circAcc
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
  change accept Query.fwd Query.fwd x (circuit (fun i => mapEdge s (S.get i)) g) =
    accept Query.fwd Query.fwd (restrictExp x s) (circuit S.get g)
  rw [circuit_mapEdge s S.get g, accept_restrictExp]

end Restrict

/-! ## The advantage -/

theorem everyTouched_of_untouched {S : List (Edge n)} (h : untouched S = ∅) : EveryTouched S.get := by
  intro k
  by_contra hc
  have h1 : k ∈ untouched S := by
    refine mem_untouched.2 fun e he => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
    refine ⟨fun h2 => hc ⟨i, Or.inl ?_⟩, fun h2 => hc ⟨i, Or.inr ?_⟩⟩
    · rw [hi]
      exact h2
    · rw [hi]
      exact h2
  rw [h] at h1
  exact Finset.notMem_empty k h1

/-- **The reduction to the label chain on a part of the sites.** -/
theorem restrictedAdvantage : RestrictedAdvantage := by
  intro n q N s hq hN X δ h0 h1 h2 α _ _ x
  haveI : NeZero q := ⟨by omega⟩
  have h3 := advantage_same_le_labelKernel hq hN X Query.fwd Query.fwd rfl (restrictExp x s) h1 h2
  have h4 : |X.mean (fun S => circAcc x (S.map (mapEdge s))) - embAcc x s| =
      X.advantage Query.fwd Query.fwd (restrictExp x s) := by
    have h5 : (fun S => circAcc x (S.map (mapEdge s))) = fun S => circAcc (restrictExp x s) S :=
      funext (circAcc_map x s)
    rw [h5, embAcc_eq]
    rfl
  rw [h4]
  refine h3.trans ?_
  rw [add_le_iff_nonpos_right]
  refine le_trans (b := X.mean fun S => if untouched S = ∅ then 0 else 1) (X.mean_mono fun S => ?_) h0.le
  by_cases hS : untouched S = ∅
  · exact le_of_eq (by rw [ite_eq_left (everyTouched_of_untouched hS), ite_eq_left hS])
  · rw [ite_eq_right hS]
    split_ifs <;> norm_num

end StrongDesign.WeakPairs

end
