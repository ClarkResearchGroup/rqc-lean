import Misc.Designs.Sharpenings.StrongAdditiveUniform.LightCone

/-!
# From disjoint light cones to disjoint positive operators

For a fixed list of gates, the evolved product of one-site operators is bounded by a product of positive operators on the
disjoint light cones of the good sites. This step is the same for every random circuit.

## Main results

* `posSemidef_prod_sub_of_cones`: the good sites factor, and the bad sites cost at most `1`;
* `exists_cone_effects`: the form that `ConeLaw` asks for, where the own site of every cone is removed.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd ApproxDesign

variable {n q p p' : ℕ}

theorem siteProd_smul (c : ℝ) (S : Finset (Fin n)) (g : Fin n → SecOp n q p p' Unit) :
    siteProd S (fun i => c • g i) = c ^ S.card • siteProd S g := by
  have h : ∀ l : List (Fin n), (l.map fun i => c • g i).prod = c ^ l.length • (l.map g).prod := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul]
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, List.length_cons, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, pow_succ']
  have h1 := h S.toList
  rw [Finset.length_toList] at h1
  exact h1

/-- **The good sites factor**, and the bad sites cost at most `1`. `C i` is the cone of the site `i` for the list `l`. -/
theorem posSemidef_prod_sub_of_cones (hq : 1 ≤ q) {l : List (Edge n)} {B bad : Finset (Fin n)} (hbB : bad ⊆ B)
    {C : Fin n → Finset (Fin n)} {E g : Fin n → SecOp n q p p' Unit} (hE : ∀ i ∈ B, SiteTester n q p p' i (E i))
    (hmul : ∀ i ∈ B \ bad, ∀ U ⊆ B, i ∉ U →
      chanList p p' Unit l (E i * siteProd U E) = chanList p p' Unit l (E i) * chanList p p' Unit l (siteProd U E))
    (hact : ∀ i ∈ B \ bad, ActsOn p p' Unit (C i) (chanList p p' Unit l (E i)))
    (hdis : ∀ i ∈ B \ bad, ∀ j ∈ B \ bad, j ≠ i → Disjoint (C i) (C j))
    (hg : ∀ i ∈ B \ bad, (g i).PosSemidef ∧ ActsOn p p' Unit (C i) (g i) ∧
      (g i - chanList p p' Unit l (E i) * (chanList p p' Unit l (E i))ᴴ).PosSemidef) :
    (siteProd (B \ bad) g - chanList p p' Unit l (siteProd B E) * (chanList p p' Unit l (siteProd B E))ᴴ).PosSemidef := by
  have hEc : ∀ a ∈ B, ∀ b ∈ B, Commute (E a) (E b) :=
    commute_of_acts (C := fun i => {i}) (fun i hi => (hE i hi).acts) fun i _ j _ hji => Finset.disjoint_singleton.2 hji.symm
  have hgc : ∀ a ∈ B \ bad, ∀ b ∈ B \ bad, Commute (g a) (g b) := commute_of_acts (C := C) (fun i hi => (hg i hi).2.1) hdis
  have key : ∀ S : Finset (Fin n), S ⊆ B \ bad → (siteProd S g).PosSemidef ∧
      (siteProd S g - chanList p p' Unit l (siteProd (S ∪ bad) E) *
        (chanList p p' Unit l (siteProd (S ∪ bad) E))ᴴ).PosSemidef := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [siteProd_empty, Finset.empty_union]
      exact ⟨Matrix.PosSemidef.one, contr_chanList _ (contr_siteProd fun i hi => (hE i (hbB hi)).contr)⟩
    | insert i S hiS ih =>
      intro hS
      have hiG : i ∈ B \ bad := hS (Finset.mem_insert_self i S)
      have hSG : S ⊆ B \ bad := fun a ha => hS (Finset.mem_insert_of_mem ha)
      obtain ⟨hG0, hG1⟩ := ih hSG
      have hiB : i ∈ B := (Finset.mem_sdiff.1 hiG).1
      obtain ⟨g0, ga, g1⟩ := hg i hiG
      have hiU : i ∉ S ∪ bad := fun h => (Finset.mem_union.1 h).elim hiS (Finset.mem_sdiff.1 hiG).2
      have hUB : S ∪ bad ⊆ B := Finset.union_subset (fun a ha => (Finset.mem_sdiff.1 (hSG ha)).1) hbB
      have hIB : insert i (S ∪ bad) ⊆ B := Finset.insert_subset hiB hUB
      obtain ⟨A, hA⟩ : ∃ A, A = chanList p p' Unit l (E i) := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = chanList p p' Unit l (siteProd (S ∪ bad) E) := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = siteProd S g := ⟨_, rfl⟩
      rw [← hA] at g1
      rw [← hG] at hG0
      rw [← hG, ← hT] at hG1
      have e1 : siteProd (insert i S) g = g i * G := by
        rw [hG]
        exact siteProd_insert hiS fun a ha b hb => hgc a (hS ha) b (hS hb)
      have e2 : siteProd (insert i S ∪ bad) E = E i * siteProd (S ∪ bad) E := by
        rw [Finset.insert_union]
        exact siteProd_insert hiU fun a ha b hb => hEc a (hIB ha) b (hIB hb)
      have e3 : chanList p p' Unit l (siteProd (insert i S ∪ bad) E) = A * T := by
        rw [hT, hA, e2]
        exact hmul i hiG _ hUB hiU
      -- the product of the other operators commutes with the operators on the cone of `i`
      have hGa : ActsOn p p' Unit (S.biUnion C) G := by
        rw [hG]
        exact actsOn_siteProd hq fun j hj => actsOn_mono hq (Finset.subset_biUnion_of_mem C hj) (hg j (hSG hj)).2.1
      have hdS : Disjoint (C i) (S.biUnion C) := by
        refine Finset.disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv'
        exact Finset.disjoint_left.1 (hdis i hiG j (hSG hj) fun h => hiS (by rw [← h]; exact hj)) hv hvj
      have hAa : ActsOn p p' Unit (C i) A := by
        rw [hA]
        exact hact i hiG
      have hAa' := actsOn_conjTranspose hq hAa
      have c1 : Commute (g i) G := ActsOn.commute_of_disjoint hdS ga hGa
      have c2 : Commute Aᴴ G := ActsOn.commute_of_disjoint hdS hAa' hGa
      have c3 : Commute (A * Aᴴ) G := ActsOn.commute_of_disjoint hdS (actsOn_mul hq hAa hAa') hGa
      have h1 : ((g i - A * Aᴴ) * G).PosSemidef := Rqc.posSemidef_mul_of_commute g1 hG0 (c1.sub_left c3)
      have h2 := hG1.mul_mul_conjTranspose_same A
      have e4 : g i * G - A * T * (A * T)ᴴ = (g i - A * Aᴴ) * G + A * (G - T * Tᴴ) * Aᴴ := by
        have e5 : A * (G - T * Tᴴ) * Aᴴ = A * Aᴴ * G - A * T * (A * T)ᴴ := by
          have e6 : A * Aᴴ * G = A * G * Aᴴ := by rw [Matrix.mul_assoc, c2.eq, Matrix.mul_assoc]
          rw [e6, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
        rw [e5, Matrix.sub_mul, sub_add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [e1]
        exact Rqc.posSemidef_mul_of_commute g0 hG0 c1
      · rw [e1, e3, e4]
        exact h1.add h2
  have h := (key (B \ bad) (Finset.Subset.refl _)).2
  rw [Finset.sdiff_union_of_subset hbB] at h
  exact h

/-- **From cones to disjoint positive operators.** The own site of every cone is removed. -/
theorem exists_cone_effects (hq : 1 ≤ q) {l : List (Edge n)} {B bad : Finset (Fin n)} (hbB : bad ⊆ B)
    {C : Fin n → Finset (Fin n)} {E : Fin n → SecOp n q p p' Unit} (hE : ∀ i ∈ B, SiteTester n q p p' i (E i))
    (hmul : ∀ i ∈ B \ bad, ∀ U ⊆ B, i ∉ U →
      chanList p p' Unit l (E i * siteProd U E) = chanList p p' Unit l (E i) * chanList p p' Unit l (siteProd U E))
    (hact : ∀ i ∈ B \ bad, ActsOn p p' Unit (C i) (chanList p p' Unit l (E i)))
    (hdis : ∀ i ∈ B \ bad, ∀ j ∈ B, j ≠ i → Disjoint (C i) (C j)) (hself : ∀ i ∈ B, i ∈ C i) {b : ℕ}
    (hb : ∀ i ∈ B \ bad, (C i).card ≤ b) {κ : ℝ}
    (hκ : ∀ i ∈ B \ bad, hsN (chanList p p' Unit l (E i)) ≤ κ * Fintype.card (PReg n q p p' × Unit)) :
    ∃ (g : Fin n → SecOp n q p p' Unit) (W : Fin n → Finset (Fin n)),
      (∀ i ∈ B \ bad, (g i).PosSemidef ∧ (1 - g i).PosSemidef ∧ ActsOn p p' Unit (W i) (g i) ∧ (W i).card ≤ b ∧
        Disjoint (W i) B ∧ (g i).trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) ∧
      (∀ i ∈ B \ bad, ∀ j ∈ B \ bad, i ≠ j → Disjoint (W i) (W j)) ∧
      ((q : ℝ) ^ (2 * (p + p') * (B \ bad).card) • siteProd (B \ bad) g -
        chanList p p' Unit l (siteProd B E) * (chanList p p' Unit l (siteProd B E))ᴴ).PosSemidef := by
  obtain ⟨A, hA⟩ : ∃ A : Fin n → SecOp n q p p' Unit, ∀ i, A i = chanList p p' Unit l (E i) := ⟨_, fun _ => rfl⟩
  have hF := fun i : Fin n => isCondExp_depW (q := q) (p := p) (p' := p') hq ({i} : Finset (Fin n))
  have hAA : ∀ i, (A i * (A i)ᴴ).PosSemidef := fun i => posSemidef_self_mul_conjTranspose _
  have hAct : ∀ i ∈ B \ bad, ActsOn p p' Unit (C i) (A i * (A i)ᴴ) := fun i hi => by
    have h := hact i hi
    rw [← hA] at h
    exact actsOn_mul hq h (actsOn_conjTranspose hq h)
  have hgA : ∀ i ∈ B \ bad, ActsOn p p' Unit ((C i).erase i) (depW {i} (A i * (A i)ᴴ)) := fun i hi =>
    actsOn_depW hq (fun _ hv hvi => Finset.mem_erase.2 ⟨fun h => hvi (Finset.mem_singleton.2 h), hv⟩) (hAct i hi)
  refine ⟨fun i => depW {i} (A i * (A i)ᴴ), fun i => (C i).erase i, fun i hi => ⟨?_, ?_, hgA i hi, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hF i).posSemidef _ (hAA i)
  · have h1 : (1 - A i * (A i)ᴴ).PosSemidef := by
      rw [hA]
      exact contr_chanList l (hE i (Finset.mem_sdiff.1 hi).1).contr
    have h2 := (hF i).posSemidef _ h1
    rwa [map_sub, (hF i).map_one] at h2
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (hb i hi)
  · refine Finset.disjoint_left.2 fun v hv hvB => ?_
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    exact Finset.disjoint_left.1 (hdis i hi v hvB hv1) hv2 (hself v hvB)
  · have h1 := hκ i hi
    have h2 : hsN (A i) = (A i * (A i)ᴴ).trace.re := congrArg Complex.re (trace_mul_comm _ _)
    rw [← hA, h2] at h1
    show (depW {i} (A i * (A i)ᴴ)).trace.re ≤ _
    rw [(hF i).trace]
    exact h1
  · intro i hi j hj hij
    exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (Finset.disjoint_of_subset_right
      (Finset.erase_subset _ _) (hdis i hi j (Finset.mem_sdiff.1 hj).1 hij.symm))
  · have h := posSemidef_prod_sub_of_cones hq hbB (C := C)
      (g := fun i => (q : ℝ) ^ (2 * (p + p')) • depW {i} (A i * (A i)ᴴ)) hE hmul hact
      (fun i hi j hj => hdis i hi j (Finset.mem_sdiff.1 hj).1) fun i hi => ⟨?_, ?_, ?_⟩
    · rw [siteProd_smul, ← pow_mul] at h
      exact h
    · exact ((hF i).posSemidef _ (hAA i)).smul (by positivity)
    · have h1 := (actsOn_iff_depW hq).1 (actsOn_mono hq (Finset.erase_subset i (C i)) (hgA i hi))
      refine (actsOn_iff_depW hq).2 ?_
      rw [LinearMap.map_smul_of_tower, h1]
    · rw [← hA]
      exact posSemidef_index_depW hq i (hAA i)

end StrongKDesign.UnifAdd

end
