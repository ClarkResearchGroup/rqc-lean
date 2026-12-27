import Misc.Designs.Sharpenings.TorusWeakRel.SetProcess
import Designs.LowerBounds.WeakRelative.Characters

/-!
# From lists of gates to the set process

* `schedAct_layer`: a layer of disjoint gates acts on functions of a set of sites (`WeakRelativeLower.schedAct`) as one
  step of the set process, with the factor `q/(q² + 1)`.
* `schedAct_layers`: a circuit of such layers acts as `run`.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (layerStep)
open StrongDesign.WeakRelativeLower (gateAct schedAct schedAct_cons)
open BlockEquilibration (Crosses eta pullback relabel)

/-! ## One gate and the rest of its layer -/

section Step

variable {V : Type} [DecidableEq V]

private theorem mem_cf {p : V → V} {A : Finset V} {x : V} : x ∈ cf p A ↔ x ∈ A ∧ p x ∉ A := mem_filter

/-- A gate `(u, v)` without conflict can be left out of the layer: `p'` is `p` without this gate. -/
private theorem step_same (c : ℝ) {p p' : V → V} {u v : V} (hu : p u = v) (hv : p v = u) (hu' : p' u = u)
    (hv' : p' v = v) (hx : ∀ x, x ≠ u → x ≠ v → p' x = p x ∧ p x ≠ u ∧ p x ≠ v) {A : Finset V} (hc : u ∈ A ↔ v ∈ A)
    (f : Finset V → ℝ) : layerStep c p f A = layerStep c p' f A := by
  have e : cf p A = cf p' A := by
    ext x
    rw [mem_cf, mem_cf]
    by_cases hxu : x = u
    · rw [hxu, hu, hu']
      tauto
    · by_cases hxv : x = v
      · rw [hxv, hv, hv']
        tauto
      · rw [(hx x hxu hxv).1]
  have hi : ∀ S ⊆ cf p A, S.image p = S.image p' := fun S hS => image_congr fun x hxS => by
    have h := mem_cf.1 (hS (Finset.mem_coe.1 hxS))
    have hxu : x ≠ u := fun h' => by
      rw [h', hu] at h
      exact h.2 (hc.1 h.1)
    have hxv : x ≠ v := fun h' => by
      rw [h', hv] at h
      exact h.2 (hc.2 h.1)
    exact (hx x hxu hxv).1.symm
  rw [step_eq c p, step_eq c p', ← e]
  refine congrArg (fun t : ℝ => c ^ (cf p A).card * t) (sum_congr rfl fun S hS => ?_)
  rw [hi S (mem_powerset.1 hS)]

/-- A gate `(u, v)` with `u ∈ A` and `v ∉ A`: either `u` is removed or `v` is added, and the rest `p'` of the layer
acts on the new set. -/
private theorem step_conflict (c : ℝ) {p p' : V → V} {u v : V} (hu : p u = v) (hu' : p' u = u)
    (hv' : p' v = v) (hx : ∀ x, x ≠ u → x ≠ v → p' x = p x ∧ p x ≠ u ∧ p x ≠ v) {A A1 A2 : Finset V} (hA : u ∈ A)
    (hB : v ∉ A) (h1 : ∀ x, x ∈ A1 ↔ x ∈ A ∧ x ≠ u) (h2 : ∀ x, x ∈ A2 ↔ x ∈ A ∨ x = v) (f : Finset V → ℝ) :
    layerStep c p f A = c * (layerStep c p' f A1 + layerStep c p' f A2) := by
  obtain ⟨C, hC⟩ : ∃ C : Finset V, ∀ x, x ∈ C ↔ x ∈ A ∧ x ≠ u ∧ p x ∉ A :=
    ⟨A.filter fun x => x ≠ u ∧ p x ∉ A, fun x => mem_filter⟩
  have hu0 : u ∉ C := fun h => ((hC u).1 h).2.1 rfl
  have hv0 : v ∉ C := fun h => hB ((hC v).1 h).1
  have hne : ∀ x ∈ A, x ≠ v := fun x h h' => by
    rw [h'] at h
    exact hB h
  have e0 : cf p A = insert u C := by
    ext x
    rw [mem_cf, mem_insert, hC]
    have a : x = u → x ∈ A ∧ p x ∉ A := fun h => by
      rw [h, hu]
      exact ⟨hA, hB⟩
    tauto
  have e1 : cf p' A1 = C := by
    ext x
    simp only [mem_cf, hC, h1]
    by_cases h : x ∈ A ∧ x ≠ u
    · obtain ⟨b, b', _⟩ := hx x h.2 (hne x h.1)
      rw [b]
      tauto
    · tauto
  have e2 : cf p' A2 = C := by
    ext x
    simp only [mem_cf, hC, h2]
    by_cases hxu : x = u
    · refine iff_of_false (fun h => h.2 (Or.inl ?_)) fun h => h.2.1 hxu
      rw [hxu, hu']
      exact hA
    · by_cases hxv : x = v
      · refine iff_of_false (fun h => h.2 (Or.inr ?_)) fun h => hne x h.1 hxv
        rw [hxv]
        exact hv'
      · obtain ⟨b, _, b'⟩ := hx x hxu hxv
        rw [b]
        tauto
  have hi : ∀ S ⊆ C, S.image p' = S.image p := fun S hS => image_congr fun x hxS => by
    have h := (hC x).1 (hS (Finset.mem_coe.1 hxS))
    exact (hx x h.2.1 (hne x h.1)).1
  have t1 : ∑ S ∈ C.powerset, f ((A \ insert u C) ∪ S ∪ S.image p) =
      ∑ S ∈ C.powerset, f ((A1 \ C) ∪ S ∪ S.image p') := by
    have e : A \ insert u C = A1 \ C := by
      ext x
      simp only [mem_sdiff, mem_insert, h1]
      tauto
    refine sum_congr rfl fun S hS => ?_
    rw [e, hi S (mem_powerset.1 hS)]
  have t2 : ∑ S ∈ C.powerset, f ((A \ insert u C) ∪ insert u S ∪ (insert u S).image p) =
      ∑ S ∈ C.powerset, f ((A2 \ C) ∪ S ∪ S.image p') := by
    refine sum_congr rfl fun S hS => ?_
    rw [hi S (mem_powerset.1 hS), image_insert, hu]
    refine congrArg f ?_
    ext x
    have a : x = u → x ∈ A ∧ x ∉ C := fun h => by
      rw [h]
      exact ⟨hA, hu0⟩
    have b : x = v → x ∉ C := fun h => by
      rw [h]
      exact hv0
    simp only [mem_union, mem_sdiff, mem_insert, h2]
    tauto
  rw [step_eq c p f A, step_eq c p' f A1, step_eq c p' f A2, e0, e1, e2, card_insert_of_notMem hu0,
    sum_powerset_insert hu0, t1, t2]
  ring

end Step

/-! ## Layers of gates -/

variable {n : ℕ}

private theorem mem_pullback (A : Finset (Fin n)) (u v x : Fin n) :
    x ∈ pullback A u v ↔ (if x = u then v else x) ∈ A := by
  simp [pullback, relabel, Function.update_apply]

private theorem pullback_same {A : Finset (Fin n)} {u v : Fin n} (h : u ∈ A ↔ v ∈ A) : pullback A u v = A := by
  ext x
  by_cases h' : x = u
  · rw [mem_pullback, ite_eq_left h', h']
    exact h.symm
  · rw [mem_pullback, ite_eq_right h']

private theorem pullback_out {A : Finset (Fin n)} {u v : Fin n} (hv : v ∉ A) (x : Fin n) :
    x ∈ pullback A u v ↔ x ∈ A ∧ x ≠ u := by
  by_cases h' : x = u
  · rw [mem_pullback, ite_eq_left h']
    exact iff_of_false hv fun h => h.2 h'
  · rw [mem_pullback, ite_eq_right h']
    exact ⟨fun h => ⟨h, h'⟩, fun h => h.1⟩

private theorem pullback_in {A : Finset (Fin n)} {u v : Fin n} (hu : u ∈ A) (x : Fin n) :
    x ∈ pullback A v u ↔ x ∈ A ∨ x = v := by
  by_cases h' : x = v
  · rw [mem_pullback, ite_eq_left h']
    exact iff_of_true hu (Or.inr h')
  · rw [mem_pullback, ite_eq_right h']
    exact ⟨Or.inl, fun h => h.resolve_right h'⟩

private theorem schedAct_layer_aux {q : ℝ} (f : Finset (Fin n) → ℝ) : ∀ G : List (Edge n), G.Pairwise GateDisjoint →
    ∀ p : Fin n → Fin n, (∀ e ∈ G, p e.1.1 = e.1.2 ∧ p e.1.2 = e.1.1) →
      (∀ x, (∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2) → p x = x) → schedAct q G f = layerStep (q / (q ^ 2 + 1)) p f
  | [], _, p, _, h2 => by
    funext A
    have h : cf p A = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h3 := mem_cf.1 hx
      rw [h2 x (by simp)] at h3
      exact h3.2 h3.1
    rw [step_eq, h]
    simp [schedAct]
  | e :: G, hG, p, h1, h2 => by
    obtain ⟨hG1, hG2⟩ := List.pairwise_cons.1 hG
    obtain ⟨hu, hv⟩ := h1 e List.mem_cons_self
    obtain ⟨p', hpe, hpo⟩ : ∃ p' : Fin n → Fin n, (∀ x, x = e.1.1 ∨ x = e.1.2 → p' x = x) ∧
        ∀ x, ¬(x = e.1.1 ∨ x = e.1.2) → p' x = p x :=
      ⟨fun x => if x = e.1.1 ∨ x = e.1.2 then x else p x, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
    have hu' : p' e.1.1 = e.1.1 := hpe _ (Or.inl rfl)
    have hv' : p' e.1.2 = e.1.2 := hpe _ (Or.inr rfl)
    have hgp : ∀ g ∈ G, p' g.1.1 = p g.1.1 ∧ p' g.1.2 = p g.1.2 := fun g hg =>
      ⟨hpo _ (not_or.2 ⟨(hG1 g hg).1.symm, (hG1 g hg).2.2.1.symm⟩),
        hpo _ (not_or.2 ⟨(hG1 g hg).2.1.symm, (hG1 g hg).2.2.2.symm⟩)⟩
    -- the gates of the rest do not touch the ends of `e`
    have hx : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → p' x = p x ∧ p x ≠ e.1.1 ∧ p x ≠ e.1.2 := fun x hxu hxv => by
      refine ⟨hpo x (not_or.2 ⟨hxu, hxv⟩), ?_⟩
      by_cases h : ∀ g ∈ G, x ≠ g.1.1 ∧ x ≠ g.1.2
      · have h3 : p x = x := h2 x fun g hg => by
          rcases List.mem_cons.1 hg with hge | hg'
          · rw [hge]
            exact ⟨hxu, hxv⟩
          · exact h g hg'
        rw [h3]
        exact ⟨hxu, hxv⟩
      · obtain ⟨g, hg, hxg⟩ : ∃ g ∈ G, x = g.1.1 ∨ x = g.1.2 := by
          by_contra hno
          exact h fun g hg => ⟨fun h' => hno ⟨g, hg, Or.inl h'⟩, fun h' => hno ⟨g, hg, Or.inr h'⟩⟩
        obtain ⟨g1, g2⟩ := h1 g (List.mem_cons_of_mem _ hg)
        rcases hxg with hxg | hxg
        · rw [hxg, g1]
          exact ⟨(hG1 g hg).2.1.symm, (hG1 g hg).2.2.2.symm⟩
        · rw [hxg, g2]
          exact ⟨(hG1 g hg).1.symm, (hG1 g hg).2.2.1.symm⟩
    have ih : schedAct q G f = layerStep (q / (q ^ 2 + 1)) p' f := by
      refine schedAct_layer_aux f G hG2 p' (fun g hg => ?_) fun x hxG => ?_
      · rw [(hgp g hg).1, (hgp g hg).2]
        exact h1 g (List.mem_cons_of_mem _ hg)
      · by_cases h : x = e.1.1 ∨ x = e.1.2
        · exact hpe x h
        · refine (hpo x h).trans (h2 x fun g hg => ?_)
          rcases List.mem_cons.1 hg with hge | hg'
          · rw [hge]
            exact not_or.1 h
          · exact hxG g hg'
    funext A
    rw [schedAct_cons, ih]
    unfold gateAct
    by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · have hcr : ¬ Crosses A (e.1.1, e.1.2) := fun h => h hc
      rw [ite_eq_right hcr, pullback_same hc, pullback_same hc.symm, step_same _ hu hv hu' hv' hx hc f]
      ring
    · have hcr : Crosses A (e.1.1, e.1.2) := hc
      rw [ite_eq_left hcr]
      by_cases ha : e.1.1 ∈ A
      · have hb : e.1.2 ∉ A := fun h => hc (iff_of_true ha h)
        rw [step_conflict _ hu hu' hv' hx ha hb (pullback_out hb) (pullback_in ha) f]
        unfold eta
        ring
      · have hb : e.1.2 ∈ A := by_contra fun h => hc (iff_of_false ha h)
        have hx' : ∀ x, x ≠ e.1.2 → x ≠ e.1.1 → p' x = p x ∧ p x ≠ e.1.2 ∧ p x ≠ e.1.1 := fun x hxv hxu =>
          ⟨(hx x hxu hxv).1, (hx x hxu hxv).2.2, (hx x hxu hxv).2.1⟩
        rw [step_conflict _ hv hv' hu' hx' hb ha (pullback_out ha) (pullback_in hb) f]
        unfold eta
        ring

/-- A layer of disjoint gates is one step of the set process, if `p` exchanges the ends of each gate and fixes the other
sites. -/
theorem schedAct_layer {n : ℕ} {q : ℝ} {G : List (Edge n)} (hG : G.Pairwise GateDisjoint) {p : Fin n → Fin n}
    (h1 : ∀ e ∈ G, p e.1.1 = e.1.2 ∧ p e.1.2 = e.1.1) (h2 : ∀ x, (∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2) → p x = x)
    (f : Finset (Fin n) → ℝ) : schedAct q G f = layerStep (q / (q ^ 2 + 1)) p f :=
  schedAct_layer_aux f G hG p h1 h2

/-- All layers of a circuit. -/
theorem schedAct_layers {n : ℕ} {q : ℝ} (lay : ℕ → List (Edge n)) (p : ℕ → Fin n → Fin n)
    (h : ∀ t, (lay t).Pairwise GateDisjoint ∧ (∀ e ∈ lay t, p t e.1.1 = e.1.2 ∧ p t e.1.2 = e.1.1) ∧
      ∀ x, (∀ e ∈ lay t, x ≠ e.1.1 ∧ x ≠ e.1.2) → p t x = x) (l : List ℕ) (f : Finset (Fin n) → ℝ) :
    schedAct q (l.flatMap lay) f = run (q / (q ^ 2 + 1)) (l.map p) f := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h1 : schedAct q (lay t ++ l.flatMap lay) f = schedAct q (lay t) (schedAct q (l.flatMap lay) f) := by
      unfold schedAct
      rw [List.foldr_append]
    have h2 : run (q / (q ^ 2 + 1)) (p t :: l.map p) f =
        layerStep (q / (q ^ 2 + 1)) (p t) (run (q / (q ^ 2 + 1)) (l.map p) f) := rfl
    rw [List.flatMap_cons, List.map_cons, h1, h2, ih]
    exact schedAct_layer (h t).1 (h t).2.1 (h t).2.2 _

end StrongDesign.TorusWeak

end
