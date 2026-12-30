import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Misc.Designs.Sharpenings.HubCircuit.ActiveChain
import Misc.Designs.Sharpenings.HubCircuit.ActiveHub
import Misc.Designs.Sharpenings.HubCircuit.AssemblyCircuit
import Misc.Designs.Sharpenings.HubCircuit.LabelChain
import Misc.Designs.Sharpenings.HubCircuit.LabelHub
import Misc.Designs.Sharpenings.HubCircuitSmall.CellRun
import Misc.Designs.Sharpenings.HubCircuitSmall.Count
import Misc.Designs.Sharpenings.HubCircuitSmall.HubMatchings

/-!
# The hub circuit: a good choice of the matchings gives a strong 2-design

As lists of gates on (cell, slot), the circuit and its reverse act like
`cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ M ++ hubPart r.reverse ++ Rest`, the form that `activeHub` and `labelHub`
(`Misc/Designs/Sharpenings/HubCircuit`) treat.

## Main results

* `good_circuit`: if the matchings scramble the hub, the cells are scrambled and the middle mixes, then the circuit is a strong
  2-design.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit (PairChain run run_append MixesActive MixesParity MidMixes SiteSweep Site Slot Hub activeChain labelChain
  cellPart hubPart pairs cubeSched hubErr activeHub labelHub activeReduction labelReduction)
open StrongKDesign (matchSched)
open ApproxDesign (IsStrongDesign circuitLaw)

theorem mixesActive_congr {V : Type} [DecidableEq V] {C : PairChain} {S S' : List (V × V)} {z : ℝ}
    (h : ∀ f, run C S f = run C S' f) (hm : MixesActive C S' z) : MixesActive C S z := by
  intro f hf x y hx hy
  rw [h f]
  exact hm f hf x y hx hy

theorem mixesParity_congr {V : Type} [DecidableEq V] [Fintype V] {C : PairChain} {S S' : List (V × V)} {z : ℝ}
    (h : ∀ f, run C S f = run C S' f) (hm : MixesParity C S' z) : MixesParity C S z := by
  intro f hf x y hxy
  rw [h f]
  exact hm f hf x y hxy

/-- Replacing the gates `K` by gates that act in the same way. -/
theorem run_replace {V : Type} [DecidableEq V] {C : PairChain} {K K' : List (V × V)} (h : ∀ f, run C K f = run C K' f)
    (H M H' Rest : List (V × V)) (f : (V → Bool) → ℝ) :
    run C (K ++ H ++ K ++ H ++ M ++ H' ++ Rest) f = run C (K' ++ H ++ K' ++ H ++ M ++ H' ++ Rest) f := by
  simp only [run_append, h]

variable {T m h D r R N a : ℕ}

/-- The circuit as a list of pairs of (cell, slot). -/
theorem img_hubGates (e : Fin (2 ^ D) ≃ Site T m N a) (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h))))
    {H : List (Hub T m a × Hub T m a)} (hH : img e (onHub D h (matchSched σ)) = hubPart H) :
    img e (hubGates D h T r σ) =
      img e (cellLayers D h r) ++ hubPart H ++ img e (cellLayers D h r) ++ hubPart H ++
        img e (cubeLayers D (List.range T)) ++ hubPart H.reverse ++
        (img e (cellLayers D h r) ++ hubPart H ++ img e (cellLayers D h r)).reverse := by
  have h1 : (hubPart H.reverse : List (Site T m N a × Site T m N a)) = (hubPart H).reverse := by
    unfold HubCircuit.hubPart
    exact List.map_reverse
  simp only [hubGates, outerPart, img_append, img_reverse, hH, h1, List.reverse_append, List.append_assoc]

/-- The reversed circuit has the same form, with the middle in the reverse order. -/
theorem img_hubGates_reverse (e : Fin (2 ^ D) ≃ Site T m N a) (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h))))
    {H : List (Hub T m a × Hub T m a)} (hH : img e (onHub D h (matchSched σ)) = hubPart H) :
    img e (hubGates D h T r σ).reverse =
      img e (cellLayers D h r) ++ hubPart H ++ img e (cellLayers D h r) ++ hubPart H ++
        (img e (cubeLayers D (List.range T))).reverse ++ hubPart H.reverse ++
        (img e (cellLayers D h r) ++ hubPart H ++ img e (cellLayers D h r)).reverse := by
  have h1 : (hubPart H.reverse : List (Site T m N a × Site T m N a)) = (hubPart H).reverse := by
    unfold HubCircuit.hubPart
    exact List.map_reverse
  rw [img_reverse, img_hubGates e σ hH, h1]
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- **From the pieces to the circuit.** -/
theorem good_circuit {q : ℕ} (hq : 2 ≤ q) [NeZero q] (hD : T + m + 3 * h = D) (hT : 1 ≤ T) (hN : N + a = 2 ^ (3 * h))
    (ha : a = 2 ^ (2 * h)) (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) {z₁ z₂ z₃ δ ε : ℝ}
    (scrA : MixesActive (activeChain q hq) (pairs (cubeSched (3 * h) r)) z₁)
    (scrL : MixesParity (labelChain q hq) (pairs (cubeSched (3 * h) r)) z₁)
    (hub : HubGood q hq z₂ (matchSched σ)) (hz : 2 * (z₁ + 4 * (1 / 2) ^ a) ≤ z₃)
    (midA : ∀ (ds : List (Fin T)) (M : List (Site T m N a × Site T m N a)), ds.Perm (List.finRange T) →
      SiteSweep ds M → MidMixes (activeChain q hq) M z₃ δ)
    (midL : ∀ (ds : List (Fin T)) (M : List (Site T m N a × Site T m N a)), ds.Perm (List.finRange T) →
      SiteSweep ds M → MidMixes (labelChain q hq) M z₃ δ)
    (hE : hubErr T m a z₁ z₂ δ ≤ ε) : IsStrongDesign (circuitLaw q (hubGates D h T r σ).get) 2 ε := by
  have hTD : T + m ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Nat.one_le_two_pow
  obtain ⟨e, he⟩ := exists_isSiteMap (T := T) (m := m) hD hN
  obtain ⟨θ, hθ⟩ := run_cellLayers e he hD hN
  obtain ⟨τ, hτ⟩ := img_onHub e he hD ha
  -- the scrambler of a cell
  obtain ⟨s, hs⟩ : ∃ s : List (Slot N a × Slot N a), s = (pairs (cubeSched (3 * h) r)).map (Prod.map θ θ) := ⟨_, rfl⟩
  have s_ne : ∀ g ∈ s, g.1 ≠ g.2 := by
    rw [hs]
    exact HubCircuit.Assembly.map_ne θ.injective (HubCircuit.Assembly.pairs_ne _)
  have sA : MixesActive (activeChain q hq) s z₁ := by
    rw [hs]
    exact scrA.map_equiv θ
  have sL : MixesParity (labelChain q hq) s z₁ := by
    rw [hs]
    exact scrL.map_equiv θ
  -- the matchings of the hub
  obtain ⟨H, hH⟩ : ∃ H : List (Hub T m a × Hub T m a), H = (pairs (matchSched σ)).map (Prod.map τ τ) := ⟨_, rfl⟩
  have hH' : H.reverse = (pairs (matchSched σ).reverse).map (Prod.map τ τ) := by
    rw [hH, HubCircuit.Assembly.pairs_reverse]
    exact List.map_reverse.symm
  have H_ne : ∀ g ∈ H, g.1 ≠ g.2 := by
    rw [hH]
    exact HubCircuit.Assembly.map_ne τ.injective (HubCircuit.Assembly.pairs_ne _)
  have H_ne' : ∀ g ∈ H.reverse, g.1 ≠ g.2 := fun g hg => H_ne g (List.mem_reverse.1 hg)
  have hA : MixesActive (activeChain q hq) H z₂ := by
    rw [hH]
    exact hub.1.1.map_equiv τ
  have hA' : MixesActive (activeChain q hq) H.reverse z₂ := by
    rw [hH']
    exact hub.1.2.map_equiv τ
  have hL : MixesParity (labelChain q hq) H z₂ := by
    rw [hH]
    exact hub.2.1.map_equiv τ
  have hL' : MixesParity (labelChain q hq) H.reverse z₂ := by
    rw [hH']
    exact hub.2.2.map_equiv τ
  have himg : img e (onHub D h (matchSched σ)) = hubPart H := by
    rw [hH]
    exact hτ (matchSched σ)
  -- the middle
  obtain ⟨M, hM⟩ : ∃ M : List (Site T m N a × Site T m N a), M = img e (cubeLayers D (List.range T)) := ⟨_, rfl⟩
  have M_ne : ∀ g ∈ M, g.1 ≠ g.2 ∧ g.1.2 = g.2.2 := by
    rw [hM]
    exact fun g hg => ⟨HubCircuit.Assembly.map_ne e.injective (HubCircuit.Assembly.pairs_ne _) g hg,
      img_middle_slot e he hTD g hg⟩
  have M_ne' : ∀ g ∈ M.reverse, g.1 ≠ g.2 ∧ g.1.2 = g.2.2 := fun g hg => M_ne g (List.mem_reverse.1 hg)
  have p1 : (List.finRange T).Perm (List.finRange T) := List.Perm.refl _
  have p2 : (List.finRange T).reverse.Perm (List.finRange T) := List.reverse_perm _
  have w1 : SiteSweep (List.finRange T) M := by
    rw [hM]
    exact siteSweep_img e he hTD
  have w2 : SiteSweep (List.finRange T).reverse M.reverse := by
    rw [hM]
    exact siteSweep_img_reverse e he hTD
  -- the gates inside the cells
  obtain ⟨K, hK⟩ : ∃ K : List (Site T m N a × Site T m N a), K = img e (cellLayers D h r) := ⟨_, rfl⟩
  have hKs : ∀ (C : PairChain) (f : (Site T m N a → Bool) → ℝ), run C K f = run C (cellPart s) f := by
    intro C f
    rw [hK, hs]
    exact hθ C r f
  have i1 := img_hubGates (r := r) e σ himg
  have i2 := img_hubGates_reverse (r := r) e σ himg
  rw [← hK, ← hM] at i1 i2
  -- both chains mix, in both orders
  have A₁ : MixesActive (activeChain q hq) (img e (hubGates D h T r σ)) (hubErr T m a z₁ z₂ δ) := by
    rw [i1]
    exact mixesActive_congr (run_replace (hKs _) _ _ _ _)
      (activeHub q hq T m N a s H H.reverse _ _ z₁ z₂ z₃ δ ha1 s_ne H_ne H_ne' M_ne sA hA hA' hz (midA _ _ p1 w1))
  have A₂ : MixesActive (activeChain q hq) (img e (hubGates D h T r σ).reverse) (hubErr T m a z₁ z₂ δ) := by
    rw [i2]
    exact mixesActive_congr (run_replace (hKs _) _ _ _ _)
      (activeHub q hq T m N a s H H.reverse _ _ z₁ z₂ z₃ δ ha1 s_ne H_ne H_ne' M_ne' sA hA hA' hz (midA _ _ p2 w2))
  have L₁ : MixesParity (labelChain q hq) (img e (hubGates D h T r σ)) (hubErr T m a z₁ z₂ δ) := by
    rw [i1]
    exact mixesParity_congr (run_replace (hKs _) _ _ _ _)
      (labelHub q hq T m N a s H H.reverse _ _ z₁ z₂ z₃ δ ha1 s_ne H_ne H_ne' M_ne sL hL hL' hz (midL _ _ p1 w1))
  have L₂ : MixesParity (labelChain q hq) (img e (hubGates D h T r σ).reverse) (hubErr T m a z₁ z₂ δ) := by
    rw [i2]
    exact mixesParity_congr (run_replace (hKs _) _ _ _ _)
      (labelHub q hq T m N a s H H.reverse _ _ z₁ z₂ z₃ δ ha1 s_ne H_ne H_ne' M_ne' sL hL hL' hz (midL _ _ p2 w2))
  have B₁ := A₁.map_equiv e.symm
  have B₂ := A₂.map_equiv e.symm
  have B₃ := L₁.map_equiv e.symm
  have B₄ := L₂.map_equiv e.symm
  rw [img_symm] at B₁ B₂ B₃ B₄
  -- the design
  have touched := everyTouched_hubGates (h := h) (r := r) hD1 hT σ
  have hn : 2 ≤ 2 ^ D := Nat.le_self_pow (by omega) 2
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe (hubGates D h T r σ).get 2 ε).2
    (StrongKDesign.sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_)
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact (labelReduction q hq (2 ^ D) (hubGates D h T r σ) _ hn touched B₃ B₄ Q₁ Q₂ hQ α x).trans hE
  · exact (activeReduction q hq (2 ^ D) (hubGates D h T r σ) _ hn touched B₁ B₂ Q₁ Q₂ hQ α x).trans hE

end HubCircuitSmall

end StrongDesign

end
