import Designs.TwoCopies.WeightFunction.WeightRandomBlocks
import Designs.TwoCopies.WeightFunction.WeightRandomBlockStep
import Misc.Designs.StrongDesign.TheoremVBlock
import Misc.Designs.StrongDesign.TheoremVStatement

/-!
# Theorem V: blocks in general (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WeightRandomBlocks.lean`, which keeps what the main line uses.

Note: `Designs/TwoCopies/note/theorem_v.md`, Section 4c.

The Lyapunov function `F = min_o P_o` of Theorem W (`Designs/TwoCopies/WeightFunction/WeightWindows.lean`) is multiplied
by `1 − ρ_k` in expectation by block `k` (`ex_FW_block`, `TheoremVBlock.lean`) and not increased by the gates between
blocks; with `1[not absorbed] ≤ Ω² λ^{diam} F` and `F ≤ 1` this gives `alpha(S, V) ≤ Ω² λ^{diam} ∏_k (1 − ρ_k)`.

## Main results

* `theoremV : TheoremV`.

The averaged version `theoremVAvg` is in `Designs/TwoCopies/WeightFunction/WeightRandomBlocks.lean`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-- Chaining blocks with individual factors. -/
theorem ex_chain {q : ℕ} {g : Finset (Fin n) → ℝ} :
    ∀ (Z : List ((List (Edge n) × List (Edge n)) × ℝ)),
      (∀ z ∈ Z, ∀ V, ex q z.1.2 V g ≤ g V) → (∀ z ∈ Z, ∀ V, ex q z.1.1 V g ≤ (1 - z.2) * g V) →
      (∀ z ∈ Z, 0 ≤ 1 - z.2) → ∀ V : Finset (Fin n),
      ex q (Z.map fun z => z.1.1 ++ z.1.2).flatten V g ≤ (Z.map fun z => 1 - z.2).prod * g V
  | [], _, _, _, V => by simp
  | z :: Z, hW, hB, hη, V => by
    have hW' : ∀ z' ∈ Z, ∀ V, ex q z'.1.2 V g ≤ g V := fun z' h => hW z' (List.mem_cons_of_mem _ h)
    have hB' : ∀ z' ∈ Z, ∀ V, ex q z'.1.1 V g ≤ (1 - z'.2) * g V := fun z' h =>
      hB z' (List.mem_cons_of_mem _ h)
    have hη' : ∀ z' ∈ Z, 0 ≤ 1 - z'.2 := fun z' h => hη z' (List.mem_cons_of_mem _ h)
    have ih := ex_chain Z hW' hB' hη'
    set P := (Z.map fun z => 1 - z.2).prod
    have hP : 0 ≤ P := List.prod_nonneg fun x hx => by
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hx
      exact hη' z' hz'
    simp only [List.map_cons, List.flatten_cons, List.prod_cons, ex_append]
    calc ex q z.1.1 V (fun V' => ex q z.1.2 V' fun V'' => ex q (Z.map fun z => z.1.1 ++ z.1.2).flatten V'' g)
        ≤ ex q z.1.1 V (fun V' => P * g V') := ex_mono q _ _ fun V' =>
          (ex_mono q _ _ fun V'' => ih V'').trans (by
            rw [ex_smul]; exact mul_le_mul_of_nonneg_left (hW z (by simp) V') hP)
      _ = P * ex q z.1.1 V g := ex_smul q _ _ _ _
      _ ≤ P * ((1 - z.2) * g V) := mul_le_mul_of_nonneg_left (hB z (by simp) V) hP
      _ = (1 - z.2) * P * g V := by ring

end StrongDesign.VProof

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Theorem V: `alpha(S, V) ≤ Ω² λ^{diam} ∏_k (1 − ρ_k)`. -/
theorem theoremV : TheoremV := by
  intro n q G lam Ω L R S W Bw ρ V hq hn hG hl hlq hadj hΩ hS hρ
  have hl0 : 0 < lam := by linarith
  have hall : ∀ e ∈ List.ofFn S, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun e he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (hadj h i)
    · exact Or.inr h.symm
  rw [hS] at hall
  have hW0 : ∀ e ∈ W 0, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun e he => hall e (List.mem_append_left _ he)
  have hBk : ∀ k : Fin R, (∀ e ∈ Bw k, G.Adj e.1.1 e.1.2 ∨ lam = 1) ∧
      ∀ e ∈ W k.succ, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun k => by
    have hsub : ∀ e ∈ Bw k ++ W k.succ, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun e he =>
      hall e (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨k, rfl⟩, he⟩))
    exact ⟨fun e he => hsub e (List.mem_append_left _ he), fun e he => hsub e (List.mem_append_right _ he)⟩
  set Z : List ((List (Edge n) × List (Edge n)) × ℝ) := List.ofFn fun k : Fin R => ((Bw k, W k.succ), ρ k)
  have hmemZ : ∀ z ∈ Z, ∃ k : Fin R, z = ((Bw k, W k.succ), ρ k) := fun z hz => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
    exact ⟨k, rfl⟩
  have hZ1 : (Z.map fun z => z.1.1 ++ z.1.2) = List.ofFn fun k : Fin R => Bw k ++ W k.succ := by
    simp [Z, List.map_ofFn, Function.comp_def]
  have hZ2 : (Z.map fun z => 1 - z.2).prod = ∏ k, (1 - ρ k) := by
    simp [Z, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  have hchain := ex_chain (q := q) (g := FW q G lam) Z
    (fun z hz V' => by
      obtain ⟨k, rfl⟩ := hmemZ z hz
      exact ex_FW_le_adm hq hn hG hl hlq (hBk k).2 V')
    (fun z hz V' => by
      obtain ⟨k, rfl⟩ := hmemZ z hz
      exact ex_FW_block hq hn hG hl hlq (hBk k).1 (hρ k) V')
    (fun z hz => by
      obtain ⟨k, rfl⟩ := hmemZ z hz
      exact sub_nonneg.2 (rho_le_one hq hn hG hl hlq (hBk k).1 (hρ k)))
  rw [hZ1, hZ2] at hchain
  have hprod : 0 ≤ ∏ k, (1 - ρ k) :=
    Finset.prod_nonneg fun k _ => sub_nonneg.2 (rho_le_one hq hn hG hl hlq (hBk k).1 (hρ k))
  have hK : 0 ≤ Ω ^ 2 * lam ^ G.diam := by positivity
  rw [alphaFrom_eq_ex]
  calc ex q (List.ofFn S) V notAbs
      ≤ ex q (List.ofFn S) V (fun D => Ω ^ 2 * lam ^ G.diam * FW q G lam D) :=
        ex_mono q _ V fun D => notAbs_le hn hG hl hlq hΩ D
    _ = Ω ^ 2 * lam ^ G.diam * ex q (List.ofFn S) V (FW q G lam) := ex_smul q _ _ _ _
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((∏ k, (1 - ρ k)) * FW q G lam V) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [hS, ex_append]
        exact (ex_mono q _ _ fun V' => hchain V').trans (by
          rw [ex_smul]
          exact mul_le_mul_of_nonneg_left (ex_FW_le_adm hq hn hG hl hlq hW0 V) hprod)
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((∏ k, (1 - ρ k)) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (FW_le_one hn hl hlq V) hprod) hK
    _ = Ω ^ 2 * lam ^ G.diam * ∏ k, (1 - ρ k) := by ring

end StrongDesign
