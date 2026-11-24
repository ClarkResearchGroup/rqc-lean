import StrongDesign.TheoremVBlock

/-!
# Theorem V: blocks in general

Note: `StrongDesign/note/theorem_v.md`, Section 4c.

The Lyapunov function `F = min_o P_o` of Theorem W (`TheoremW.lean`) is multiplied by `1 − ρ_k` in expectation by
block `k` (`ex_FW_block`, `TheoremVBlock.lean`) and not increased by the gates between blocks; with
`1[not absorbed] ≤ Ω² λ^{diam} F` and `F ≤ 1` this gives `alpha(S, V) ≤ Ω² λ^{diam} ∏_k (1 − ρ_k)`. For i.i.d.
random blocks the expectation over the block index is taken before the bound on `F`.

## Main results

* `theoremV : TheoremV`.
* `theoremVAvg : TheoremVAvg`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-- `ex` commutes with finite sums. -/
theorem ex_sum (q : ℕ) {κ : Type} (s : Finset κ) (F : κ → Finset (Fin n) → ℝ) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)), ex q B V (fun D => ∑ j ∈ s, F j D) = ∑ j ∈ s, ex q B V (F j)
  | [], _ => rfl
  | e :: B, V => by
    simp only [ex_cons, ex_sum q s F B, Finset.mul_sum, ← Finset.sum_add_distrib]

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

/-- Chaining i.i.d. random blocks. -/
theorem sum_ex_iid {q : ℕ} {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (Bs : ι → List (Edge n))
    {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η) (hblock : ∀ V, ∑ i, p i * ex q (Bs i) V g ≤ η * g V) :
    ∀ (R : ℕ) (V : Finset (Fin n)),
      ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => Bs (f k)).flatten V g ≤ η ^ R * g V
  | 0, V => by simp
  | R + 1, V => by
    have ih := sum_ex_iid p hp Bs hη hblock R
    set rest : (Fin R → ι) → List (Edge n) := fun f => (List.ofFn fun k => Bs (f k)).flatten with hrest
    have hterm : ∀ (i : ι) (f' : Fin R → ι),
        (∏ k, p ((Fin.consEquiv fun _ : Fin (R + 1) => ι) (i, f') k)) *
          ex q (List.ofFn fun k => Bs ((Fin.consEquiv fun _ : Fin (R + 1) => ι) (i, f') k)).flatten V g =
        p i * ((∏ k, p (f' k)) * ex q (Bs i) V (fun V' => ex q (rest f') V' g)) := by
      intro i f'
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.flatten_cons, ex_append, hrest]
      ring
    have hsum : ∀ i, ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (Bs i) V (fun V' => ex q (rest f) V' g) =
        ex q (Bs i) V (fun V' => ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (rest f) V' g) := by
      intro i
      rw [ex_sum q Finset.univ (fun f V' => (∏ k, p (f k)) * ex q (rest f) V' g)]
      exact Finset.sum_congr rfl fun f _ => (ex_smul q _ _ _ _).symm
    rw [← (Fin.consEquiv fun _ : Fin (R + 1) => ι).sum_comp, Fintype.sum_prod_type,
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f' _ => hterm i f']
    simp only [← Finset.mul_sum, hsum]
    have hP : 0 ≤ η ^ R := pow_nonneg hη R
    calc ∑ i, p i * ex q (Bs i) V (fun V' => ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (rest f) V' g)
        ≤ ∑ i, p i * ex q (Bs i) V (fun V' => η ^ R * g V') :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ex_mono q _ _ fun V' => ih V') (hp i)
      _ = η ^ R * ∑ i, p i * ex q (Bs i) V g := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [ex_smul]; ring
      _ ≤ η ^ R * (η * g V) := mul_le_mul_of_nonneg_left (hblock V) hP
      _ = η ^ (R + 1) * g V := by ring

theorem ofFn_listSched (l : List (Edge n)) : List.ofFn (listSched l) = l := List.ofFn_get l

theorem alphaFrom_listSched (q : ℕ) (l : List (Edge n)) (V : Finset (Fin n)) :
    alphaFrom q (listSched l) V = ex q l V notAbs := by
  rw [alphaFrom_eq_ex, ofFn_listSched]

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

/-- Theorem V, averaged form: `E alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`. -/
theorem theoremVAvg : TheoremVAvg := by
  intro n q G lam Ω ρ ι _ p B R V hq hn hG hl hlq hp hp1 hadj hΩ hρ
  have hl0 : 0 < lam := by linarith
  have hB : ∀ i, ∀ e ∈ B i, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun i e he => by
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (hadj h i e he)
    · exact Or.inr h.symm
  have hρ1 := rho_le_one_avg p hp hp1 B hq hn hG hl hlq hB hρ
  have hη : 0 ≤ 1 - ρ := by linarith
  have hiid := sum_ex_iid (q := q) p hp B hη (fun V' => sum_ex_FW_block p hp hp1 B hq hn hG hl hlq hB hρ V') R V
  have hK : 0 ≤ Ω ^ 2 * lam ^ G.diam := by positivity
  simp only [alphaFrom_listSched]
  calc ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V notAbs
      ≤ ∑ f : Fin R → ι, (∏ k, p (f k)) *
          (Ω ^ 2 * lam ^ G.diam * ex q (List.ofFn fun k => B (f k)).flatten V (FW q G lam)) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (by
          rw [← ex_smul]; exact ex_mono q _ V fun D => notAbs_le hn hG hl hlq hΩ D)
          (Finset.prod_nonneg fun k _ => hp (f k))
    _ = Ω ^ 2 * lam ^ G.diam *
          ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V (FW q G lam) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_; ring
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - ρ) ^ R * FW q G lam V) := mul_le_mul_of_nonneg_left hiid hK
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - ρ) ^ R * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (FW_le_one hn hl hlq V) (pow_nonneg hη R)) hK
    _ = Ω ^ 2 * lam ^ G.diam * (1 - ρ) ^ R := by ring

end StrongDesign
