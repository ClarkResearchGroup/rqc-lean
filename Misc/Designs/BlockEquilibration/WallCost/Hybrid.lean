import Misc.Designs.BlockEquilibration.WallCost.Smoothing
import Misc.Designs.BlockEquilibration.WallCost.Chars
import Misc.Designs.BlockEquilibration.WallCostStatement
import Designs.TwoCopies.ConnectedBlocks.Equilibration

/-!
# Wall cost: the hybrid theorem (Theorem 6, second part)

Proves `hybrid_of (hL : WallL2) : Hybrid`: for `S₁`, `S₃` with `k₁, k₃ ≥ 1` disjoint windows and
`δᵢ = (n-2) θ^{2kᵢ} < 1`, `ε(S₁ S₂ S₃) ≤ √(δ₁δ₃/((1-δ₁)(1-δ₃))) c_n^{m*(S₂)}` (note, section 7).

Proof: `smoothing` with `C = c_n^{m*(S₂)}` (hypothesis from `WallL2`); `S₁ S₁^rev` and `S₃^rev S₃` have
`2kᵢ` disjoint windows (the windows of `Sᵢ` and their mirror images), so `mainTheorem` bounds the diagonal
excesses by `δᵢ/(1-δᵢ)`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

private theorem hy_window_reverse {V : List (Gate n)} {a b : ℕ} (h : IsWindow V a b) :
    IsWindow V.reverse (V.length - 1 - b) (V.length - 1 - a) := by
  obtain ⟨hab, hb, hc⟩ := h
  refine ⟨by omega, by rw [List.length_reverse]; omega, ?_⟩
  have h1 : V.length - 1 - a + 1 - (V.length - 1 - b) = b + 1 - a := by omega
  have h2 : V.length - (V.length - 1 - b) = b + 1 := by omega
  have h3 : (V.take (b + 1)).length = b + 1 := by rw [List.length_take]; omega
  have e : (V.reverse.drop (V.length - 1 - b)).take (V.length - 1 - a + 1 - (V.length - 1 - b)) =
      ((V.drop a).take (b + 1 - a)).reverse := by
    rw [h1, List.drop_reverse, h2, List.take_reverse, h3, ← List.drop_take]
    congr 3
    omega
  rw [e]
  have : gateGraph ((V.drop a).take (b + 1 - a)).reverse = gateGraph ((V.drop a).take (b + 1 - a)) := by
    unfold gateGraph
    simp
  rw [this]
  exact hc

private theorem hy_windows_reverse {V : List (Gate n)} {K : ℕ} (h : HasDisjointWindows V K) :
    HasDisjointWindows V.reverse K := by
  obtain ⟨w, hw, hd⟩ := h
  refine ⟨fun k => (V.length - 1 - (w k).2, V.length - 1 - (w k).1), fun k => hy_window_reverse (hw k), ?_⟩
  intro k l hkl
  have hk := hw k
  have hl := hw l
  have hdkl := Finset.disjoint_left.mp (hd k l hkl)
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_Icc] at hx hx' hdkl
  obtain ⟨hk1, hk2, -⟩ := hk
  obtain ⟨hl1, hl2, -⟩ := hl
  exact hdkl (a := V.length - 1 - x) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem hy_win_left {A B : List (Gate n)} {a b : ℕ} (h : IsWindow A a b) :
    IsWindow (A ++ B) a b := by
  obtain ⟨hab, hb, hc⟩ := h
  refine ⟨hab, by rw [List.length_append]; omega, ?_⟩
  have : ((A ++ B).drop a).take (b + 1 - a) = (A.drop a).take (b + 1 - a) := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [this]; exact hc

private theorem hy_win_right {A B : List (Gate n)} {a b : ℕ} (h : IsWindow B a b) :
    IsWindow (A ++ B) (A.length + a) (A.length + b) := by
  obtain ⟨hab, hb, hc⟩ := h
  refine ⟨by omega, by rw [List.length_append]; omega, ?_⟩
  have : ((A ++ B).drop (A.length + a)).take (A.length + b + 1 - (A.length + a)) =
      (B.drop a).take (b + 1 - a) := by
    rw [show A.length + b + 1 - (A.length + a) = b + 1 - a by omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega)]
    simp
  rw [this]; exact hc

private theorem hy_windows_append {A B : List (Gate n)} {k l : ℕ} (hA : HasDisjointWindows A k)
    (hB : HasDisjointWindows B l) : HasDisjointWindows (A ++ B) (k + l) := by
  obtain ⟨wa, hwa, hda⟩ := hA
  obtain ⟨wb, hwb, hdb⟩ := hB
  refine ⟨Fin.append wa (fun j => (A.length + (wb j).1, A.length + (wb j).2)), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using hy_win_left (B := B) (hwa i)
    · simpa using hy_win_right (A := A) (hwb j)
  · intro i j hij
    have hlt : ∀ i, (wa i).2 < A.length := fun i => (hwa i).2.1
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have : i ≠ j := fun h => hij (by rw [h])
        simpa using hda i j this
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_Icc] at hx hx'
        have := hlt i
        omega
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_Icc] at hx hx'
        have := hlt j
        omega
      | right j =>
        have : i ≠ j := fun h => hij (by rw [h])
        have h := hdb i j this
        simp only [Fin.append_right]
        rw [Finset.disjoint_left] at h ⊢
        intro x hx hx'
        simp only [Finset.mem_Icc] at hx hx' h
        exact h (a := x - A.length) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem hy_diag_bound {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {k : ℕ}
    (hk : 1 ≤ k) (hδ : delta n q (2 * k) < 1)
    (T : List (Gate n)) (hT : HasDisjointWindows T (2 * k)) (σ : Config n) :
    diagExcess q T σ ≤ delta n q (2 * k) / (1 - delta n q (2 * k)) := by
  have hm := (mainTheorem n q T (2 * k) hn hq (by omega) hT hδ σ σ rfl).2
  have h1 : 0 < 1 - delta n q (2 * k) := by linarith
  unfold diagExcess
  have : 1 / (1 - delta n q (2 * k)) - 1 = delta n q (2 * k) / (1 - delta n q (2 * k)) := by
    field_simp; ring
  linarith

private theorem hy_delta_nonneg {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) (K : ℕ) : 0 ≤ delta n q K := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 ≤ theta q := by unfold theta; have : 0 < q := by linarith
                              positivity
  unfold delta
  have : 0 ≤ theta q ^ K := by positivity
  nlinarith

theorem hybrid_of (hL : WallL2) : Hybrid := by
  intro n q S₁ S₂ S₃ k₁ k₃ hn hq hk₁ hk₃ h₁ h₃ hδ₁ hδ₃
  have hC : 0 ≤ epow (cWall n q) (mstar S₂) := epow_nonneg (cWall_nonneg hq hn) _
  have hB : ∀ f : Config n → ℝ, l2sq q ((schedKernel q S₂ - projPi q).mulVec f) ≤
      epow (cWall n q) (mstar S₂) ^ 2 * l2sq q f := fun f => hL n q S₂ f hn hq
  have w₁ : HasDisjointWindows (S₁ ++ S₁.reverse) (2 * k₁) := by
    rw [two_mul]; exact hy_windows_append h₁ (hy_windows_reverse h₁)
  have w₃ : HasDisjointWindows (S₃.reverse ++ S₃) (2 * k₃) := by
    rw [two_mul]; exact hy_windows_append (hy_windows_reverse h₃) h₃
  have hd₁ := hy_delta_nonneg hn hq (2 * k₁)
  have hd₃ := hy_delta_nonneg hn hq (2 * k₃)
  have p₁ : 0 < 1 - delta n q (2 * k₁) := by linarith
  have p₃ : 0 < 1 - delta n q (2 * k₃) := by linarith
  have key : Real.sqrt (delta n q (2 * k₁) * delta n q (2 * k₃) /
        ((1 - delta n q (2 * k₁)) * (1 - delta n q (2 * k₃)))) =
      Real.sqrt (delta n q (2 * k₁) / (1 - delta n q (2 * k₁))) *
        Real.sqrt (delta n q (2 * k₃) / (1 - delta n q (2 * k₃))) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm]
  rw [key]
  unfold relError
  have : Nonempty {p : Config n × Config n // parity p.1 = parity p.2} := ⟨⟨(fun _ => false, fun _ => false), rfl⟩⟩
  refine ciSup_le fun ⟨⟨σ, τ⟩, hστ⟩ => ?_
  obtain ⟨ha, hb, hs⟩ := smoothing n q S₁ S₂ S₃ _ hq hC hB σ τ hστ
  have ha' := hy_diag_bound hn hq hk₁ hδ₁ _ w₁ σ
  have hb' := hy_diag_bound hn hq hk₃ hδ₃ _ w₃ τ
  refine hs.trans ?_
  have := Real.sqrt_le_sqrt ha'
  have := Real.sqrt_le_sqrt hb'
  have e1 := Real.sqrt_nonneg (diagExcess q (S₁ ++ S₁.reverse) σ)
  have e2 := Real.sqrt_nonneg (diagExcess q (S₃.reverse ++ S₃) τ)
  calc _ ≤ Real.sqrt (delta n q (2 * k₁) / (1 - delta n q (2 * k₁))) * epow (cWall n q) (mstar S₂) *
        Real.sqrt (delta n q (2 * k₃) / (1 - delta n q (2 * k₃))) := by gcongr
    _ = _ := by ring

end BlockEquilibration
