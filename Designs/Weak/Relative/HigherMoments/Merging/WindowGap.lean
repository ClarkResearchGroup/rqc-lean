import Designs.KCopies.HilbertSchmidt.Sweep
import Designs.Model.Windows
import Designs.Operational.Strong
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Results.SpectralGap

/-!
# The spectral gap of every circuit that connects all sites: proof

Proofs of `WindowGap` and `WindowProductGap` (`Results/SpectralGap.lean`). Let `M` be the `k`-copy average of a window,
a list of gates that connects all sites, and let `E` be the global twirl. Then `‖M X - E X‖² ≤ (28/29) ‖X‖²`.

## Proof

Let `E X = 0`, and let `K l P` be the squared norm of `X` after the gates `l` and the twirls of the blocks of a
partition `P` of the sites (`procK`).

1. *One window.* A gate that joins two blocks replaces `K l P` by a mean over two partitions (`mergeRec_procK`), and the
   mean of `exp (potPhi)` over these two is at most `28/29` of its value at `P` (`exp_potPhi_merge_le_const`). A gate
   inside a block does nothing. A window contains a gate between two blocks unless one block contains all sites, and
   then `K l P = 0` because `E X = 0`. So one window improves a bound `K l P ≤ c exp (potPhi P)` for all `P` by the
   factor `28/29` (`WordGain`).
2. *Many windows.* From the partition into single sites, a circuit made of `m` windows has
   `‖M' X‖² ≤ C (28/29)^m ‖X‖²`, where `C = exp (potPhi (singlesP n))` does not depend on `m`.
3. *The constant `C` disappears.* The adjoint of the average of a word `l` is that of the reversed word. Hence
   `‖M_l X‖² = ⟨X, M_(l l^rev) X⟩ ≤ ‖X‖ ‖M_(l l^rev) X‖`. Start from the window and replace `l` by `l l^rev` again and
   again (`mirrorPow`). After `r` steps the word consists of `2^r` windows, and
   `(‖M X‖² / ‖X‖²)^(2^r) ≤ C (28/29)^(2^r)`. For `r → ∞` this gives `‖M X‖² ≤ (28/29) ‖X‖²`.

A product of windows follows by induction, because each window keeps the condition `E X = 0`.

## Main results

* `hsN_chanList_le_of_mirrorPow`: step 3 for any factor `lam > 0` and any constant `C`.
* `hsN_chanList_le_of_isWindow`: one window contracts every `X` with `E X = 0`.
* `hsN_chanList_sub_haarCE_le_of_windows`: a word with `T` disjoint windows, for every `X`.
* `moment_submatrix_fwdEquiv`, `groupTwirl_circuitLaw_parRepA`: the averages of the statement as the maps of the proof.
* **`windowProductGap : WindowProductGap`**, **`windowGap : WindowGap`**.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw circuitUnitary continuous_circuitUnitary circuitLaw_eq_map fwdEquiv
  tensorPow_kronecker_one)

/-! ## One window -/

section Gain

variable {n : ℕ}

/-- The mean of `exp (potPhi)` over the two partitions after a gate between two blocks is at most `28/29` of its value
before the gate. -/
theorem exp_potPhi_merge_le_const {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    mergeP A.card B.card * Real.exp (potPhi ((A ∪ B) :: R)) +
      (1 - mergeP A.card B.card) * Real.exp (potPhi (keepGateP e A B R)) ≤
      28 / 29 * Real.exp (potPhi (A :: B :: R)) := by
  have h := exp_potPhi_merge_le_add hP h₁ h₂ zero_le_one le_rfl
  simp only [one_mul] at h
  have hs : 0 ≤ splitCost A.card B.card / 58 := div_nonneg (splitCost_nonneg _ _) (by norm_num)
  have h1 : Real.exp (potPhi (keepGateP e A B R)) ≤
      Real.exp (potPhi (keepGateP e A B R) + splitCost A.card B.card / 58) :=
    Real.exp_le_exp.2 (le_add_of_nonneg_right hs)
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (mergeP_mem A.card B.card).2)
  linarith only [h, h2]

/-- The gates of `W` keep a bound `K l P ≤ c exp (potPhi P)` for all partitions, and improve it by the factor `28/29`
at every partition with a block that some gate of `W` leaves. -/
theorem MergeRec.window_step {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {c : ℝ} (hc : 0 ≤ c)
    {l : List (Edge n)} (hl : ∀ P, ValidP P → K l P ≤ c * Real.exp (potPhi P)) (W : List (Edge n)) :
    ∀ P, ValidP P → K (l ++ W) P ≤ c * Real.exp (potPhi P) ∧
      ((∃ A ∈ P, ∃ e ∈ W, IsConflict A e) → K (l ++ W) P ≤ 28 / 29 * (c * Real.exp (potPhi P))) := by
  induction W using List.reverseRecOn with
  | nil =>
    intro P hP
    rw [List.append_nil]
    refine ⟨hl P hP, ?_⟩
    rintro ⟨_, _, e, he, _⟩
    exact absurd he List.not_mem_nil
  | append_singleton W e ih =>
    intro P hP
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · -- a gate inside a block
      subst hAB
      have hi := hK.inside (l ++ W) P e A hP hA h₁ h₂
      refine ⟨hi.trans (ih P hP).1, ?_⟩
      rintro ⟨C, hC, f, hf, hcf⟩
      refine hi.trans ((ih P hP).2 ⟨C, hC, f, ?_, hcf⟩)
      rcases List.mem_append.1 hf with hf | hf
      · exact hf
      · rw [List.mem_singleton.1 hf] at hcf
        exact absurd hcf (iter_not_conflict_inside hP hA h₁ h₂ hC)
    · -- a gate between two blocks
      have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have key : K (l ++ W ++ [e]) P ≤ 28 / 29 * (c * Real.exp (potPhi P)) := by
        rw [hK.perm _ _ _ hP hperm, iter_potPhi_perm hperm]
        have hm := hK.merge (l ++ W) e A B R hP' h₁ h₂
        obtain ⟨hp, hp'⟩ := mergeP_mem A.card B.card
        have a1 := mul_le_mul_of_nonneg_left (ih _ hP'.merge).1 hp
        have a2 := mul_le_mul_of_nonneg_left (ih _ (hP'.keepGate h₁ h₂)).1 (sub_nonneg.2 hp')
        have hz := mul_le_mul_of_nonneg_left (exp_potPhi_merge_le_const hP' h₁ h₂) hc
        linarith only [hm, a1, a2, hz]
      have h0 : 0 ≤ c * Real.exp (potPhi P) := mul_nonneg hc (Real.exp_pos _).le
      exact ⟨key.trans (by linarith only [h0]), fun _ => key⟩

/-- The gates of `W` improve every bound `K l P ≤ c exp (potPhi P)` for all partitions by the factor `(28/29)^m`. -/
def WordGain (K : List (Edge n) → List (Finset (Fin n)) → ℝ) (m : ℕ) (W : List (Edge n)) : Prop :=
  ∀ (l : List (Edge n)) (c : ℝ), 0 ≤ c → (∀ P, ValidP P → K l P ≤ c * Real.exp (potPhi P)) →
    ∀ P, ValidP P → K (l ++ W) P ≤ (28 / 29) ^ m * c * Real.exp (potPhi P)

/-- The gains of two words multiply. -/
theorem WordGain.append {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {a b : ℕ} {V W : List (Edge n)}
    (hV : WordGain K a V) (hW : WordGain K b W) : WordGain K (a + b) (V ++ W) := by
  intro l c hc hl P hP
  have h := hW (l ++ V) ((28 / 29) ^ a * c) (by positivity) (hV l c hc hl) P hP
  rw [List.append_assoc] at h
  refine h.trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- A window improves the bound by the factor `28/29`, if `K` is at most `0` at partitions with a block that contains
all sites. -/
theorem MergeRec.wordGain_of_isWindow {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) (hn : 1 ≤ n)
    (h0 : ∀ l P, ValidP P → Finset.univ ∈ P → K l P ≤ 0) {W : List (Edge n)} (hW : IsWindow W) :
    WordGain K 1 W := by
  intro l c hc hl P hP
  rw [pow_one, mul_assoc]
  obtain ⟨A, hA, hx⟩ := hP.2 ⟨0, hn⟩
  by_cases hu : A = Finset.univ
  · subst hu
    have h1 : 0 ≤ c * Real.exp (potPhi P) := mul_nonneg hc (Real.exp_pos _).le
    exact (h0 _ P hP hA).trans (by linarith only [h1])
  · have hV : ¬ Absorbed A := by
      rintro (h | h)
      · exact Finset.ne_empty_of_mem hx h
      · exact hu h
    obtain ⟨e, he, hc'⟩ := Coins.exists_conflict_of_isWindow hW hV
    exact (hK.window_step hc hl W P hP).2 ⟨A, hA, e, he, hc'⟩

/-! ## Repeated reflection of a word -/

/-- The word `W` followed by its reverse, and so on `r` times: `W`, `W W^rev`, `W W^rev W W^rev`, … -/
def mirrorPow (W : List (Edge n)) : ℕ → List (Edge n)
  | 0 => W
  | r + 1 => mirrorPow W r ++ (mirrorPow W r).reverse

theorem mirrorPow_succ (W : List (Edge n)) (r : ℕ) :
    mirrorPow W (r + 1) = mirrorPow W r ++ (mirrorPow W r).reverse := rfl

/-- The gates of `W` occur in `mirrorPow W r`. -/
theorem mem_mirrorPow {W : List (Edge n)} {e : Edge n} (he : e ∈ W) (r : ℕ) : e ∈ mirrorPow W r := by
  induction r with
  | zero => exact he
  | succ r ih => exact List.mem_append_left _ ih

/-- If `W` and its reverse gain one factor, then `mirrorPow W r` gains `2^r` factors. -/
theorem wordGain_mirrorPow {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {W : List (Edge n)} (h : WordGain K 1 W)
    (h' : WordGain K 1 W.reverse) (r : ℕ) :
    WordGain K (2 ^ r) (mirrorPow W r) ∧ WordGain K (2 ^ r) (mirrorPow W r).reverse := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact ⟨h, h'⟩
  | succ r ih =>
    have h1 := ih.1.append ih.2
    rw [← two_mul, ← pow_succ'] at h1
    refine ⟨h1, ?_⟩
    rw [mirrorPow_succ, List.reverse_append, List.reverse_reverse]
    exact h1

/-- A window has a gate at every site. -/
theorem exists_gate_of_isWindow (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W) (x : Fin n) :
    ∃ e ∈ W, e.1.1 = x ∨ e.1.2 = x := by
  have hV : ¬ Absorbed ({x} : Finset (Fin n)) := by
    rintro (h | h)
    · exact Finset.singleton_ne_empty x h
    · have h1 := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
      omega
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hW hV
  refine ⟨e, he, ?_⟩
  rcases hc with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl (Finset.mem_singleton.1 h)
  · exact Or.inr (Finset.mem_singleton.1 h)

end Gain

/-! ## Removing the constant -/

/-- If `y^(2^r) ≤ C μ^(2^r)` for every `r`, then `y ≤ μ`. -/
theorem le_of_pow_two_pow_le {y μ C : ℝ} (hμ : 0 < μ) (h : ∀ r : ℕ, y ^ 2 ^ r ≤ C * μ ^ 2 ^ r) : y ≤ μ := by
  by_contra hlt
  have h1 : 1 < y / μ := (one_lt_div hμ).2 (not_le.1 hlt)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C h1
  have h2 : (y / μ) ^ m ≤ (y / μ) ^ 2 ^ m := pow_le_pow_right₀ h1.le Nat.lt_two_pow_self.le
  have h3 : (y / μ) ^ 2 ^ m ≤ C := by
    rw [div_pow, div_le_iff₀ (pow_pos hμ _)]
    exact h m
  linarith only [hm, h2, h3]

section Channel

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `‖M_l X‖⁴ ≤ ‖X‖² ‖M_(l l^rev) X‖²`, because the adjoint of the average of a word is that of the reversed word. -/
theorem hsN_chanList_sq_le (l : List (Edge n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (chanList t 0 α l X) ^ 2 ≤ hsN X * hsN (chanList t 0 α (l ++ l.reverse) X) := by
  have e : hsN (chanList t 0 α l X) = Rqc.hsRe X (chanList t 0 α (l ++ l.reverse) X) := by
    rw [chanList_append, hsRe_chanList, List.reverse_reverse]
    rfl
  have h := abs_re_trace_le X (chanList t 0 α (l ++ l.reverse) X)
  rw [e, ← hsNorm_sq X, ← hsNorm_sq (chanList t 0 α (l ++ l.reverse) X), ← mul_pow]
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- **The constant disappears.** If `‖M' X‖² ≤ C lam^(2^r) ‖X‖²` for the average `M'` of `mirrorPow W r` and every `r`,
then `‖M_W X‖² ≤ lam ‖X‖²`. -/
theorem hsN_chanList_le_of_mirrorPow {lam C : ℝ} (hlam : 0 < lam) (W : List (Edge n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (h : ∀ r : ℕ, hsN (chanList t 0 α (mirrorPow W r) X) ≤ C * lam ^ 2 ^ r * hsN X) :
    hsN (chanList t 0 α W X) ≤ lam * hsN X := by
  rcases (hsN_nonneg X).eq_or_lt with hx | hx
  · have h1 := hsN_chanList_le_hsN α W X
    rw [← hx] at h1 ⊢
    rwa [mul_zero]
  · obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ r, y r = hsN (chanList t 0 α (mirrorPow W r) X) := ⟨_, fun _ => rfl⟩
    have hy0 : ∀ r, 0 ≤ y r := fun r => by
      rw [hy]
      exact hsN_nonneg _
    have hs : ∀ r, y r ^ 2 ≤ hsN X * y (r + 1) := fun r => by
      rw [hy, hy, mirrorPow_succ]
      exact hsN_chanList_sq_le t α _ X
    have hp : ∀ r, (y 0 / hsN X) ^ 2 ^ r ≤ y r / hsN X := by
      intro r
      induction r with
      | zero => rw [pow_zero, pow_one]
      | succ r ih =>
        have h1 := pow_le_pow_left₀ (pow_nonneg (div_nonneg (hy0 0) hx.le) _) ih 2
        rw [pow_succ, pow_mul]
        refine h1.trans ?_
        rw [div_pow, div_le_div_iff₀ (pow_pos hx 2) hx]
        have h2 := mul_le_mul_of_nonneg_right (hs r) hx.le
        linarith only [h2]
    have h1 : y 0 / hsN X ≤ lam := le_of_pow_two_pow_le (C := C) hlam fun r =>
      (hp r).trans ((div_le_iff₀ hx).2 (by rw [hy]; exact h r))
    have h2 := (div_le_iff₀ hx).1 h1
    rw [hy] at h2
    exact h2

/-! ## The contraction of a word of gates -/

variable {t α}

/-- If `E X = 0`, then `procK` vanishes at a partition with a block that contains all sites. -/
theorem procK_eq_zero_of_univ_mem {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : haarCE t 0 α X = 0)
    (l : List (Edge n)) {P : List (Finset (Fin n))} (hP : ValidP P) (hu : Finset.univ ∈ P) :
    procK t α X l P = 0 := by
  have h0 : regionCE t 0 α Finset.univ (chanList t 0 α l X) = 0 := by
    rw [← haarCE_eq_regionCE_univ, haarCE_chanList, hX]
  unfold procK
  rw [← partCE_regionCE t α hP.1 hu (Finset.Subset.refl _) (chanList t 0 α l X), h0, map_zero]
  simp [hsN]

/-- **One window contracts.** If `E X = 0`, then `‖M X‖² ≤ (28/29) ‖X‖²` for the average `M` of a window. -/
theorem hsN_chanList_le_of_isWindow (hq : 2 ≤ q) (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : haarCE t 0 α X = 0) :
    hsN (chanList t 0 α W X) ≤ 28 / 29 * hsN X := by
  have hK := mergeRec_procK t α hq X
  have h0 : ∀ l P, ValidP P → Finset.univ ∈ P → procK t α X l P ≤ 0 := fun l P hP hu =>
    (procK_eq_zero_of_univ_mem hX l hP hu).le
  have hs : ∀ P, ValidP P → procK t α X [] P ≤ hsN X * Real.exp (potPhi P) := fun P hP => by
    show hsN (partCE t α P X) ≤ _
    exact (hsN_map_le (isCondExp_partCE t α hP.1) X).trans
      (le_mul_of_one_le_right (hsN_nonneg X) (Real.one_le_exp (potPhi_nonneg P)))
  refine hsN_chanList_le_of_mirrorPow t α (C := Real.exp (potPhi (singlesP n))) (by norm_num) W X fun r => ?_
  have h := (wordGain_mirrorPow (hK.wordGain_of_isWindow (by omega) h0 hW)
    (hK.wordGain_of_isWindow (by omega) h0 (isWindow_reverse hW)) r).1 [] (hsN X) (hsN_nonneg X) hs (singlesP n)
    (validP_singlesP n)
  have hg : ∀ x : Fin n, ∃ e ∈ mirrorPow W r, e.1.1 = x ∨ e.1.2 = x := fun x => by
    obtain ⟨e, he, hex⟩ := exists_gate_of_isWindow hn hW x
    exact ⟨e, mem_mirrorPow he r, hex⟩
  unfold procK at h
  rw [List.nil_append, partCE_chanList_singlesP t α hg] at h
  exact h.trans (le_of_eq (by ring))

/-- **Many windows.** If `E X = 0`, then a word with `T` disjoint windows brings `‖X‖²` down by the factor
`(28/29)^T`. -/
theorem hsN_chanList_le_of_windows (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} :
    ∀ {l : List (Edge n)}, HasWindowsL l T IsWindow → ∀ {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ},
      haarCE t 0 α X = 0 → hsN (chanList t 0 α l X) ≤ (28 / 29) ^ T * hsN X := by
  induction T with
  | zero =>
    intro l _ X _
    rw [pow_zero, one_mul]
    exact hsN_chanList_le_hsN α l X
  | succ T ih =>
    intro l hl X hX
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 hl
    have h1 : haarCE t 0 α (chanList t 0 α x X) = 0 := by rw [haarCE_chanList, hX]
    have h2 : haarCE t 0 α (chanList t 0 α B (chanList t 0 α x X)) = 0 := by rw [haarCE_chanList, h1]
    rw [chanList_append, chanList_append]
    calc hsN (chanList t 0 α y (chanList t 0 α B (chanList t 0 α x X)))
        ≤ (28 / 29) ^ T * hsN (chanList t 0 α B (chanList t 0 α x X)) := ih hy h2
      _ ≤ (28 / 29) ^ T * (28 / 29 * hsN X) :=
        mul_le_mul_of_nonneg_left ((hsN_chanList_le_of_isWindow hq hn hB h1).trans
          (mul_le_mul_of_nonneg_left (hsN_chanList_le_hsN α x X) (by norm_num))) (by positivity)
      _ = (28 / 29) ^ (T + 1) * hsN X := by
        rw [pow_succ]
        ring

/-- **The gap of a word with `T` disjoint windows**: `‖M X - E X‖² ≤ (28/29)^T ‖X‖²` for every `X`. -/
theorem hsN_chanList_sub_haarCE_le_of_windows (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} {l : List (Edge n)}
    (hl : HasWindowsL l T IsWindow) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (chanList t 0 α l X - haarCE t 0 α X) ≤ (28 / 29) ^ T * hsN X := by
  have hE := isCondExp_haarCE (n := n) (q := q) t 0 α
  have hZ : haarCE t 0 α (X - haarCE t 0 α X) = 0 := by rw [map_sub, hE.idem, sub_self]
  have e : chanList t 0 α l X - haarCE t 0 α X = chanList t 0 α l (X - haarCE t 0 α X) := by
    rw [map_sub, chanList_haarCE]
  rw [e]
  exact (hsN_chanList_le_of_windows hq hn hl hZ).trans
    (mul_le_mul_of_nonneg_left (hsN_sub_map_le hE X) (by positivity))

end Channel

/-! ## The averages of the statement -/

section Bridge

variable {n q k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The `k`-copy average over `ν` is the twirl on `k` forward and no conjugate copies. -/
theorem moment_submatrix_fwdEquiv (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) :
    moment ν k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) =
      (Rqc.groupTwirl ν (parRepA k 0 R) Y).submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) := by
  ext a b
  rw [Matrix.submatrix_apply, Rqc.groupTwirl_apply]
  simp only [moment, Rqc.mint, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [tensorPow_kronecker_one, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    Matrix.submatrix_apply, coe_parRepA]

/-- The twirl over the law of the circuit `S` is the composition of its gate twirls. -/
theorem groupTwirl_circuitLaw_parRepA {L : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (S : Fin L → Edge n)
    (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.groupTwirl (circuitLaw q S) (parRepA p p' α) Y = chanList p p' α (List.ofFn S) Y := by
  rw [← circChan_eq_chanList, Rqc.groupTwirl_apply]
  ext i j
  simp only [Rqc.mint, circChan, Matrix.of_apply]
  rw [circuitLaw_eq_map, integral_map (continuous_circuitUnitary S).aemeasurable
    ((Rqc.continuous_conj_rep (parRepA p p' α) Y).matrix_elem i j).aestronglyMeasurable]
  rfl

end Bridge

/-! ## The theorems -/

/-- **The gap of a product of different windows**: the proof of `WindowProductGap`. -/
theorem windowProductGap : WindowProductGap := by
  intro q n k L T S hq hn hS R _ _ X
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ,
      X = Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) :=
    ⟨X.submatrix (fwdEquiv n q k R).symm (fwdEquiv n q k R).symm, by
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
  have h := hsN_chanList_sub_haarCE_le_of_windows hq hn ((hasWindows_iff S T IsWindow).1 hS) Y
  have e : moment (circuitLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) =
      (chanList k 0 R (List.ofFn S) Y - haarCE k 0 R Y).submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) := by
    rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_circuitLaw_parRepA]
    rfl
  show hsN (moment (circuitLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
      moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))) ≤
    (28 / 29) ^ T * hsN (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))
  rwa [e, hsN_submatrix_relabel, hsN_submatrix_relabel]

/-- **The spectral gap of every circuit that connects all sites**: the proof of `WindowGap`, the case of one window. -/
theorem windowGap : WindowGap := by
  intro q n k L S hq hn hS R _ _ X
  have h := windowProductGap q n k L 1 S hq hn ((hasWindows_iff S 1 IsWindow).2
    (hasWindowsL_succ.2 ⟨[], List.ofFn S, [], hS, hasWindowsL_zero _ _, by simp⟩)) R X
  rwa [pow_one] at h

end StrongKDesign

end
