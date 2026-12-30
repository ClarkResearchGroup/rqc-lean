import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import Misc.Designs.Sharpenings.Merge.Recursion
import Misc.Designs.Sharpenings.Merge.WindowGapStatement

/-!
# The spectral gap of every circuit that connects all sites, for large local dimension: proof

Proofs of `WindowGapLargeQ` and `WindowProductGapLargeQ`. The theorem `windowProductGap` on the main line
(`Designs/Weak/Relative/HigherMoments/Merging/WindowGap.lean`) has the smaller factor `2q/(q² + 1)` for every `q ≥ 2`
and a shorter proof, which follows one block of sites. Here the squared norm after the twirls of all blocks of a
partition is followed (`procK`). A gate that joins two blocks replaces it by a mean over two partitions, and the mean
of a function `Z ≥ 1` of the partition, the potential, is at most `lam` times its value before the gate (`PotRec`). By
the merging bound the weight of a failed merge is `f = mergeLoss q` for all block sizes, `f < 1/2`. The potential is
`z^m` for a partition with `m` blocks. A gate between two blocks lowers `m` by one with the weight `1 - f`, and
otherwise raises it by at most one. So the mean of the potential changes by the factor `(1 - f)/z + f z`. The best
choice is `z = √((1 - f)/f)`, which gives `2 √(f (1 - f))`.

## Main results

* `PotRec`: the recursion with a potential. **`sqNorm_moment_sub_le_of_potRec`**: the gap from a potential.
* `MergeRecC.potRec`: the recursion with a constant weight `1 - f ≥ 1/2` has the potential `z^m`.
* `gapFactor_le_three_div`, `gapFactor_le_four_fifths`: `gapFactor q ≤ 3/q`, and `gapFactor q ≤ 4/5` for `q ≥ 3`.
* **`windowProductGapLargeQ : WindowProductGapLargeQ`**, **`windowGapLargeQ : WindowGapLargeQ`**.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw fwdEquiv)

/-! ## The recursion with a potential -/

section Gain

variable {n : ℕ}

/-- **The recursion with a potential.** `K l P` is a function of gate words and partitions, and the potential `Z P ≥ 1`
is a function of partitions. Neither depends on the order of the blocks. A gate inside a block does not increase `K`.
A gate that joins two blocks bounds `K` by a mean over the merged partition and the partition `keepGateP` after a failed
merge, and the mean of `Z` with the same weights is at most `lam` times its value before the gate. -/
structure PotRec (lam : ℝ) (Z : List (Finset (Fin n)) → ℝ) (K : List (Edge n) → List (Finset (Fin n)) → ℝ) : Prop where
  perm : ∀ l P P', ValidP P → P.Perm P' → K l P = K l P'
  pot_perm : ∀ P P', P.Perm P' → Z P = Z P'
  one_le_pot : ∀ P, 1 ≤ Z P
  inside : ∀ l P (e : Edge n) A, ValidP P → A ∈ P → e.1.1 ∈ A → e.1.2 ∈ A → K (l ++ [e]) P ≤ K l P
  merge : ∀ l (e : Edge n) A B R, ValidP (A :: B :: R) → e.1.1 ∈ A → e.1.2 ∈ B → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    K (l ++ [e]) (A :: B :: R) ≤ p * K l ((A ∪ B) :: R) + (1 - p) * K l (keepGateP e A B R) ∧
    p * Z ((A ∪ B) :: R) + (1 - p) * Z (keepGateP e A B R) ≤ lam * Z (A :: B :: R)

/-! ## One window -/

variable {lam : ℝ} {Z : List (Finset (Fin n)) → ℝ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ}

/-- The gates of `W` keep a bound `K l P ≤ c Z(P)` for all partitions, and improve it by the factor `lam` at every
partition with a block that some gate of `W` leaves. -/
theorem PotRec.window_step (hK : PotRec lam Z K) (hlam : lam ≤ 1) {c : ℝ} (hc : 0 ≤ c) {l : List (Edge n)}
    (hl : ∀ P, ValidP P → K l P ≤ c * Z P) (W : List (Edge n)) :
    ∀ P, ValidP P → K (l ++ W) P ≤ c * Z P ∧
      ((∃ A ∈ P, ∃ e ∈ W, IsConflict A e) → K (l ++ W) P ≤ lam * (c * Z P)) := by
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
      have key : K (l ++ W ++ [e]) P ≤ lam * (c * Z P) := by
        rw [hK.perm _ _ _ hP hperm, hK.pot_perm _ _ hperm]
        obtain ⟨p, hp, hp', hm, hz⟩ := hK.merge (l ++ W) e A B R hP' h₁ h₂
        have a1 := mul_le_mul_of_nonneg_left (ih _ hP'.merge).1 hp
        have a2 := mul_le_mul_of_nonneg_left (ih _ (hP'.keepGate h₁ h₂)).1 (sub_nonneg.2 hp')
        have hz' := mul_le_mul_of_nonneg_left hz hc
        linarith only [hm, a1, a2, hz']
      have h0 : 0 ≤ c * Z P := mul_nonneg hc (zero_le_one.trans (hK.one_le_pot P))
      exact ⟨key.trans (mul_le_of_le_one_left h0 hlam), fun _ => key⟩

/-- The gates of `W` improve every bound `K l P ≤ c Z(P)` for all partitions by the factor `lam^m`. -/
def WordGain (lam : ℝ) (Z : List (Finset (Fin n)) → ℝ) (K : List (Edge n) → List (Finset (Fin n)) → ℝ) (m : ℕ)
    (W : List (Edge n)) : Prop :=
  ∀ (l : List (Edge n)) (c : ℝ), 0 ≤ c → (∀ P, ValidP P → K l P ≤ c * Z P) →
    ∀ P, ValidP P → K (l ++ W) P ≤ lam ^ m * c * Z P

/-- The gains of two words multiply. -/
theorem WordGain.append (hlam : 0 ≤ lam) {a b : ℕ} {V W : List (Edge n)} (hV : WordGain lam Z K a V)
    (hW : WordGain lam Z K b W) : WordGain lam Z K (a + b) (V ++ W) := by
  intro l c hc hl P hP
  have h := hW (l ++ V) (lam ^ a * c) (mul_nonneg (pow_nonneg hlam a) hc) (hV l c hc hl) P hP
  rw [List.append_assoc] at h
  refine h.trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- A window improves the bound by the factor `lam`, if `K` is at most `0` at partitions with a block that contains
all sites. -/
theorem PotRec.wordGain_of_isWindow (hK : PotRec lam Z K) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hn : 1 ≤ n)
    (h0 : ∀ l P, ValidP P → Finset.univ ∈ P → K l P ≤ 0) {W : List (Edge n)} (hW : IsWindow W) :
    WordGain lam Z K 1 W := by
  intro l c hc hl P hP
  rw [pow_one, mul_assoc]
  obtain ⟨A, hA, hx⟩ := hP.2 ⟨0, hn⟩
  by_cases hu : A = Finset.univ
  · subst hu
    exact (h0 _ P hP hA).trans (mul_nonneg hlam (mul_nonneg hc (zero_le_one.trans (hK.one_le_pot P))))
  · have hV : ¬ Absorbed A := by
      rintro (h | h)
      · exact Finset.ne_empty_of_mem hx h
      · exact hu h
    obtain ⟨e, he, hc'⟩ := Coins.exists_conflict_of_isWindow hW hV
    exact (hK.window_step hlam1 hc hl W P hP).2 ⟨A, hA, e, he, hc'⟩

/-- If `W` and its reverse gain one factor, then `mirrorPow W r` gains `2^r` factors. -/
theorem wordGain_mirrorPow (hlam : 0 ≤ lam) {W : List (Edge n)} (h : WordGain lam Z K 1 W)
    (h' : WordGain lam Z K 1 W.reverse) (r : ℕ) :
    WordGain lam Z K (2 ^ r) (mirrorPow W r) ∧ WordGain lam Z K (2 ^ r) (mirrorPow W r).reverse := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact ⟨h, h'⟩
  | succ r ih =>
    have h1 := ih.1.append hlam ih.2
    rw [← two_mul, ← pow_succ'] at h1
    refine ⟨h1, ?_⟩
    rw [mirrorPow_succ, List.reverse_append, List.reverse_reverse]
    exact h1

end Gain

section Contraction

variable {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- If `E X = 0`, then `procK` vanishes at a partition with a block that contains all sites. -/
theorem procK_eq_zero_of_univ_mem {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : haarCE t 0 α X = 0)
    (l : List (Edge n)) {P : List (Finset (Fin n))} (hP : ValidP P) (hu : Finset.univ ∈ P) :
    procK t α X l P = 0 := by
  have h0 : regionCE t 0 α Finset.univ (chanList t 0 α l X) = 0 := by
    rw [← haarCE_eq_regionCE_univ, haarCE_chanList, hX]
  unfold procK
  rw [← partCE_regionCE t α hP.1 hu (Finset.Subset.refl _) (chanList t 0 α l X), h0, map_zero]
  simp [hsN]

/-- **One window contracts.** If `E X = 0` and `procK X` has a potential with the factor `lam`, then
`‖M X‖² ≤ lam ‖X‖²` for the average `M` of a window. -/
theorem hsN_chanList_le_of_potRec {lam : ℝ} {Z : List (Finset (Fin n)) → ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W) {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hK : PotRec lam Z (procK t α X)) (hX : haarCE t 0 α X = 0) :
    hsN (chanList t 0 α W X) ≤ lam * hsN X := by
  have h0 : ∀ l P, ValidP P → Finset.univ ∈ P → procK t α X l P ≤ 0 := fun l P hP hu =>
    (procK_eq_zero_of_univ_mem hX l hP hu).le
  have hs : ∀ P, ValidP P → procK t α X [] P ≤ hsN X * Z P := fun P hP => by
    show hsN (partCE t α P X) ≤ _
    exact (hsN_map_le (isCondExp_partCE t α hP.1) X).trans
      (le_mul_of_one_le_right (hsN_nonneg X) (hK.one_le_pot P))
  refine hsN_chanList_le_of_mirrorPow t α (C := Z (singlesP n)) hlam W X fun r => ?_
  have h := (wordGain_mirrorPow hlam.le (hK.wordGain_of_isWindow hlam.le hlam1 (by omega) h0 hW)
    (hK.wordGain_of_isWindow hlam.le hlam1 (by omega) h0 (isWindow_reverse hW)) r).1 [] (hsN X) (hsN_nonneg X) hs
    (singlesP n) (validP_singlesP n)
  have hg : ∀ x : Fin n, ∃ e ∈ mirrorPow W r, e.1.1 = x ∨ e.1.2 = x := fun x => by
    obtain ⟨e, he, hex⟩ := exists_gate_of_isWindow hn hW x
    exact ⟨e, mem_mirrorPow he r, hex⟩
  unfold procK at h
  rw [List.nil_append, partCE_chanList_singlesP t α hg] at h
  exact h.trans (le_of_eq (by ring))

end Contraction

section Bridge

variable {n q k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- **The gap from a potential.** If the squared norms `procK Y` of all matrices `Y` satisfy the recursion with a
potential with the factor `lam`, `0 < lam ≤ 1`, then a circuit with `T` disjoint windows on `n ≥ 2` sites satisfies
`‖M X - E X‖² ≤ lam^T ‖X‖²` for every `X`. -/
theorem sqNorm_moment_sub_le_of_potRec {lam : ℝ} {Z : List (Finset (Fin n)) → ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hn : 2 ≤ n) (hK : ∀ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ, PotRec lam Z (procK k R Y)) {L T : ℕ}
    {S : Fin L → Edge n} (hS : HasWindows S T IsWindow)
    (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ) :
    sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ lam ^ T * sqNorm X :=
  sqNorm_moment_sub_le_of_windows hlam.le (fun hB _ hY => hsN_chanList_le_of_potRec hlam hlam1 hn hB (hK _) hY) hS X

end Bridge

/-! ## The potential -/

/-- **The potential for a constant weight.** If a gate between two blocks merges them with the weight `1 - f`,
`0 < f ≤ 1/2`, then `z ^ (number of blocks)` with `z = √((1 - f)/f)` is a potential with the factor `√(4 f (1 - f))`. -/
theorem MergeRecC.potRec {n : ℕ} {f : ℝ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRecC (1 - f) K)
    (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) :
    PotRec (√(4 * f * (1 - f))) (fun P => √((1 - f) / f) ^ nBlocks P) K := by
  have hc : 0 ≤ 1 - f := by linarith only [hf1]
  have hz1 : 1 ≤ √((1 - f) / f) := by
    rw [Real.one_le_sqrt, one_le_div hf0]
    linarith only [hf1]
  have hz2 : f * √((1 - f) / f) ^ 2 = 1 - f := by
    rw [Real.sq_sqrt (div_nonneg hc hf0.le), mul_div_assoc', div_eq_iff hf0.ne']
    ring
  have hlz : √(4 * f * (1 - f)) * √((1 - f) / f) = 2 * (1 - f) := by
    have e : 4 * f * (1 - f) * ((1 - f) / f) = (2 * (1 - f)) ^ 2 := by
      rw [mul_div_assoc', div_eq_iff hf0.ne']
      ring
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hf0.le) hc), e,
      Real.sqrt_sq (mul_nonneg (by norm_num) hc)]
  generalize √((1 - f) / f) = z at hz1 hz2 hlz ⊢
  generalize √(4 * f * (1 - f)) = lam at hlz ⊢
  exact {
    perm := hK.perm
    pot_perm := fun P P' h => by
      have e : nBlocks P = nBlocks P' := h.countP_eq _
      show z ^ nBlocks P = z ^ nBlocks P'
      rw [e]
    one_le_pot := fun P => one_le_pow₀ hz1
    inside := hK.inside
    merge := fun l e A B R hP h₁ h₂ => by
      refine ⟨1 - f, hc, by linarith only [hf0], hK.merge l e A B R hP h₁ h₂, ?_⟩
      show (1 - f) * z ^ nBlocks ((A ∪ B) :: R) + (1 - (1 - f)) * z ^ nBlocks (keepGateP e A B R) ≤
        lam * z ^ nBlocks (A :: B :: R)
      have hk := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (nBlocks_keepGateP_le (R := R) h₁ h₂)) hf0.le
      rw [← nBlocks_merge (R := R) h₁ h₂] at hk ⊢
      generalize nBlocks ((A ∪ B) :: R) = s at hk ⊢
      rw [sub_sub_cancel]
      calc (1 - f) * z ^ s + f * z ^ nBlocks (keepGateP e A B R)
          ≤ (1 - f) * z ^ s + f * z ^ (s + 1 + 1) := by linarith only [hk]
        _ = z ^ s * (1 - f) + z ^ s * (f * z ^ 2) := by ring
        _ = z ^ s * (lam * z) := by
          rw [hz2, hlz]
          ring
        _ = lam * z ^ (s + 1) := by ring }

/-! ## The factor -/

theorem mergeLoss_pos (q : ℕ) : 0 < mergeLoss q := by
  unfold mergeLoss
  split_ifs <;> positivity

theorem gapFactor_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gapFactor q := by
  have h := mergeLoss_le hq
  exact Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) (mergeLoss_pos q)) (by linarith only [h]))

theorem gapFactor_le_one (q : ℕ) : gapFactor q ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  linarith only [sq_nonneg (1 - 2 * mergeLoss q)]

/-- For `q ≥ 3` the factor is at most `4/5`. -/
theorem gapFactor_le_four_fifths {q : ℕ} (hq : 3 ≤ q) : gapFactor q ≤ 4 / 5 := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hf : mergeLoss q ≤ 1 / 5 := by
    rw [mergeLoss, ite_eq_right (by omega), div_le_iff₀ (by positivity)]
    nlinarith only [h3]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h := mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 (hf.trans (by norm_num : (1 : ℝ) / 5 ≤ 4 / 5)))
  linarith only [h]

/-- The factor is at most `3/q`, so it tends to `0` for large `q`. -/
theorem gapFactor_le_three_div {q : ℕ} (hq : 2 ≤ q) : gapFactor q ≤ 3 / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rcases hq.eq_or_lt with rfl | h3
  · rw [show mergeLoss 2 = 9 / 20 from ite_eq_left rfl]
    norm_num
  · have h1 : 4 * mergeLoss q ≤ (3 / q) ^ 2 := by
      rw [mergeLoss, ite_eq_right (by omega), div_pow, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (pow_pos hq0 2)]
      linarith only [sq_nonneg (q : ℝ)]
    linarith only [h1, sq_nonneg (mergeLoss q)]

/-! ## The theorems -/

/-- **The gap of a product of different windows, with a factor that depends on `q`**: the proof of
`WindowProductGapLargeQ`. -/
theorem windowProductGapLargeQ : WindowProductGapLargeQ := fun q n k _ _ _ hq hn hS R _ _ X =>
  sqNorm_moment_sub_le_of_potRec (gapFactor_pos hq) (gapFactor_le_one q) hn
    (fun Y => (mergeRecursionBound n q k R Y hq).potRec (mergeLoss_pos q)
      ((mergeLoss_le hq).trans (by norm_num))) hS X

/-- **The spectral gap of every circuit that connects all sites, with a factor that depends on `q`**: the proof of
`WindowGapLargeQ`. -/
theorem windowGapLargeQ : WindowGapLargeQ := by
  intro q n k L S hq hn hS R _ _ X
  have h := windowProductGapLargeQ q n k L 1 S hq hn (hasWindows_one hS) R X
  rwa [pow_one] at h

end StrongKDesign

end
