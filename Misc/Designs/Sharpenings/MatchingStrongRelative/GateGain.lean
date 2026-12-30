import Misc.Designs.Sharpenings.MatchingStrongRelative.CopyStrings
import Misc.Designs.Sharpenings.MatchingStrongRelative.CornerMoments

/-!
# The factor of one gate on operators that are excited at one of its two sites

## Main results

* `GateGain n q j m`: an averaged gate on a pair of sites multiplies the squared norm of an operator that is excited at
  exactly one of the two sites, in exactly `i` copies, by at most `2 m i`.
* **`gateGain_siteMax`**: for qubits this holds with `m = siteMax`.

The factor `2` allows for superpositions of operators excited at the first and at the second site.

## Proof

Fix the string at all other sites, and the copies outside of `S`, where the string is the identity at both sites. The
twirl acts on the remaining factor `((ℂ²)^{⊗2})^{⊗S}` only. For an operator `x` on the first site, `‖P (x ⊗ 1)‖²` is
`⟨x, cornerMean x⟩` in the coordinates of `x` with respect to `halfPauli`. The Weyl operators of a qubit are the Pauli
matrices up to order and phase. The exchange of the two sites is a gate, so the bound for the second site is the same, and
`‖P (x ⊗ 1 + 1 ⊗ y)‖² ≤ 2 ‖P (x ⊗ 1)‖² + 2 ‖P (1 ⊗ y)‖²`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (edgeT)
open Rqc (hsRe pauliMat halfPauli)

variable {n j : ℕ}

/-- **The factor of one gate.** `S` is the set of copies in which the string is not the identity at the excited site. -/
def GateGain (n q j : ℕ) [NeZero q] (m : ℕ → ℝ) : Prop :=
  ∀ (e : Edge n) (S : Finset (Fin j)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ), S.Nonempty →
    (∀ s, coef X s ≠ 0 → (copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅) ∨ (copySupp s e.1.1 = ∅ ∧ copySupp s e.1.2 = S)) →
      hsN (edgeTwirlR q j e X) ≤ 2 * m S.card * hsN X

/-! ## The Weyl operators of a qubit -/

/-- The label of the Pauli matrix `σ_b`. -/
def labOf (b : Fin 3) : Fin 2 × Fin 2 := if b = 0 then (1, 0) else if b = 1 then (1, 1) else (0, 1)

/-- The Pauli matrix of a label that is not `0`. -/
def idxOf (l : Fin 2 × Fin 2) : Fin 3 := if l = (1, 0) then 0 else if l = (1, 1) then 1 else 2

/-- The phase between the Weyl operator and the Pauli matrix. -/
def phase (b : Fin 3) : ℂ := if b = 1 then -Complex.I else 1

theorem labOf_idxOf : ∀ l : Fin 2 × Fin 2, l ≠ 0 → labOf (idxOf l) = l := by decide

theorem idxOf_labOf : ∀ b : Fin 3, idxOf (labOf b) = b := by decide

theorem labOf_ne_zero : ∀ b : Fin 3, labOf b ≠ 0 := by decide

theorem norm_phase (b : Fin 3) : ‖phase b‖ = 1 := by
  by_cases h : b = 1
  · have h' : phase b = -Complex.I := ite_eq_left h
    rw [h', norm_neg, Complex.norm_I]
  · have h' : phase b = 1 := ite_eq_right h
    rw [h', norm_one]

theorem omega_two_eq : omega 2 = -1 := by
  rw [omega, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem weyl_two_eq (a b x y : Fin 2) :
    weyl 2 (a, b) x y = if x = y + a then (-1 : ℂ) ^ ((b : ℕ) * (y : ℕ)) else 0 := by
  rw [← omega_two_eq]
  rfl

theorem weyl_labOf (b : Fin 3) : weyl 2 (labOf b) = phase b • pauliMat b := by
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul]
  rcases h3 b with rfl | rfl | rfl
  · have e1 : labOf 0 = (1, 0) := by decide
    have e2 : phase 0 = 1 := ite_eq_right (by decide)
    rw [e1, e2, weyl_two_eq]
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> simp [pauliMat]
  · have e1 : labOf 1 = (1, 1) := by decide
    have e2 : phase 1 = -Complex.I := ite_eq_left rfl
    rw [e1, e2, weyl_two_eq]
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> simp [pauliMat]
  · have e1 : labOf 2 = (0, 1) := by decide
    have e2 : phase 2 = 1 := ite_eq_right (by decide)
    rw [e1, e2, weyl_two_eq]
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> simp [pauliMat]

theorem wpair_labOf (b : Fin 3) : wpair 2 (labOf b, 0) = (2 * phase b) • halfPauli b := by
  show weyl 2 (labOf b) ⊗ₖ weyl 2 0 = _
  rw [weyl_labOf, weyl_zero', halfPauli, smul_smul, Matrix.smul_kronecker,
    show 2 * phase b * (1 / 2 : ℂ) = phase b by ring]

theorem conjTranspose_halfPauli (a : Fin 3) : (halfPauli a)ᴴ = halfPauli a :=
  (Rqc.Weingarten.isTracelessFamily_halfPauli.isHermitian a).eq

theorem trace_halfPauli_conj (u : UG (Fin 2 × Fin 2)) (a b : Fin 3) :
    (halfPauli a * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
      (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ)).trace = (adj3 u a b : ℂ) := by
  have h1 : star (halfPauli a * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
      (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ)).trace =
        (halfPauli a * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
          (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ)).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_halfPauli]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 := (Complex.conj_eq_iff_re.1 h1).symm
  have h3 : halfPauli a * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
      (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) =
        halfPauli a * (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
          (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
  refine h2.trans ?_
  rw [h3]
  rfl

theorem gateCoef_labOf (u : UG (Fin 2 × Fin 2)) (a b : Fin 3) :
    gateCoef (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (labOf a, 0) (labOf b, 0) =
      star (phase a) * phase b * (adj3 u a b : ℂ) := by
  have h1 : ((2 * phase a) • halfPauli a)ᴴ * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
      ((2 * phase b) • halfPauli b) * (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) =
        (star (2 * phase a) * (2 * phase b)) • (halfPauli a * ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
          halfPauli b * (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ)) := by
    have e1 : (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * ((2 * phase b) • halfPauli b) *
        (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ = (2 * phase b) •
          ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * halfPauli b *
            (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Matrix.conjTranspose_smul, conjTranspose_halfPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : star (2 : ℂ) = 2 := by simp
  have h3 : ((2 : ℕ) : ℂ) = 2 := Nat.cast_ofNat
  rw [gateCoef, wpair_labOf, wpair_labOf, h1, Matrix.trace_smul, trace_halfPauli_conj, smul_eq_mul, star_mul', h2, h3]
  ring

/-! ## The strings that are excited at the first site, in the copies `S` -/

variable {e : Edge n} {S : Finset (Fin j)}

/-- The strings that are excited at the first site of `e`, exactly in the copies of `S`, and not at the second site. -/
def FirstIn (e : Edge n) (S : Finset (Fin j)) (s : Fin j → PString n 2) : Prop :=
  copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅

theorem FirstIn.mem_iff {s : Fin j → PString n 2} (h : FirstIn e S s) (c : Fin j) : c ∈ S ↔ s c e.1.1 ≠ 0 := by
  have h1 : c ∈ copySupp s e.1.1 ↔ s c e.1.1 ≠ 0 := mem_copySupp
  rwa [h.1] at h1

theorem FirstIn.fst_eq_zero {s : Fin j → PString n 2} (h : FirstIn e S s) {c : Fin j} (hc : c ∉ S) :
    s c e.1.1 = 0 :=
  Classical.byContradiction fun h' => hc ((h.mem_iff c).2 h')

theorem FirstIn.snd_eq_zero {s : Fin j → PString n 2} (h : FirstIn e S s) (c : Fin j) : s c e.1.2 = 0 := by
  by_contra h'
  have h1 : c ∈ copySupp s e.1.2 := mem_copySupp.2 h'
  rw [h.2] at h1
  exact Finset.notMem_empty c h1

/-- The string `t` with the labels of `w` at the first site of `e` in the copies of `S`. -/
def glue (e : Edge n) (S : Finset (Fin j)) (t : Fin j → PString n 2) (w : S → Fin 3) : Fin j → PString n 2 :=
  fun c k => if h : c ∈ S ∧ k = e.1.1 then labOf (w ⟨c, h.1⟩) else t c k

/-- The labels of `t` at the first site of `e` in the copies of `S`. -/
def word (e : Edge n) (S : Finset (Fin j)) (t : Fin j → PString n 2) : S → Fin 3 := fun c => idxOf (t c.1 e.1.1)

theorem glue_mem (t : Fin j → PString n 2) (w : S → Fin 3) {c : Fin j} (hc : c ∈ S) :
    glue e S t w c e.1.1 = labOf (w ⟨c, hc⟩) := by
  have h : c ∈ S ∧ e.1.1 = e.1.1 := ⟨hc, rfl⟩
  unfold glue
  rw [dite_eq_left h]

theorem glue_off (t : Fin j → PString n 2) (w : S → Fin 3) (c : Fin j) {k : Fin n} (hk : k ≠ e.1.1) :
    glue e S t w c k = t c k := by
  have h : ¬ (c ∈ S ∧ k = e.1.1) := fun h => hk h.2
  unfold glue
  rw [dite_eq_right h]

theorem glue_notMem (t : Fin j → PString n 2) (w : S → Fin 3) {c : Fin j} (hc : c ∉ S) (k : Fin n) :
    glue e S t w c k = t c k := by
  have h : ¬ (c ∈ S ∧ k = e.1.1) := fun h => hc h.1
  unfold glue
  rw [dite_eq_right h]

theorem word_glue (t : Fin j → PString n 2) (w : S → Fin 3) : word e S (glue e S t w) = w := by
  funext c
  show idxOf (glue e S t w c.1 e.1.1) = w c
  rw [glue_mem t w c.2, idxOf_labOf]

theorem glue_glue (t : Fin j → PString n 2) (w w' : S → Fin 3) : glue e S (glue e S t w) w' = glue e S t w' := by
  funext c k
  by_cases hk : k = e.1.1
  · by_cases hc : c ∈ S
    · rw [hk, glue_mem _ w' hc, glue_mem _ w' hc]
    · rw [glue_notMem _ w' hc, glue_notMem _ w hc, glue_notMem _ w' hc]
  · rw [glue_off _ w' c hk, glue_off _ w c hk, glue_off _ w' c hk]

theorem glue_word {t : Fin j → PString n 2} (ht : FirstIn e S t) : glue e S t (word e S t) = t := by
  funext c k
  by_cases hk : k = e.1.1
  · by_cases hc : c ∈ S
    · rw [hk, glue_mem _ _ hc]
      exact labOf_idxOf _ ((ht.mem_iff c).1 hc)
    · exact glue_notMem _ _ hc k
  · exact glue_off _ _ c hk

theorem snd_ne_fst (e : Edge n) : e.1.2 ≠ e.1.1 := fun h => e.2 h.symm

theorem firstIn_glue {t : Fin j → PString n 2} (ht : FirstIn e S t) (w : S → Fin 3) :
    FirstIn e S (glue e S t w) := by
  refine ⟨?_, ?_⟩
  · ext c
    rw [mem_copySupp]
    by_cases hc : c ∈ S
    · rw [glue_mem t w hc]
      exact ⟨fun _ => hc, fun _ => labOf_ne_zero _⟩
    · rw [glue_notMem t w hc]
      exact ⟨fun h => absurd (ht.fst_eq_zero hc) h, fun h => absurd h hc⟩
  · refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    have h1 := mem_copySupp.1 hc
    rw [glue_off t w c (snd_ne_fst e)] at h1
    exact h1 (ht.snd_eq_zero c)

/-! ## One gate on these strings -/

/-- The coordinates of `X` at the strings `glue e S t w`, with the phases of the Weyl operators. -/
def cornerVec (e : Edge n) (S : Finset (Fin j)) (X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ)
    (t : Fin j → PString n 2) (w : S → Fin 3) : ℂ := (∏ c, phase (w c)) * coef X (glue e S t w)

theorem norm_prod_phase (w : S → Fin 3) : ‖∏ c, phase (w c)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun c _ => norm_phase _

theorem norm_cornerVec (X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ) (t : Fin j → PString n 2) (w : S → Fin 3) :
    ‖cornerVec e S X t w‖ = ‖coef X (glue e S t w)‖ := by
  rw [cornerVec, norm_mul, norm_prod_phase, one_mul]

/-- The factors of the copies between two of these strings. -/
theorem prod_stepCoef_glue {t : Fin j → PString n 2} (ht : FirstIn e S t) (w w' : S → Fin 3)
    (u : UG (Fin 2 × Fin 2)) :
    ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (glue e S t w' c) =
      ∏ c : S, (star (phase (w c)) * phase (w' c) * (adj3 u (w c) (w' c) : ℂ)) := by
  have h3 : ∀ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (glue e S t w' c) =
      gateCoef (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c e.1.1, glue e S t w c e.1.2)
        (glue e S t w' c e.1.1, glue e S t w' c e.1.2) := fun c => by
    have hoff : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → glue e S t w' c k = glue e S t w c k := fun k h1 _ => by
      rw [glue_off t w' c h1, glue_off t w c h1]
    unfold stepCoef
    rw [ite_eq_left hoff]
  have hin : ∀ c : S, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c.1)
      (glue e S t w' c.1) = star (phase (w c)) * phase (w' c) * (adj3 u (w c) (w' c) : ℂ) := fun c => by
    rw [h3 c.1, glue_mem t w c.2, glue_mem t w' c.2, glue_off t w c.1 (snd_ne_fst e),
      glue_off t w' c.1 (snd_ne_fst e), ht.snd_eq_zero c.1]
    exact gateCoef_labOf u (w c) (w' c)
  have hout : ∀ c, c ∉ S → stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c)
      (glue e S t w' c) = 1 := fun c hc => by
    rw [h3 c, glue_notMem t w hc, glue_notMem t w hc, glue_notMem t w' hc, glue_notMem t w' hc, ht.fst_eq_zero hc,
      ht.snd_eq_zero c]
    exact gateCoef_zero_zero u.2
  refine (Finset.prod_subset (Finset.subset_univ S) fun c _ hc => hout c hc).symm.trans ?_
  refine (Finset.prod_coe_sort S fun c => stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (glue e S t w c) (glue e S t w' c)).symm.trans ?_
  exact Finset.prod_congr rfl fun c _ => hin c

/-- The conjugation by one gate acts on these strings by the corner `adj3 u`. -/
theorem coef_conjGate_glue {X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → FirstIn e S s) {t : Fin j → PString n 2} (ht : FirstIn e S t) (w : S → Fin 3)
    (u : UG (Fin 2 × Fin 2)) : coef (conjGate e X u) (glue e S t w) =
      star (∏ c, phase (w c)) * tensAct S (adj3 u) (cornerVec e S X t) w := by
  have hinj : Function.Injective (glue e S t) := fun w w' h =>
    (word_glue t w).symm.trans ((congrArg (word e S) h).trans (word_glue t w'))
  -- only the strings `glue e S t w'` contribute
  have h1 : ∑ s, coef X s * ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (s c) =
      ∑ w' : S → Fin 3, coef X (glue e S t w') *
        ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (glue e S t w' c) := by
    have h0 : ∑ s ∈ Finset.univ.image (glue e S t), coef X s *
        ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (s c) =
          ∑ w' : S → Fin 3, coef X (glue e S t w') *
            ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (glue e S t w' c) :=
      Finset.sum_image fun a _ b _ h => hinj h
    refine Eq.trans ?_ h0
    refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_).symm
    by_contra hne
    have hs1 := hX s (left_ne_zero_of_mul hne)
    have hs2 := right_ne_zero_of_mul hne
    refine hs (Finset.mem_image.2 ⟨word e S s, Finset.mem_univ _, ?_⟩)
    funext c k
    by_cases hk : k = e.1.1
    · by_cases hc : c ∈ S
      · rw [hk, glue_mem _ _ hc]
        exact labOf_idxOf _ ((hs1.mem_iff c).1 hc)
      · rw [hk, glue_notMem _ _ hc, ht.fst_eq_zero hc, hs1.fst_eq_zero hc]
    · rw [glue_off _ _ c hk]
      by_cases hk2 : k = e.1.2
      · rw [hk2, ht.snd_eq_zero c, hs1.snd_eq_zero c]
      · have h2 := (of_stepCoef_ne_zero u.2 (Finset.prod_ne_zero_iff.1 hs2 c (Finset.mem_univ c))).1 k hk hk2
        rw [h2, glue_off t w c hk]
  have h4 : ∀ w' : S → Fin 3, coef X (glue e S t w') *
      ∏ c, stepCoef e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (glue e S t w c) (glue e S t w' c) =
        star (∏ c, phase (w c)) * (((∏ c, adj3 u (w c) (w' c) : ℝ) : ℂ) * cornerVec e S X t w') := fun w' => by
    rw [prod_stepCoef_glue ht w w' u, Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_prod, Complex.ofReal_prod,
      cornerVec]
    ring
  rw [coef_conjGate, h1, Finset.sum_congr rfl fun w' _ => h4 w', ← Finset.mul_sum]
  rfl

/-- The averaged gate acts on these strings by `cornerMean`. -/
theorem coef_edgeT_glue {X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → FirstIn e S s) {t : Fin j → PString n 2} (ht : FirstIn e S t) (w : S → Fin 3) :
    coef (edgeT 2 j e X) (glue e S t w) =
      star (∏ c, phase (w c)) * cornerMean S (cornerVec e S X t) w := by
  have h1 : coef (edgeT 2 j e X) (glue e S t w) =
      ∫ u : UG (Fin 2 × Fin 2), star (∏ c, phase (w c)) * tensAct S (adj3 u) (cornerVec e S X t) w
        ∂haar (Fin 2 × Fin 2) := by
    rw [coef_edgeT]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => coef_conjGate_glue hX ht w u)
  exact h1.trans (integral_const_mul _ _)

/-- The strings `FirstIn e S` as a finite set. -/
def firstSet (e : Edge n) (S : Finset (Fin j)) : Finset (Fin j → PString n 2) :=
  Finset.univ.filter fun s => copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅

theorem mem_firstSet {s : Fin j → PString n 2} : s ∈ firstSet e S ↔ FirstIn e S s := by
  rw [firstSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ s, h⟩⟩

/-- Replacing the labels in the copies of `S` by all words counts every string equally often. -/
theorem sum_firstSet_glue (F : (Fin j → PString n 2) → ℝ) :
    ∑ t ∈ firstSet e S, ∑ w : S → Fin 3, F (glue e S t w) =
      (Fintype.card (S → Fin 3) : ℝ) * ∑ t ∈ firstSet e S, F t := by
  have h1 : ∑ p ∈ firstSet e S ×ˢ (Finset.univ : Finset (S → Fin 3)), F (glue e S p.1 p.2) =
      ∑ p ∈ firstSet e S ×ˢ (Finset.univ : Finset (S → Fin 3)), F p.1 := by
    refine Finset.sum_nbij' (fun p => (glue e S p.1 p.2, word e S p.1)) (fun p => (glue e S p.1 p.2, word e S p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_product.2
        ⟨mem_firstSet.2 (firstIn_glue (mem_firstSet.1 (Finset.mem_product.1 hp).1) p.2), Finset.mem_univ _⟩
    · intro p hp
      exact Finset.mem_product.2
        ⟨mem_firstSet.2 (firstIn_glue (mem_firstSet.1 (Finset.mem_product.1 hp).1) p.2), Finset.mem_univ _⟩
    · intro p hp
      refine Prod.ext ?_ ?_
      · show glue e S (glue e S p.1 p.2) (word e S p.1) = p.1
        rw [glue_glue, glue_word (mem_firstSet.1 (Finset.mem_product.1 hp).1)]
      · exact word_glue p.1 p.2
    · intro p hp
      refine Prod.ext ?_ ?_
      · show glue e S (glue e S p.1 p.2) (word e S p.1) = p.1
        rw [glue_glue, glue_word (mem_firstSet.1 (Finset.mem_product.1 hp).1)]
      · exact word_glue p.1 p.2
    · exact fun p _ => rfl
  calc ∑ t ∈ firstSet e S, ∑ w : S → Fin 3, F (glue e S t w)
      = ∑ p ∈ firstSet e S ×ˢ (Finset.univ : Finset (S → Fin 3)), F (glue e S p.1 p.2) :=
        (Finset.sum_product' _ _ fun t w => F (glue e S t w)).symm
    _ = ∑ p ∈ firstSet e S ×ˢ (Finset.univ : Finset (S → Fin 3)), F p.1 := h1
    _ = ∑ t ∈ firstSet e S, ∑ _w : S → Fin 3, F t := Finset.sum_product' _ _ fun t _ => F t
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- The bound for the strings with fixed labels outside of the first site in the copies of `S`. -/
theorem sum_glue_re_le {X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → FirstIn e S s) {t : Fin j → PString n 2} (ht : FirstIn e S t) :
    ∑ w : S → Fin 3, (star (coef X (glue e S t w)) * coef (edgeT 2 j e X) (glue e S t w)).re ≤
      siteMax S.card * ∑ w : S → Fin 3, ‖coef X (glue e S t w)‖ ^ 2 := by
  have h1 := re_sum_cornerMean_le (κ := S) (cornerVec e S X t)
  rw [Fintype.card_coe, Complex.re_sum] at h1
  have h2 : ∀ w : S → Fin 3, star (coef X (glue e S t w)) * coef (edgeT 2 j e X) (glue e S t w) =
      star (cornerVec e S X t w) * cornerMean S (cornerVec e S X t) w := fun w => by
    rw [coef_edgeT_glue hX ht w, show cornerVec e S X t w = (∏ c, phase (w c)) * coef X (glue e S t w) from rfl,
      star_mul']
    ring
  have h3 : ∀ w : S → Fin 3, ‖cornerVec e S X t w‖ ^ 2 = ‖coef X (glue e S t w)‖ ^ 2 := fun w => by
    rw [norm_cornerVec]
  rw [Finset.sum_congr rfl fun w _ => congrArg Complex.re (h2 w), ← Finset.sum_congr rfl fun w _ => h3 w]
  exact h1

/-- One excited site, at the first site of the pair. -/
theorem hsN_edgeTwirlR_le_of_first (e : Edge n) (S : Finset (Fin j))
    (X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ)
    (h : ∀ s, coef X s ≠ 0 → copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅) :
    hsN (edgeTwirlR 2 j e X) ≤ siteMax S.card * hsN X := by
  have hX : ∀ s, coef X s ≠ 0 → FirstIn e S s := h
  have hzero : ∀ s, s ∉ firstSet e S → coef X s = 0 := fun s hs =>
    Classical.byContradiction fun h' => hs (mem_firstSet.2 (hX s h'))
  have e1 : hsN (edgeTwirlR 2 j e X) = ((2 : ℕ) : ℝ) ^ (n * j) *
      ∑ t ∈ firstSet e S, (star (coef X t) * coef (edgeT 2 j e X) t).re := by
    have h1 : hsN (edgeTwirlR 2 j e X) = hsRe X (edgeT 2 j e X) := Rqc.hsRe_proj_self (isHSProjection_edgeT e) X
    rw [h1, hsRe_eq_sum_coef one_le_two]
    refine congrArg (fun r : ℝ => ((2 : ℕ) : ℝ) ^ (n * j) * r)
      (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
    rw [hzero t ht, star_zero, zero_mul, Complex.zero_re]
  have e2 : hsN X = ((2 : ℕ) : ℝ) ^ (n * j) * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2 := by
    rw [hsN_eq_sum_coef one_le_two]
    refine congrArg (fun r : ℝ => ((2 : ℕ) : ℝ) ^ (n * j) * r)
      (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
    rw [hzero t ht, norm_zero, zero_pow two_ne_zero]
  have hcard : (0 : ℝ) < Fintype.card (S → Fin 3) := by exact_mod_cast Fintype.card_pos
  have key : ∑ t ∈ firstSet e S, (star (coef X t) * coef (edgeT 2 j e X) t).re ≤
      siteMax S.card * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hcard
    have h1 := sum_firstSet_glue (e := e) (S := S) fun t => (star (coef X t) * coef (edgeT 2 j e X) t).re
    have h2 := sum_firstSet_glue (e := e) (S := S) fun t => ‖coef X t‖ ^ 2
    have h3 : ∑ t ∈ firstSet e S, ∑ w : S → Fin 3,
        (star (coef X (glue e S t w)) * coef (edgeT 2 j e X) (glue e S t w)).re ≤
          ∑ t ∈ firstSet e S, siteMax S.card * ∑ w : S → Fin 3, ‖coef X (glue e S t w)‖ ^ 2 :=
      Finset.sum_le_sum fun t ht => sum_glue_re_le hX (mem_firstSet.1 ht)
    rw [← Finset.mul_sum] at h3
    calc (Fintype.card (S → Fin 3) : ℝ) * ∑ t ∈ firstSet e S, (star (coef X t) * coef (edgeT 2 j e X) t).re
        = ∑ t ∈ firstSet e S, ∑ w : S → Fin 3,
            (star (coef X (glue e S t w)) * coef (edgeT 2 j e X) (glue e S t w)).re := h1.symm
      _ ≤ siteMax S.card * ∑ t ∈ firstSet e S, ∑ w : S → Fin 3, ‖coef X (glue e S t w)‖ ^ 2 := h3
      _ = siteMax S.card * ((Fintype.card (S → Fin 3) : ℝ) * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2) :=
          congrArg (fun r : ℝ => siteMax S.card * r) h2
      _ = (Fintype.card (S → Fin 3) : ℝ) * (siteMax S.card * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2) := by ring
  rw [e1, e2]
  calc ((2 : ℕ) : ℝ) ^ (n * j) * ∑ t ∈ firstSet e S, (star (coef X t) * coef (edgeT 2 j e X) t).re
      ≤ ((2 : ℕ) : ℝ) ^ (n * j) * (siteMax S.card * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg (Nat.cast_nonneg _) _)
    _ = siteMax S.card * (((2 : ℕ) : ℝ) ^ (n * j) * ∑ t ∈ firstSet e S, ‖coef X t‖ ^ 2) := by ring

/-- The averaged gate does not depend on the order of its two sites. -/
theorem hsN_edgeTwirlR_le_of_second (e : Edge n) (S : Finset (Fin j))
    (X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ)
    (h : ∀ s, coef X s ≠ 0 → copySupp s e.1.1 = ∅ ∧ copySupp s e.1.2 = S) :
    hsN (edgeTwirlR 2 j e X) ≤ siteMax S.card * hsN X := by
  have h1 : hsN (edgeT 2 j (revEdge e) X) ≤ siteMax S.card * hsN X :=
    hsN_edgeTwirlR_le_of_first (revEdge e) S X fun s hs => ⟨(h s hs).2, (h s hs).1⟩
  have h2 : edgeT 2 j (revEdge e) X = edgeT 2 j e X := LinearMap.congr_fun (PermSpaces.edgeT_revEdge e) X
  rw [h2] at h1
  exact h1

theorem hsN_add_le_two_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsN (A + B) ≤ 2 * hsN A + 2 * hsN B := by
  have h1 := hsN_nonneg (A + -B)
  rw [hsN_add, hsN_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at h1
  rw [hsN_add]
  linarith only [h1]

/-- **The factor of one gate for qubits.** -/
theorem gateGain_siteMax (n j : ℕ) : GateGain n 2 j siteMax := by
  classical
  intro e S X _ h
  obtain ⟨f, f1, f0⟩ : ∃ f : (Fin j → PString n 2) → ℝ,
      (∀ s, (copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅) → f s = 1) ∧
        ∀ s, ¬ (copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅) → f s = 0 :=
    ⟨fun s => if copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅ then 1 else 0, fun _ hs => ite_eq_left hs,
      fun _ hs => ite_eq_right hs⟩
  -- the two parts
  have hsum : X = diagOp f X + diagOp (fun s => 1 - f s) X := by
    refine ext_coef one_le_two fun s => ?_
    rw [coef_add, coef_diagOp, coef_diagOp]
    push_cast
    ring
  have h1 : hsN (edgeT 2 j e (diagOp f X)) ≤ siteMax S.card * hsN (diagOp f X) := by
    refine hsN_edgeTwirlR_le_of_first e S _ fun s hs => ?_
    by_contra hs'
    refine hs ?_
    rw [coef_diagOp, f0 s hs', Complex.ofReal_zero, zero_mul]
  have h2 : hsN (edgeT 2 j e (diagOp (fun s => 1 - f s) X)) ≤
      siteMax S.card * hsN (diagOp (fun s => 1 - f s) X) := by
    refine hsN_edgeTwirlR_le_of_second e S _ fun s hs => ?_
    rw [coef_diagOp] at hs
    rcases h s (right_ne_zero_of_mul hs) with h3 | h3
    · refine absurd ?_ (left_ne_zero_of_mul hs)
      show ((1 - f s : ℝ) : ℂ) = 0
      rw [f1 s h3, sub_self, Complex.ofReal_zero]
    · exact h3
  have h3 : hsN (diagOp f X) + hsN (diagOp (fun s => 1 - f s) X) = hsN X := by
    rw [hsN_diagOp, hsN_diagOp, hsN_eq_sum_coef one_le_two X, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (fun r : ℝ => ((2 : ℕ) : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_)
    by_cases hs : copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅
    · rw [f1 s hs]
      ring
    · rw [f0 s hs]
      ring
  have h4 : hsN (edgeTwirlR 2 j e X) ≤
      2 * hsN (edgeT 2 j e (diagOp f X)) + 2 * hsN (edgeT 2 j e (diagOp (fun s => 1 - f s) X)) := by
    have h5 : edgeTwirlR 2 j e X = edgeT 2 j e (diagOp f X) + edgeT 2 j e (diagOp (fun s => 1 - f s) X) :=
      (congrArg (fun Z : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ => edgeT 2 j e Z) hsum).trans (map_add (edgeT 2 j e) _ _)
    rw [h5]
    exact hsN_add_le_two_mul _ _
  calc hsN (edgeTwirlR 2 j e X)
      ≤ 2 * hsN (edgeT 2 j e (diagOp f X)) + 2 * hsN (edgeT 2 j e (diagOp (fun s => 1 - f s) X)) := h4
    _ ≤ 2 * (siteMax S.card * hsN (diagOp f X)) + 2 * (siteMax S.card * hsN (diagOp (fun s => 1 - f s) X)) := by
        linarith only [h1, h2]
    _ = 2 * siteMax S.card * (hsN (diagOp f X) + hsN (diagOp (fun s => 1 - f s) X)) := by ring
    _ = 2 * siteMax S.card * hsN X := by rw [h3]

end StrongKDesign.MatchingStrongRelative

end
