import PcgLean.Basic

/-!
# The local 4-site lemma (`pcg_conjA_proof` Lemma 3.1, `lem:local`), assuming (J1), (J2)

A law `ν` on four bits `(y₀,y₁,y₂,y₃)` is a function `w : Bool → Bool → Bool → Bool → ℝ`
(`true` = 1), nonnegative with total mass 1. Events are Bool-valued predicates.
`cnd w Y F = P(Y ∧ F)/P(F)` (Lean's `x/0 = 0`; such terms always carry weight `P(F) = 0`).

The five functionals (with `K(0) = Bern(r)`, `K(1) = Bern(1/2)`, encoded by `Kp`):
* `cA = D(ν(d₀₁) ‖ β)`
* `bA = Σ_d P(d₀₁=d) D(ν(y₀ | d₀₁=d) ‖ K(d))`
* `cB = Σ_a P(y₀=a) D(ν(d₁₂ | y₀=a) ‖ β)`
* `cC = Σ_{a,b} P(y₀=a,y₁=b) D(ν(d₂₃ | y₀=a,y₁=b) ‖ β)`
* `bC = Σ_{a,b,d} P(y₀=a,y₁=b,d₂₃=d) D(ν(y₂ | y₀=a,y₁=b,d₂₃=d) ‖ K(d))`
-/

open Real

noncomputable section

namespace PCG

/-- Probability of a Bool-valued event under a (4-bit) weight function. -/
def pr (w : Bool → Bool → Bool → Bool → ℝ) (E : Bool → Bool → Bool → Bool → Bool) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if E a b c d then w a b c d else 0

/-- Conditional probability `P(Y | F) = P(Y ∧ F) / P(F)`. -/
def cnd (w : Bool → Bool → Bool → Bool → ℝ) (Y F : Bool → Bool → Bool → Bool → Bool) : ℝ :=
  pr w (fun a b c d => Y a b c d && F a b c d) / pr w F

/-- Parameter of the gate channel `K(d)`: `K(0) = Bern(r)`, `K(1) = Bern(1/2)`. -/
def Kp (q : ℝ) : Bool → ℝ
  | false => rr q
  | true => 1 / 2

def cA (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  klb (pr w (fun y₀ y₁ _ _ => xor y₀ y₁)) (beta q)

def bA (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ d : Bool, pr w (fun y₀ y₁ _ _ => xor y₀ y₁ == d) *
    klb (cnd w (fun y₀ _ _ _ => y₀) (fun y₀ y₁ _ _ => xor y₀ y₁ == d)) (Kp q d)

def cB (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, pr w (fun y₀ _ _ _ => y₀ == a) *
    klb (cnd w (fun _ y₁ y₂ _ => xor y₁ y₂) (fun y₀ _ _ _ => y₀ == a)) (beta q)

def cC (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, pr w (fun y₀ y₁ _ _ => (y₀ == a) && (y₁ == b)) *
    klb (cnd w (fun _ _ y₂ y₃ => xor y₂ y₃) (fun y₀ y₁ _ _ => (y₀ == a) && (y₁ == b))) (beta q)

def bC (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ d : Bool,
    pr w (fun y₀ y₁ y₂ y₃ => (y₀ == a) && (y₁ == b) && (xor y₂ y₃ == d)) *
    klb (cnd w (fun _ _ y₂ _ => y₂)
      (fun y₀ y₁ y₂ y₃ => (y₀ == a) && (y₁ == b) && (xor y₂ y₃ == d))) (Kp q d)

/-!
## Helper lemmas for `local_lemma` (all prefixed `loc_`)

These establish: basic facts about `pr`/`cnd` (nonnegativity, monotonicity, the
disjoint-union and multiplication identities linking `pr` and `cnd`); the two
pointwise algebraic splits used to invoke `(J1)` (Step 1, `loc_step1_split`) and
`(J2)` (Step 3, `loc_totprob_split`) inside `cB`/`cC`'s defining sums; a generic
2-atom "chain rule" identity `loc_chain2` for a Bernoulli-times-Bernoulli joint
law compared against two different reference factorizations, used for Step 2
(the exact identity `klb(P(y₀=1),x_*) + Σ ... = c_A + b_A`, via the algebraic
identities `x_*² = (1-β)r`, `(1-x_*)² = (1-β)(1-r)`, `x_*(1-x_*) = β/2`); and
`loc_klb_nonneg` (via `Real.one_sub_inv_le_log_of_pos`) for discarding the
`klb(P(y₀=1),x_*) ≥ 0` term. `loc_E1`/`loc_E2` are the two intermediate
functionals of `lem:local`'s proof (Step 1: `c_B ≤ η₀ E₁ + C₀ E₂`; Step 2:
`E₁ ≤ c_A + b_A`; Step 3: `E₂ ≤ κ₀ c_C + C₁ b_C`).
-/

variable {w6 : Bool → Bool → Bool → Bool → ℝ}

theorem loc_pr_nonneg (hw : ∀ a b c d, 0 ≤ w6 a b c d) (E : Bool → Bool → Bool → Bool → Bool) :
    0 ≤ pr w6 E := by
  unfold pr
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro d _
  split_ifs with h
  · exact hw a b c d
  · exact le_refl 0

theorem loc_pr_mono (hw : ∀ a b c d, 0 ≤ w6 a b c d) (E1 E2 : Bool → Bool → Bool → Bool → Bool)
    (h : ∀ a b c d, E1 a b c d → E2 a b c d) : pr w6 E1 ≤ pr w6 E2 := by
  unfold pr
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro d _
  by_cases h1 : E1 a b c d = true
  · rw [if_pos h1, if_pos (h a b c d h1)]
  · rw [if_neg h1]
    split_ifs
    · exact hw a b c d
    · exact le_refl 0

theorem loc_pr_and_add_not (Y F : Bool → Bool → Bool → Bool → Bool) :
    pr w6 (fun a b c d => Y a b c d && F a b c d)
      + pr w6 (fun a b c d => (!Y a b c d) && F a b c d) = pr w6 F := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  by_cases hY : Y a b c d <;> by_cases hF : F a b c d <;> simp [hY, hF]

theorem loc_pr_mul_cnd (hw : ∀ a b c d, 0 ≤ w6 a b c d) (Y F : Bool → Bool → Bool → Bool → Bool) :
    pr w6 F * cnd w6 Y F = pr w6 (fun a b c d => Y a b c d && F a b c d) := by
  unfold cnd
  rcases eq_or_ne (pr w6 F) 0 with h | h
  · rw [h, div_zero, mul_zero]
    have hmono := loc_pr_mono hw (fun a b c d => Y a b c d && F a b c d) F
      (by intro a b c d hab; exact (Bool.and_eq_true .. ▸ hab).2)
    have hnn := loc_pr_nonneg hw (fun a b c d => Y a b c d && F a b c d)
    linarith [hmono, h]
  · field_simp

theorem loc_pr_mul_one_sub_cnd (hw : ∀ a b c d, 0 ≤ w6 a b c d)
    (Y F : Bool → Bool → Bool → Bool → Bool) :
    pr w6 F * (1 - cnd w6 Y F) = pr w6 (fun a b c d => (!Y a b c d) && F a b c d) := by
  have h1 := loc_pr_mul_cnd hw Y F
  have h2 := loc_pr_and_add_not (w6 := w6) Y F
  ring_nf
  ring_nf at h1 h2
  linarith

theorem loc_cnd_mem_Icc (hw : ∀ a b c d, 0 ≤ w6 a b c d) (Y F : Bool → Bool → Bool → Bool → Bool) :
    cnd w6 Y F ∈ Set.Icc (0:ℝ) 1 := by
  unfold cnd
  rcases eq_or_ne (pr w6 F) 0 with h | h
  · rw [h, div_zero]; constructor <;> norm_num
  · have hFpos : 0 < pr w6 F := lt_of_le_of_ne (loc_pr_nonneg hw F) (Ne.symm h)
    have hnum_nonneg := loc_pr_nonneg hw (fun a b c d => Y a b c d && F a b c d)
    have hnum_le := loc_pr_mono hw (fun a b c d => Y a b c d && F a b c d) F
      (by intro a b c d hab; exact (Bool.and_eq_true .. ▸ hab).2)
    constructor
    · positivity
    · rw [div_le_one hFpos]; exact hnum_le

theorem loc_pr_add_disjoint (E1 E2 E3 : Bool → Bool → Bool → Bool → Bool)
    (h : ∀ a b c d, (E1 a b c d && E2 a b c d) = false ∧
      E3 a b c d = (E1 a b c d || E2 a b c d)) :
    pr w6 E1 + pr w6 E2 = pr w6 E3 := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  obtain ⟨hdisj, hun⟩ := h a b c d
  rw [hun]
  by_cases h1 : E1 a b c d <;> by_cases h2 : E2 a b c d <;> simp_all

/-- Step 1's key pointwise identity: `P(y₁ xor y₂ = 1 | y₀ = a) = (1-s)t₀ + s(1-t₁)`,
where `s = P(y₁=1|y₀=a)`, `t₀ = P(y₂=1|y₀=a,¬y₁)`, `t₁ = P(y₂=1|y₀=a,y₁)`. -/
theorem loc_step1_split (hw : ∀ a b c d, 0 ≤ w6 a b c d) (a : Bool) :
    cnd w6 (fun _ y1 y2 _ => xor y1 y2) (fun y0 _ _ _ => y0 == a)
    = (1 - cnd w6 (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a))
        * cnd w6 (fun _ _ y2 _ => y2) (fun y0 y1 _ _ => (!y1) && (y0 == a))
      + cnd w6 (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a)
        * (1 - cnd w6 (fun _ _ y2 _ => y2) (fun y0 y1 _ _ => y1 && (y0 == a))) := by
  set F : Bool → Bool → Bool → Bool → Bool := fun y0 _ _ _ => y0 == a with hF
  set Y1 : Bool → Bool → Bool → Bool → Bool := fun _ y1 _ _ => y1 with hY1
  set Y2 : Bool → Bool → Bool → Bool → Bool := fun _ _ y2 _ => y2 with hY2
  set XOR : Bool → Bool → Bool → Bool → Bool := fun _ y1 y2 _ => xor y1 y2 with hXOR
  rcases eq_or_ne (pr w6 F) 0 with hA | hA
  · have hS0 : cnd w6 Y1 F = 0 := by unfold cnd; rw [hA, div_zero]
    have hF0le : pr w6 (fun y0 y1 _ _ => (!y1) && (y0 == a)) ≤ pr w6 F := by
      apply loc_pr_mono hw
      intro y0 y1 c d h; exact (Bool.and_eq_true .. ▸ h).2
    have hF0z : pr w6 (fun y0 y1 _ _ => (!y1) && (y0 == a)) = 0 :=
      le_antisymm (hA ▸ hF0le) (loc_pr_nonneg hw _)
    have hT0 : cnd w6 Y2 (fun y0 y1 _ _ => (!y1) && (y0 == a)) = 0 := by
      unfold cnd; rw [hF0z, div_zero]
    have hF1le : pr w6 (fun y0 y1 _ _ => y1 && (y0 == a)) ≤ pr w6 F := by
      apply loc_pr_mono hw
      intro y0 y1 c d h; exact (Bool.and_eq_true .. ▸ h).2
    have hF1z : pr w6 (fun y0 y1 _ _ => y1 && (y0 == a)) = 0 :=
      le_antisymm (hA ▸ hF1le) (loc_pr_nonneg hw _)
    have hT1 : cnd w6 Y2 (fun y0 y1 _ _ => y1 && (y0 == a)) = 0 := by
      unfold cnd; rw [hF1z, div_zero]
    have hLHS0 : cnd w6 XOR F = 0 := by unfold cnd; rw [hA, div_zero]
    rw [hLHS0, hS0, hT0, hT1]; ring
  · have hApos : 0 < pr w6 F := lt_of_le_of_ne (loc_pr_nonneg hw F) (Ne.symm hA)
    apply mul_left_cancel₀ hA
    have key1 := loc_pr_mul_cnd hw XOR F
    have keyB0 := loc_pr_mul_one_sub_cnd hw Y1 F
    have keyB1 := loc_pr_mul_cnd hw Y1 F
    have keyN0 := loc_pr_mul_cnd hw Y2 (fun y0 y1 _ _ => (!y1) && (y0 == a))
    have keyN1 := loc_pr_mul_one_sub_cnd hw Y2 (fun y0 y1 _ _ => y1 && (y0 == a))
    have hsum : pr w6 (fun a_1 b c d => Y2 a_1 b c d && (!b && a_1 == a))
        + pr w6 (fun a_1 b c d => (!Y2 a_1 b c d) && (b && a_1 == a))
        = pr w6 (fun a_1 b c d => XOR a_1 b c d && F a_1 b c d) := by
      apply loc_pr_add_disjoint
      intro y0 y1 y2 y3
      constructor
      · show ((y2 && ((!y1) && (y0 == a))) && ((!y2) && (y1 && (y0 == a)))) = false
        cases y0 <;> cases y1 <;> cases y2 <;> cases a <;> decide
      · show (xor y1 y2 && (y0 == a))
          = ((y2 && ((!y1) && (y0 == a))) || ((!y2) && (y1 && (y0 == a))))
        cases y0 <;> cases y1 <;> cases y2 <;> cases a <;> decide
    have expand : pr w6 F * ((1 - cnd w6 Y1 F) * cnd w6 Y2 (fun y0 y1 _ _ => (!y1) && (y0 == a))
        + cnd w6 Y1 F * (1 - cnd w6 Y2 (fun y0 y1 _ _ => y1 && (y0 == a))))
        = (pr w6 F * (1 - cnd w6 Y1 F)) * cnd w6 Y2 (fun y0 y1 _ _ => (!y1) && (y0 == a))
        + (pr w6 F * cnd w6 Y1 F) * (1 - cnd w6 Y2 (fun y0 y1 _ _ => y1 && (y0 == a))) := by ring
    rw [expand, keyB0, keyB1, keyN0, keyN1, hsum, key1]

variable {w7 : Bool → Bool → Bool → Bool → ℝ}

def loc_E1 (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, pr w (fun y0 _ _ _ => y0 == a) *
    klb (cnd w (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a)) (xs q)

def loc_E2 (q : ℝ) (w : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, pr w (fun y0 y1 _ _ => (y0 == a) && (y1 == b)) *
    klb (cnd w (fun _ _ y2 _ => y2) (fun y0 y1 _ _ => (y0 == a) && (y1 == b))) (xs q)

theorem loc_bridge0 (a : Bool) :
    (fun y0 y1 (_ : Bool) (_ : Bool) => (!y1) && (y0 == a))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == false)) := by
  funext y0 y1 c d; cases y0 <;> cases y1 <;> cases a <;> decide

theorem loc_bridge1 (a : Bool) :
    (fun y0 y1 (_ : Bool) (_ : Bool) => y1 && (y0 == a))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == true)) := by
  funext y0 y1 c d; cases y0 <;> cases y1 <;> cases a <;> decide

theorem loc_step1 {q η0 C0 : ℝ} (hw : ∀ a b c d, 0 ≤ w7 a b c d) (hη0 : 0 ≤ η0) (hC0 : 0 ≤ C0)
    (hJ1 : J1 q η0 C0) :
    cB q w7 ≤ η0 * loc_E1 q w7 + C0 * loc_E2 q w7 := by
  have hbound : ∀ a : Bool,
      pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
        klb (cnd w7 (fun _ y1 y2 _ => xor y1 y2) (fun y0 _ _ _ => y0 == a)) (beta q)
      ≤ η0 * (pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
            klb (cnd w7 (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a)) (xs q))
        + C0 * (pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == false)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == false))) (xs q)
            + pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == true)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == true))) (xs q)) := by
    intro a
    have hsplit := loc_step1_split hw a
    rw [loc_bridge0 a, loc_bridge1 a] at hsplit
    have hSmem := loc_cnd_mem_Icc hw (fun _ y1 (_ : Bool) (_ : Bool) => y1)
      (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)
    have hT0mem := loc_cnd_mem_Icc hw (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == false))
    have hT1mem := loc_cnd_mem_Icc hw (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == true))
    have hJ1' := hJ1 _ _ _ hSmem hT0mem hT1mem
    rw [hsplit]
    have hFnn := loc_pr_nonneg hw (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)
    have hstep := mul_le_mul_of_nonneg_left hJ1' hFnn
    have hB0 : pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
        (1 - cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
          (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a))
        = pr w7 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == false)) := by
      rw [loc_pr_mul_one_sub_cnd hw (fun _ y1 (_ : Bool) (_ : Bool) => y1)
        (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a), loc_bridge0 a]
    have hB1 : pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
        cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
          (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)
        = pr w7 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == true)) := by
      rw [loc_pr_mul_cnd hw (fun _ y1 (_ : Bool) (_ : Bool) => y1)
        (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a), loc_bridge1 a]
    have halg : pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
        (η0 * klb (cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
              (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)) (xs q)
          + C0 * ((1 - cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
                (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a))
              * klb (cnd w7 (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == false))) (xs q)
            + cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
                (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)
              * klb (cnd w7 (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == true))) (xs q)))
        = η0 * (pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
              klb (cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
                (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)) (xs q))
          + C0 * ((pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
                (1 - cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
                  (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a)))
              * klb (cnd w7 (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == false))) (xs q)
            + (pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
                cnd w7 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
                  (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a))
              * klb (cnd w7 (fun (_ : Bool) (_ : Bool) (y2 : Bool) (_ : Bool) => y2)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == true))) (xs q)) := by
      ring
    rw [hB0, hB1] at halg
    linarith [hstep, halg]
  have hE2eq : (∑ a : Bool, (pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == false)) *
        klb (cnd w7 (fun _ _ y2 _ => y2)
          (fun y0 y1 _ _ => (y0 == a) && (y1 == false))) (xs q)
      + pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == true)) *
        klb (cnd w7 (fun _ _ y2 _ => y2)
          (fun y0 y1 _ _ => (y0 == a) && (y1 == true))) (xs q)))
      = loc_E2 q w7 := by
    unfold loc_E2
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]; ring
  calc cB q w7 = ∑ a : Bool, pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
        klb (cnd w7 (fun _ y1 y2 _ => xor y1 y2) (fun y0 _ _ _ => y0 == a)) (beta q) := rfl
    _ ≤ ∑ a : Bool, (η0 * (pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
            klb (cnd w7 (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a)) (xs q))
        + C0 * (pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == false)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == false))) (xs q)
            + pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == true)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == true))) (xs q))) :=
        Finset.sum_le_sum (fun a _ => hbound a)
    _ = η0 * (∑ a : Bool, pr w7 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == a) *
              klb (cnd w7 (fun _ y1 _ _ => y1) (fun y0 _ _ _ => y0 == a)) (xs q))
        + C0 * (∑ a : Bool, (pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == false)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == false))) (xs q)
            + pr w7 (fun y0 y1 _ _ => (y0 == a) && (y1 == true)) *
              klb (cnd w7 (fun _ _ y2 _ => y2)
                (fun y0 y1 _ _ => (y0 == a) && (y1 == true))) (xs q))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = η0 * loc_E1 q w7 + C0 * loc_E2 q w7 := by
        rw [hE2eq]; rfl

variable {w8 : Bool → Bool → Bool → Bool → ℝ}

/-- Law of total probability: `P(y2=1|F) = (1-s)*t0 + s*t1` where `s=P(d23=1|F)`,
`t0=P(y2=1|F,¬d23)`, `t1=P(y2=1|F,d23)`. Generic in the conditioning event `F`. -/
theorem loc_totprob_split (hw : ∀ a b c d, 0 ≤ w8 a b c d) (F : Bool → Bool → Bool → Bool → Bool) :
    cnd w8 (fun _ _ y2 _ => y2) F
    = (1 - cnd w8 (fun _ _ y2 y3 => xor y2 y3) F)
        * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && !(xor c d))
      + cnd w8 (fun _ _ y2 y3 => xor y2 y3) F
        * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && (xor c d)) := by
  rcases eq_or_ne (pr w8 F) 0 with hA | hA
  · have hS0 : cnd w8 (fun _ _ y2 y3 => xor y2 y3) F = 0 := by unfold cnd; rw [hA, div_zero]
    have hLHS0 : cnd w8 (fun _ _ y2 _ => y2) F = 0 := by unfold cnd; rw [hA, div_zero]
    have hG0le : pr w8 (fun a b c d => F a b c d && !(xor c d)) ≤ pr w8 F := by
      apply loc_pr_mono hw; intro a b c d h; exact (Bool.and_eq_true .. ▸ h).1
    have hG0z : pr w8 (fun a b c d => F a b c d && !(xor c d)) = 0 :=
      le_antisymm (hA ▸ hG0le) (loc_pr_nonneg hw _)
    have hT0 : cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && !(xor c d)) = 0 := by
      unfold cnd; rw [hG0z, div_zero]
    have hG1le : pr w8 (fun a b c d => F a b c d && (xor c d)) ≤ pr w8 F := by
      apply loc_pr_mono hw; intro a b c d h; exact (Bool.and_eq_true .. ▸ h).1
    have hG1z : pr w8 (fun a b c d => F a b c d && (xor c d)) = 0 :=
      le_antisymm (hA ▸ hG1le) (loc_pr_nonneg hw _)
    have hT1 : cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && (xor c d)) = 0 := by
      unfold cnd; rw [hG1z, div_zero]
    rw [hLHS0, hS0, hT0, hT1]; ring
  · have hApos : 0 < pr w8 F := lt_of_le_of_ne (loc_pr_nonneg hw F) (Ne.symm hA)
    apply mul_left_cancel₀ hA
    have key1 := loc_pr_mul_cnd hw (fun _ _ y2 _ => y2) F
    have keyB0 := loc_pr_mul_one_sub_cnd hw (fun _ _ y2 y3 => xor y2 y3) F
    have keyB1 := loc_pr_mul_cnd hw (fun _ _ y2 y3 => xor y2 y3) F
    have heq0 : (fun a b c d => (!(fun _ _ y2 y3 => xor y2 y3) a b c d) && F a b c d)
        = (fun a b c d => F a b c d && !(xor c d)) := by
      funext a b c d; simp [Bool.and_comm]
    have heq1 : (fun a b c d => (fun _ _ y2 y3 => xor y2 y3) a b c d && F a b c d)
        = (fun a b c d => F a b c d && (xor c d)) := by
      funext a b c d; simp [Bool.and_comm]
    rw [heq0] at keyB0
    rw [heq1] at keyB1
    have keyN0 := loc_pr_mul_cnd hw (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && !(xor c d))
    have keyN1 := loc_pr_mul_cnd hw (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && (xor c d))
    have hsum : pr w8 (fun a b c d => (fun _ _ y2 _ => y2) a b c d
          && (fun a b c d => F a b c d && !(xor c d)) a b c d)
        + pr w8 (fun a b c d => (fun _ _ y2 _ => y2) a b c d
          && (fun a b c d => F a b c d && (xor c d)) a b c d)
        = pr w8 (fun a b c d => (fun _ _ y2 _ => y2) a b c d && F a b c d) := by
      apply loc_pr_add_disjoint
      intro a b c d
      constructor
      · show (c && (F a b c d && !(xor c d)) && (c && (F a b c d && xor c d))) = false
        cases c <;> cases d <;> simp
      · show (c && F a b c d)
          = (c && (F a b c d && !(xor c d)) || c && (F a b c d && xor c d))
        cases hF : F a b c d <;> cases c <;> cases d <;> simp_all
    have expand : pr w8 F * ((1 - cnd w8 (fun _ _ y2 y3 => xor y2 y3) F)
          * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && !(xor c d))
        + cnd w8 (fun _ _ y2 y3 => xor y2 y3) F
          * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && (xor c d)))
        = (pr w8 F * (1 - cnd w8 (fun _ _ y2 y3 => xor y2 y3) F))
          * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && !(xor c d))
        + (pr w8 F * cnd w8 (fun _ _ y2 y3 => xor y2 y3) F)
          * cnd w8 (fun _ _ y2 _ => y2) (fun a b c d => F a b c d && (xor c d)) := by ring
    rw [expand, keyB0, keyB1, keyN0, keyN1, hsum, key1]

variable {w9 : Bool → Bool → Bool → Bool → ℝ}

theorem loc_bridgeD0 (F : Bool → Bool → Bool → Bool → Bool) :
    (fun a b c d => F a b c d && !(xor c d))
      = (fun a b c d => F a b c d && (xor c d == false)) := by
  funext a b c d; cases (xor c d) <;> simp

theorem loc_bridgeD1 (F : Bool → Bool → Bool → Bool → Bool) :
    (fun a b c d => F a b c d && (xor c d))
      = (fun a b c d => F a b c d && (xor c d == true)) := by
  funext a b c d; cases (xor c d) <;> simp

theorem loc_bridgeD0r (F : Bool → Bool → Bool → Bool → Bool) :
    (fun a b c d => (!(xor c d)) && F a b c d)
      = (fun a b c d => F a b c d && (xor c d == false)) := by
  funext a b c d; cases (xor c d) <;> simp

theorem loc_bridgeD1r (F : Bool → Bool → Bool → Bool → Bool) :
    (fun a b c d => (xor c d) && F a b c d)
      = (fun a b c d => F a b c d && (xor c d == true)) := by
  funext a b c d; cases (xor c d) <;> simp

theorem loc_step3 {q κ0 C1 : ℝ} (hw : ∀ a b c d, 0 ≤ w9 a b c d)
    (hJ2 : J2 q κ0 C1) :
    loc_E2 q w9 ≤ κ0 * cC q w9 + C1 * bC q w9 := by
  have hbound : ∀ a b : Bool,
      pr w9 (fun y0 y1 _ _ => (y0 == a) && (y1 == b)) *
        klb (cnd w9 (fun _ _ y2 _ => y2) (fun y0 y1 _ _ => (y0 == a) && (y1 == b))) (xs q)
      ≤ κ0 * (pr w9 (fun y0 y1 _ _ => (y0 == a) && (y1 == b)) *
            klb (cnd w9 (fun _ _ y2 y3 => xor y2 y3)
              (fun y0 y1 _ _ => (y0 == a) && (y1 == b))) (beta q))
        + C1 * (pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false)) *
              klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))) (rr q)
            + pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true)) *
              klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))) (1 / 2)) := by
    intro a b
    have hsplit := loc_totprob_split hw (fun y0 y1 _ _ => (y0 == a) && (y1 == b))
    rw [loc_bridgeD0 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)),
        loc_bridgeD1 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))] at hsplit
    have hSmem := loc_cnd_mem_Icc hw (fun _ _ y2 y3 => xor y2 y3)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))
    have hT0mem := loc_cnd_mem_Icc hw (fun _ _ y2 _ => y2)
      (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))
    have hT1mem := loc_cnd_mem_Icc hw (fun _ _ y2 _ => y2)
      (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))
    have hJ2' := hJ2 _ _ _ hSmem hT0mem hT1mem
    rw [hsplit]
    have hFnn := loc_pr_nonneg hw (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))
    have hstep := mul_le_mul_of_nonneg_left hJ2' hFnn
    have hB0 : pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
        (1 - cnd w9 (fun _ _ y2 y3 => xor y2 y3)
          (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)))
        = pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false)) := by
      rw [loc_pr_mul_one_sub_cnd hw (fun _ _ y2 y3 => xor y2 y3)
        (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))]
      rw [loc_bridgeD0r (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))]
    have hB1 : pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
        cnd w9 (fun _ _ y2 y3 => xor y2 y3)
          (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))
        = pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true)) := by
      rw [loc_pr_mul_cnd hw (fun _ _ y2 y3 => xor y2 y3)
        (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))]
      rw [loc_bridgeD1r (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))]
    have halg : pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
        (κ0 * klb (cnd w9 (fun _ _ y2 y3 => xor y2 y3)
              (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))) (beta q)
          + C1 * ((1 - cnd w9 (fun _ _ y2 y3 => xor y2 y3)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)))
              * klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))) (rr q)
            + cnd w9 (fun _ _ y2 y3 => xor y2 y3)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))
              * klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))) (1 / 2)))
        = κ0 * (pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
              klb (cnd w9 (fun _ _ y2 y3 => xor y2 y3)
                (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))) (beta q))
          + C1 * ((pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
                (1 - cnd w9 (fun _ _ y2 y3 => xor y2 y3)
                  (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b))))
              * klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))) (rr q)
            + (pr w9 (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)) *
                cnd w9 (fun _ _ y2 y3 => xor y2 y3)
                  (fun y0 y1 (_ : Bool) (_ : Bool) => (y0 == a) && (y1 == b)))
              * klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))) (1 / 2)) := by
      ring
    rw [hB0, hB1] at halg
    linarith [hstep, halg]
  have hbCeq : (∑ a : Bool, ∑ b : Bool,
        pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false)) *
            klb (cnd w9 (fun _ _ y2 _ => y2)
              (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))) (rr q))
      + (∑ a : Bool, ∑ b : Bool,
          pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true)) *
            klb (cnd w9 (fun _ _ y2 _ => y2)
              (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))) (1 / 2))
      = bC q w9 := by
    unfold bC
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [Fintype.sum_bool]
    simp only [Kp]
    ring
  calc loc_E2 q w9 = ∑ a : Bool, ∑ b : Bool,
        pr w9 (fun y0 y1 _ _ => (y0 == a) && (y1 == b)) *
        klb (cnd w9 (fun _ _ y2 _ => y2)
          (fun y0 y1 _ _ => (y0 == a) && (y1 == b))) (xs q) := rfl
    _ ≤ ∑ a : Bool, ∑ b : Bool, (κ0 * (pr w9 (fun y0 y1 _ _ => (y0 == a) && (y1 == b)) *
            klb (cnd w9 (fun _ _ y2 y3 => xor y2 y3)
              (fun y0 y1 _ _ => (y0 == a) && (y1 == b))) (beta q))
        + C1 * (pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false)) *
              klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == false))) (rr q)
            + pr w9 (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true)) *
              klb (cnd w9 (fun _ _ y2 _ => y2)
                (fun y0 y1 y2 y3 => (y0 == a) && (y1 == b) && (xor y2 y3 == true))) (1 / 2))) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        exact hbound a b
    _ = κ0 * cC q w9 + C1 * bC q w9 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hbCeq]
        rfl

theorem loc_log_sub_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]; linarith
  · have hxy : 0 < x / y := div_pos h hy
    have hb := Real.one_sub_inv_le_log_of_pos hxy
    rw [inv_div] at hb
    have heq : x * (1 - y / x) = x - y := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hb (le_of_lt h)]

theorem loc_klb_nonneg (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ klb s t := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have h1 := loc_log_sub_ge s t hs0 ht0
  have h2 := loc_log_sub_ge (1 - s) (1 - t) (by linarith) (by linarith)
  unfold klb
  linarith

theorem loc_mul_log_div (x y : ℝ) (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · rw [Real.log_div hx hy, mul_sub]

theorem loc_klb_scale (x y κ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hκ0 : κ ≠ 0) (hκ1 : κ ≠ 1) :
    (x + y) * klb (y / (x + y)) κ
      = x * Real.log x + y * Real.log y - (x + y) * Real.log (x + y)
        - y * Real.log κ - x * Real.log (1 - κ) := by
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have hx0 : x = 0 := by linarith [hxy]
    have hy0 : y = 0 := by linarith [hxy]
    simp [hx0, hy0]
  · have hs : y / (x + y) = y / (x + y) := rfl
    have h1s : 1 - y / (x + y) = x / (x + y) := by field_simp; ring
    unfold klb
    rw [h1s]
    have e1 : (x + y) * (y / (x + y) * Real.log (y / (x + y) / κ)) =
        y * Real.log (y / (x + y) / κ) := by field_simp
    have e2 : (x + y) * (x / (x + y) * Real.log (x / (x + y) / (1 - κ))) =
        x * Real.log (x / (x + y) / (1 - κ)) := by field_simp
    rw [mul_add, e1, e2]
    rw [show y / (x + y) / κ = y / (x + y) / κ from rfl]
    rw [div_div, div_div]
    rw [loc_mul_log_div y (( x + y) * κ) (mul_ne_zero hxy hκ0)]
    rw [loc_mul_log_div x ((x + y) * (1 - κ)) (mul_ne_zero hxy (by
      intro h; apply hκ1; linarith))]
    rw [Real.log_mul hxy hκ0, Real.log_mul hxy (by intro h; apply hκ1; linarith)]
    ring

theorem loc_chain2 (w00 w01 w10 w11 α κ0 κ1 : ℝ)
    (hw00 : 0 ≤ w00) (hw01 : 0 ≤ w01) (hw10 : 0 ≤ w10) (hw11 : 0 ≤ w11)
    (hsum : w00 + w01 + w10 + w11 = 1)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hκ00 : κ0 ≠ 0) (hκ01 : κ0 ≠ 1)
    (hκ10 : κ1 ≠ 0) (hκ11 : κ1 ≠ 1) :
    klb (w10 + w11) α + (w00 + w01) * klb (w01 / (w00 + w01)) κ0
      + (w10 + w11) * klb (w11 / (w10 + w11)) κ1
    = w00 * Real.log w00 + w01 * Real.log w01 + w10 * Real.log w10 + w11 * Real.log w11
      - (w10 + w11) * Real.log α - (w00 + w01) * Real.log (1 - α)
      - w01 * Real.log κ0 - w00 * Real.log (1 - κ0)
      - w11 * Real.log κ1 - w10 * Real.log (1 - κ1) := by
  have hx1 : (w00 + w01) + (w10 + w11) = 1 := by linarith
  have htop := loc_klb_scale (w00 + w01) (w10 + w11) α (by linarith) (by linarith) hα0 hα1
  rw [hx1] at htop
  simp only [div_one, Real.log_one] at htop
  have hb0 := loc_klb_scale w00 w01 κ0 hw00 hw01 hκ00 hκ01
  have hb1 := loc_klb_scale w10 w11 κ1 hw10 hw11 hκ10 hκ11
  rw [one_mul] at htop
  linarith [htop, hb0, hb1]

theorem loc_xs_mem {q : ℝ} (hq : 2 ≤ q) : xs q ∈ Set.Ioo (0:ℝ) 1 := by
  unfold xs
  constructor
  · apply div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem loc_beta_mem {q : ℝ} (hq : 2 ≤ q) : beta q ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := loc_xs_mem hq
  unfold beta
  constructor
  · positivity
  · nlinarith [sq_nonneg (xs q - 1/2)]

theorem loc_rr_mem {q : ℝ} (hq : 2 ≤ q) : rr q ∈ Set.Ioo (0:ℝ) 1 := by
  unfold rr
  have hq2 : (0:ℝ) < q ^ 2 + 1 := by positivity
  constructor
  · rw [sub_pos, div_lt_iff₀ hq2]; nlinarith [sq_nonneg (q - 1)]
  · have : q / (q ^ 2 + 1) > 0 := by positivity
    linarith

theorem loc_id_I {q : ℝ} (hq : 2 ≤ q) : (xs q) ^ 2 = (1 - beta q) * rr q := by
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; linarith
  have hq2 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [xs, beta, rr]
  field_simp
  ring

theorem loc_id_II {q : ℝ} (hq : 2 ≤ q) : (1 - xs q) ^ 2 = (1 - beta q) * (1 - rr q) := by
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; linarith
  have hq2 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [xs, beta, rr]
  field_simp
  ring

theorem loc_id_III {q : ℝ} (hq : 2 ≤ q) : xs q * (1 - xs q) = beta q / 2 := by
  simp only [beta]
  ring

theorem loc_logI {q : ℝ} (hq : 2 ≤ q) :
    2 * Real.log (xs q) = Real.log (1 - beta q) + Real.log (rr q) := by
  obtain ⟨hb0, hb1⟩ := loc_beta_mem hq
  obtain ⟨hr0, _⟩ := loc_rr_mem hq
  have h := loc_id_I hq
  have h2 : Real.log ((xs q) ^ 2) = Real.log ((1 - beta q) * rr q) := by rw [h]
  rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)] at h2
  push_cast at h2
  linarith

theorem loc_logII {q : ℝ} (hq : 2 ≤ q) :
    2 * Real.log (1 - xs q) = Real.log (1 - beta q) + Real.log (1 - rr q) := by
  obtain ⟨hb0, hb1⟩ := loc_beta_mem hq
  obtain ⟨_, hr1⟩ := loc_rr_mem hq
  have h := loc_id_II hq
  have h2 : Real.log ((1 - xs q) ^ 2) = Real.log ((1 - beta q) * (1 - rr q)) := by rw [h]
  rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)] at h2
  push_cast at h2
  linarith

theorem loc_logIII {q : ℝ} (hq : 2 ≤ q) :
    Real.log (xs q) + Real.log (1 - xs q) = Real.log (beta q) + Real.log (1 / 2) := by
  obtain ⟨hx0, hx1⟩ := loc_xs_mem hq
  obtain ⟨hb0, hb1⟩ := loc_beta_mem hq
  have h := loc_id_III hq
  have h2 : Real.log (xs q * (1 - xs q)) = Real.log (beta q / 2) := by rw [h]
  rw [Real.log_mul (by linarith) (by linarith), Real.log_div (by linarith) (by norm_num)] at h2
  have : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]; simp
  linarith [this]

variable {w10x : Bool → Bool → Bool → Bool → ℝ}

theorem loc_marginal_total (hw1 : ∑ a, ∑ b, ∑ c, ∑ d, w10x a b c d = 1) :
    pr w10x (fun y0 y1 _ _ => (!y0) && (!y1)) + pr w10x (fun y0 y1 _ _ => (!y0) && y1)
      + pr w10x (fun y0 y1 _ _ => y0 && (!y1)) + pr w10x (fun y0 y1 _ _ => y0 && y1) = 1 := by
  simp only [pr, Fintype.sum_bool] at *
  simp at *
  linarith [hw1]

theorem loc_beq_true (b : Bool) : (b == true) = b := by cases b <;> decide
theorem loc_beq_false (b : Bool) : (b == false) = !b := by cases b <;> decide

variable {w11 : Bool → Bool → Bool → Bool → ℝ}

theorem loc_step2 {q : ℝ} (hq : 2 ≤ q) (hw : ∀ a b c d, 0 ≤ w11 a b c d)
    (hw1 : ∑ a, ∑ b, ∑ c, ∑ d, w11 a b c d = 1) :
    loc_E1 q w11 ≤ cA q w11 + bA q w11 := by
  have hmsum := loc_marginal_total (w10x := w11) hw1
  set m00 := pr w11 (fun y0 y1 _ _ => (!y0) && (!y1)) with hm00
  set m01 := pr w11 (fun y0 y1 _ _ => (!y0) && y1) with hm01
  set m10 := pr w11 (fun y0 y1 _ _ => y0 && (!y1)) with hm10
  set m11v := pr w11 (fun y0 y1 _ _ => y0 && y1) with hm11v
  -- bridges for the E1/top-klb side
  have brA : (fun y0 y1 (_ : Bool) (_ : Bool) => y1 && (y0 == true))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && y1) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have brB : (fun y0 y1 (_ : Bool) (_ : Bool) => (!y1) && (y0 == true))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && (!y1)) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have brC : (fun y0 y1 (_ : Bool) (_ : Bool) => y1 && (y0 == false))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && y1) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have brD : (fun y0 y1 (_ : Bool) (_ : Bool) => (!y1) && (y0 == false))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && (!y1)) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have hpTrue : pr w11 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == true) = m10 + m11v := by
    have h := loc_pr_and_add_not (w6 := w11) (fun _ y1 (_ : Bool) (_ : Bool) => y1)
      (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == true)
    rw [brA, brB] at h
    linarith [h]
  have hpFalse : pr w11 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == false) = m00 + m01 := by
    have h := loc_pr_and_add_not (w6 := w11) (fun _ y1 (_ : Bool) (_ : Bool) => y1)
      (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == false)
    rw [brC, brD] at h
    linarith [h]
  have hcndTrue : cnd w11 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
      (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == true) = m11v / (m10 + m11v) := by
    unfold cnd
    rw [brA, hpTrue]
  have hcndFalse : cnd w11 (fun _ y1 (_ : Bool) (_ : Bool) => y1)
      (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == false) = m01 / (m00 + m01) := by
    unfold cnd
    rw [brC, hpFalse]
  -- E1-side total identity
  have hE1id : klb (pr w11 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0 == true)) (xs q)
      + loc_E1 q w11
      = klb (m10 + m11v) (xs q) + (m00 + m01) * klb (m01 / (m00 + m01)) (xs q)
        + (m10 + m11v) * klb (m11v / (m10 + m11v)) (xs q) := by
    unfold loc_E1
    rw [Fintype.sum_bool, hpTrue, hpFalse, hcndTrue, hcndFalse]
    ring
  -- bridges for the cA/bA side
  have brXor : (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && y1 || y0 && (!y1))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => xor y0 y1) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have hxorSum : pr w11 (fun y0 y1 (_ : Bool) (_ : Bool) => xor y0 y1) = m01 + m10 := by
    have h := loc_pr_add_disjoint (w6 := w11)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && y1)
      (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && (!y1))
      (fun y0 y1 (_ : Bool) (_ : Bool) => xor y0 y1)
      (by intro y0 y1 c d; constructor
          · cases y0 <;> cases y1 <;> decide
          · cases y0 <;> cases y1 <;> decide)
    linarith [h]
  have brXorTrue : (fun y0 y1 (_ : Bool) (_ : Bool) => ((xor y0 y1) == true))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => xor y0 y1) := by
    funext y0 y1 c d; cases (xor y0 y1) <;> decide
  have hxorTrueSum : pr w11 (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == true) = m01 + m10 := by
    rw [brXorTrue]; exact hxorSum
  have brXorFalse : (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && (!y1) || y0 && y1)
      = (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == false) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have hxorFalseSum : pr w11 (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == false) = m00 + m11v := by
    have h := loc_pr_add_disjoint (w6 := w11)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && (!y1))
      (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && y1)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == false)
      (by intro y0 y1 c d; constructor
          · cases y0 <;> cases y1 <;> decide
          · cases y0 <;> cases y1 <;> decide)
    linarith [h]
  have brY0XorTrue : (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && ((xor y0 y1) == true))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && (!y1)) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have brY0XorFalse : (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && ((xor y0 y1) == false))
      = (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && y1) := by
    funext y0 y1 c d; cases y0 <;> cases y1 <;> decide
  have hcndXorTrue : cnd w11 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == true) = m10 / (m01 + m10) := by
    unfold cnd
    rw [brY0XorTrue, hxorTrueSum]
  have hcndXorFalse : cnd w11 (fun y0 (_ : Bool) (_ : Bool) (_ : Bool) => y0)
      (fun y0 y1 (_ : Bool) (_ : Bool) => (xor y0 y1) == false) = m11v / (m00 + m11v) := by
    unfold cnd
    rw [brY0XorFalse, hxorFalseSum]
  have hcAbAid : cA q w11 + bA q w11
      = klb (m01 + m10) (beta q) + (m00 + m11v) * klb (m11v / (m00 + m11v)) (rr q)
        + (m01 + m10) * klb (m10 / (m01 + m10)) (1 / 2) := by
    unfold cA bA
    rw [hxorSum, Fintype.sum_bool]
    simp only [Kp]
    rw [hxorTrueSum, hxorFalseSum, hcndXorTrue, hcndXorFalse]
    ring
  -- apply the generic chain-rule identity twice
  obtain ⟨hxs0, hxs1⟩ := loc_xs_mem hq
  obtain ⟨hb0, hb1⟩ := loc_beta_mem hq
  obtain ⟨hr0, hr1⟩ := loc_rr_mem hq
  have hc1 := loc_chain2 m00 m01 m10 m11v (xs q) (xs q) (xs q)
    (hm00 ▸ loc_pr_nonneg hw _) (hm01 ▸ loc_pr_nonneg hw _)
    (hm10 ▸ loc_pr_nonneg hw _) (hm11v ▸ loc_pr_nonneg hw _)
    hmsum (ne_of_gt hxs0) (ne_of_lt hxs1) (ne_of_gt hxs0) (ne_of_lt hxs1)
    (ne_of_gt hxs0) (ne_of_lt hxs1)
  have hsum2 : m00 + m11v + m01 + m10 = 1 := by linarith [hmsum]
  have hc2 := loc_chain2 m00 m11v m01 m10 (beta q) (rr q) (1 / 2)
    (hm00 ▸ loc_pr_nonneg hw _) (hm11v ▸ loc_pr_nonneg hw _)
    (hm01 ▸ loc_pr_nonneg hw _) (hm10 ▸ loc_pr_nonneg hw _)
    hsum2 (ne_of_gt hb0) (ne_of_lt hb1) (ne_of_gt hr0) (ne_of_lt hr1)
    (by norm_num) (by norm_num)
  have hlogI := loc_logI hq
  have hlogII := loc_logII hq
  have hlogIII := loc_logIII hq
  have hRHSeq : m00 * Real.log m00 + m01 * Real.log m01 + m10 * Real.log m10
        + m11v * Real.log m11v
      - (m10 + m11v) * Real.log (xs q) - (m00 + m01) * Real.log (1 - xs q)
      - m01 * Real.log (xs q) - m00 * Real.log (1 - xs q)
      - m11v * Real.log (xs q) - m10 * Real.log (1 - xs q)
      = m00 * Real.log m00 + m11v * Real.log m11v + m01 * Real.log m01 + m10 * Real.log m10
        - (m01 + m10) * Real.log (beta q) - (m00 + m11v) * Real.log (1 - beta q)
        - m11v * Real.log (rr q) - m00 * Real.log (1 - rr q)
        - m10 * Real.log (1 / 2) - m01 * Real.log (1 / 2) := by
    linear_combination (-m11v) * hlogI + (-m00) * hlogII + (-(m01 + m10)) * hlogIII
  have hFinal : klb (m10 + m11v) (xs q) + (m00 + m01) * klb (m01 / (m00 + m01)) (xs q)
      + (m10 + m11v) * klb (m11v / (m10 + m11v)) (xs q)
      = klb (m01 + m10) (beta q) + (m00 + m11v) * klb (m11v / (m00 + m11v)) (rr q)
        + (m01 + m10) * klb (m10 / (m01 + m10)) (1 / 2) := by
    rw [hc1, hc2]; linarith [hRHSeq]
  have hm00nn := hm00 ▸ loc_pr_nonneg hw (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && (!y1))
  have hm01nn := hm01 ▸ loc_pr_nonneg hw (fun y0 y1 (_ : Bool) (_ : Bool) => (!y0) && y1)
  have hm10nn := hm10 ▸ loc_pr_nonneg hw (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && (!y1))
  have hm11vnn := hm11v ▸ loc_pr_nonneg hw (fun y0 y1 (_ : Bool) (_ : Bool) => y0 && y1)
  have hklbnonneg : 0 ≤ klb (m10 + m11v) (xs q) := by
    apply loc_klb_nonneg
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hxs0, hxs1⟩
  rw [hpTrue] at hE1id
  linarith [hE1id, hFinal, hklbnonneg, hcAbAid]

/-- Local lemma (Lemma 3.1): if (J1), (J2) hold then for every law `ν` on `{0,1}⁴`,
`c_B ≤ η₀ c_A + C₀ κ₀ c_C + η₀ b_A + C₀ C₁ b_C`. -/
theorem local_lemma {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁)
    (w : Bool → Bool → Bool → Bool → ℝ) (hw : ∀ a b c d, 0 ≤ w a b c d)
    (hw1 : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d = 1) :
    cB q w ≤ η₀ * cA q w + C₀ * κ₀ * cC q w + η₀ * bA q w + C₀ * C₁ * bC q w := by
  have h1 := loc_step1 hw hη₀ hC₀ hJ1
  have h2 := loc_step2 hq hw hw1
  have h3 := loc_step3 hw hJ2
  have h2' := mul_le_mul_of_nonneg_left h2 hη₀
  have h3' := mul_le_mul_of_nonneg_left h3 hC₀
  nlinarith [h1, h2', h3']

end PCG
