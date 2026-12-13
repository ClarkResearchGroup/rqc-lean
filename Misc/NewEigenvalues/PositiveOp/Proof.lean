import Mathlib
import Misc.NewEigenvalues.PositiveOp.Statement

/-!
# Positive-operator lemmas (note §2): proofs

Proves `MinMaxRatio`, `Uniqueness`, `Domination`, `DominationPow`, `DominationSpectral` and
`DominationRadius` of `PositiveOp/Statement.lean` (theorems `minMaxRatio`, `uniqueness`,
`domination`, `dominationPow`, `dominationSpectral`, `dominationRadius`).
-/

open Filter Topology

noncomputable section

namespace NewEigenvalues

universe u

section aux

variable {X : Type u}

private theorem mono (P : PosOp X) {u v : P.D}
    (h : ∀ x, (u : X → ℝ) x ≤ (v : X → ℝ) x) :
    ∀ x, ((P.K u : P.D) : X → ℝ) x ≤ ((P.K v : P.D) : X → ℝ) x := by
  intro x
  have := P.pos (v - u) (fun y => by simpa using h y) x
  rw [map_sub] at this
  simpa [sub_nonneg] using this

private theorem monoPow (P : PosOp X) (n : ℕ) {u v : P.D}
    (h : ∀ x, (u : X → ℝ) x ≤ (v : X → ℝ) x) :
    ∀ x, (((P.K ^ n) u : P.D) : X → ℝ) x ≤ (((P.K ^ n) v : P.D) : X → ℝ) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x
    have := mono P ih x
    simpa [pow_succ'] using this

private theorem sup_ratio [Nonempty X] (a b : X → ℝ) (m B : ℝ) (hm : 0 < m)
    (hb : ∀ x, m ≤ b x) (ha : ∀ x, |a x| ≤ B) :
    ∃ t, (∀ x, a x ≤ t * b x) ∧ ∀ s, (∀ x, a x ≤ s * b x) → t ≤ s := by
  have hbpos : ∀ x, 0 < b x := fun x => lt_of_lt_of_le hm (hb x)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (ha (Classical.arbitrary X))
  have hbdd : BddAbove (Set.range fun x => a x / b x) := by
    refine ⟨B / m, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc a x / b x ≤ |a x / b x| := le_abs_self _
      _ = |a x| / b x := by rw [abs_div, abs_of_pos (hbpos x)]
      _ ≤ B / m := div_le_div₀ hB (ha x) hm (hb x)
  refine ⟨⨆ x, a x / b x, ?_, ?_⟩
  · intro x
    have := le_ciSup hbdd x
    rwa [div_le_iff₀ (hbpos x)] at this
  · intro s hs
    apply ciSup_le
    intro x
    rw [div_le_iff₀ (hbpos x)]
    exact hs x

private theorem key (P : PosOp X) (φ w : P.D) (α c : ℝ)
    (hφ : ∀ x, 0 ≤ (φ : X → ℝ) x) (hne : ∃ x, (φ : X → ℝ) x ≠ 0)
    (hKφ : ∀ x, α * (φ : X → ℝ) x ≤ ((P.K φ : P.D) : X → ℝ) x) (hw : PosInf (w : X → ℝ))
    (hKw : ∀ x, ((P.K w : P.D) : X → ℝ) x ≤ c * (w : X → ℝ) x) : α ≤ c := by
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty X := ⟨x0⟩
  obtain ⟨m, hm, hwm⟩ := hw
  obtain ⟨B, hB⟩ := P.bdd φ φ.2
  obtain ⟨t, ht1, ht2⟩ := sup_ratio (φ : X → ℝ) (w : X → ℝ) m B hm hwm hB
  have hφx0 : 0 < (φ : X → ℝ) x0 := lt_of_le_of_ne (hφ x0) (Ne.symm hx0)
  have hwpos : ∀ x, 0 < (w : X → ℝ) x := fun x => lt_of_lt_of_le hm (hwm x)
  have tpos : 0 < t := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (hwpos x0).le
    linarith [ht1 x0]
  have hcnn : 0 ≤ c := by
    by_contra h
    push Not at h
    have h1 := P.pos w (fun x => (hwpos x).le) x0
    have := mul_neg_of_neg_of_pos h (hwpos x0)
    linarith [hKw x0]
  by_contra hlt
  push Not at hlt
  have hαpos : 0 < α := lt_of_le_of_lt hcnn hlt
  have h1 : ∀ x, α * (φ : X → ℝ) x ≤ t * c * (w : X → ℝ) x := by
    intro x
    have h2 := mono P (u := φ) (v := t • w) (fun y => by simpa using ht1 y) x
    rw [map_smul] at h2
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    nlinarith only [hKφ x, hKw x, tpos, h2, mul_nonneg tpos.le (sub_nonneg.2 (hKw x))]
  have h3 : ∀ x, (φ : X → ℝ) x ≤ (t * c / α) * (w : X → ℝ) x := by
    intro x
    rw [div_mul_eq_mul_div, le_div_iff₀ hαpos]
    linarith [h1 x]
  have h4 := ht2 _ h3
  rw [le_div_iff₀ hαpos] at h4
  nlinarith only [h4, mul_pos tpos (sub_pos.2 hlt)]

end aux

theorem minMaxRatio : MinMaxRatio := by
  intro X _ P f r hf hfr
  obtain ⟨m, hm, hfm⟩ := hf
  have hE : ∀ x, ((P.K f : P.D) : X → ℝ) x = r * (f : X → ℝ) x := by
    intro x; rw [hfr]; simp
  have hf0 : ∀ x, 0 ≤ (f : X → ℝ) x := fun x => by linarith [hfm x]
  have hr : 0 ≤ r := by
    by_contra h
    push Not at h
    let x := Classical.arbitrary X
    have h1 := P.pos f hf0 x
    have := mul_neg_of_neg_of_pos h (lt_of_lt_of_le hm (hfm x))
    linarith [hE x]
  refine ⟨hr, ?_, ?_⟩
  · intro w c hw hKw
    exact key P f w r c hf0 ⟨Classical.arbitrary X, by linarith [hfm (Classical.arbitrary X)]⟩
      (fun x => (hE x).ge) hw hKw
  · intro w c hw0 hwne hcw
    by_cases hc : c < 0
    · exact le_trans hc.le hr
    · exact key P w f c r hw0 hwne hcw ⟨m, hm, hfm⟩ (fun x => (hE x).le)

theorem uniqueness : Uniqueness := by
  intro X _ P f f' r r' hf hf' hr hr'
  have hE : ∀ (g : P.D) (s : ℝ), P.K g = s • g → ∀ x,
      ((P.K g : P.D) : X → ℝ) x = s * (g : X → ℝ) x := by
    intro g s h x; rw [h]; simp
  have h1 := (minMaxRatio X P f r hf hr).2.1 f' r' hf' (fun x => (hE f' r' hr' x).le)
  have h2 := (minMaxRatio X P f' r' hf' hr').2.1 f r hf (fun x => (hE f r hr x).le)
  exact le_antisymm h1 h2

theorem domination : Domination := by
  intro X P φ α hφ hne _ hKφ w c hw hKw
  exact key P φ w α c hφ hne hKφ hw hKw

theorem dominationPow : DominationPow := by
  intro X P φ α one h1 hφ hα hKφ C hC n
  induction n with
  | zero =>
    intro x
    simpa [h1] using hC x
  | succ n ih =>
    intro x
    have hmono := mono P (u := (α ^ n) • φ) (v := C • ((P.K ^ n) one))
      (fun y => by simpa using ih y) x
    rw [map_smul, map_smul] at hmono
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hmono
    have h2 : (((P.K ^ (n + 1)) one : P.D) : X → ℝ) x = ((P.K ((P.K ^ n) one) : P.D) : X → ℝ) x := by
      rw [pow_succ']; rfl
    rw [h2, pow_succ]
    have := mul_le_mul_of_nonneg_left (hKφ x) (pow_nonneg hα n)
    nlinarith only [hmono, this]

theorem dominationSpectral : DominationSpectral := by
  intro X P φ α one h1 hφ hne hα hKφ n _
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty X := ⟨x0⟩
  have hφx0 : 0 < (φ : X → ℝ) x0 := lt_of_le_of_ne (hφ x0) (Ne.symm hx0)
  obtain ⟨C, hC⟩ := P.bdd φ φ.2
  have hCpos : 0 < C := lt_of_lt_of_le hφx0 (le_trans (le_abs_self _) (hC x0))
  have hbdd : ∀ k : ℕ, BddAbove (Set.range fun x => (((P.K ^ k) one : P.D) : X → ℝ) x) := by
    intro k
    obtain ⟨B, hB⟩ := P.bdd _ ((P.K ^ k) one).2
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact le_trans (le_abs_self _) (hB x)⟩
  have hle : ∀ k x, (((P.K ^ k) one : P.D) : X → ℝ) x ≤ ⨆ x, (((P.K ^ k) one : P.D) : X → ℝ) x :=
    fun k x => le_ciSup (hbdd k) x
  have hnn : ∀ k x, 0 ≤ (((P.K ^ k) one : P.D) : X → ℝ) x := by
    intro k x
    have := monoPow P k (u := 0) (v := one) (fun y => by simp [h1]) x
    simpa using this
  set S := ⨆ x, (((P.K ^ n) one : P.D) : X → ℝ) x with hS
  have hS0 : 0 ≤ S := le_trans (hnn n x0) (hle n x0)
  -- powers of the sup
  have hpow : ∀ m : ℕ, ∀ x, (((P.K ^ (n * m)) one : P.D) : X → ℝ) x ≤ S ^ m := by
    intro m
    induction m with
    | zero => intro x; simp [h1]
    | succ m ih =>
      intro x
      have e : n * (m + 1) = n + n * m := by ring
      have hm1 := monoPow P n (u := (P.K ^ (n * m)) one) (v := (S ^ m) • one)
        (fun y => by simpa [h1] using ih y) x
      rw [map_smul] at hm1
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hm1
      have h2 : (((P.K ^ (n * (m + 1))) one : P.D) : X → ℝ) x
          = (((P.K ^ n) ((P.K ^ (n * m)) one) : P.D) : X → ℝ) x := by
        rw [e, pow_add]; rfl
      rw [h2, pow_succ']
      have := mul_le_mul_of_nonneg_left (hle n x) (pow_nonneg hS0 m)
      nlinarith only [hm1, this]
  by_contra hlt
  push Not at hlt
  have hq : 0 < α ^ n := lt_of_le_of_lt hS0 hlt
  have key' : ∀ m : ℕ, (α ^ n) ^ m * (φ : X → ℝ) x0 ≤ C * S ^ m := by
    intro m
    have h1' := dominationPow X P φ α one h1 hφ hα hKφ C (fun x => le_trans (le_abs_self _) (hC x))
      (n * m) x0
    have h2' := mul_le_mul_of_nonneg_left (hpow m x0) hCpos.le
    rw [pow_mul] at h1'
    linarith
  rcases hS0.eq_or_lt with h0 | hSpos
  · have := key' 1
    rw [← h0] at this
    simp at this
    nlinarith only [this, hq, hφx0]
  · have hr : 1 < α ^ n / S := (one_lt_div hSpos).2 hlt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / (φ : X → ℝ) x0) hr
    have := key' m
    rw [div_pow, div_lt_div_iff₀ hφx0 (pow_pos hSpos m)] at hm
    nlinarith only [this, hm]

theorem dominationRadius : DominationRadius := by
  intro X P φ α one ρ h1 hφ hne hα hKφ hT
  refine ge_of_tendsto hT ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := dominationSpectral X P φ α one h1 hφ hne hα hKφ n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : 0 < (1 / (n : ℝ)) := by positivity
  calc α = (α ^ n) ^ (1 / (n : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast hα (by omega)]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hα n) h hnpos.le

end NewEigenvalues
