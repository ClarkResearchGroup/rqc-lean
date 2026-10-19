import PcgLean.RingDefs

open Real

noncomputable section

namespace PCG

/-- Sum of the Bernoulli mass function over `Bool`. -/
lemma sum_bern (p : ℝ) : ∑ b : Bool, bern p b = 1 := by
  simp [bern]

/-- A product measure of Bernoulli laws sums to one. -/
lemma sum_prod_bern {n : ℕ} (p : ℝ) : ∑ x : Fin n → Bool, ∏ j, bern p (x j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bern p b)]
  simp only [sum_bern, Finset.prod_const_one]

lemma xs_pos {q : ℝ} (hq : 2 ≤ q) : 0 < xs q := by
  unfold xs
  have : 0 < q := by linarith
  apply div_pos <;> linarith

lemma xs_lt_one {q : ℝ} (hq : 2 ≤ q) : xs q < 1 := by
  unfold xs
  have : 0 < q := by linarith
  rw [div_lt_one (by linarith)]; linarith

lemma beta_pos {q : ℝ} (hq : 2 ≤ q) : 0 < beta q := by
  unfold beta
  have := xs_pos hq
  have := xs_lt_one hq
  have : 0 < 1 - xs q := by linarith
  positivity

lemma beta_lt_one {q : ℝ} (hq : 2 ≤ q) : beta q < 1 := by
  unfold beta
  have h0 := xs_pos hq
  have h1 := xs_lt_one hq
  nlinarith [sq_nonneg (xs q - 1/2)]

lemma bern_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

/-- The two-site computation: `∑_{y₁ ⊕ y₂ = d} Bern(p)(y₁) Bern(p)(y₂) = Bern(2p(1-p))(d)`. -/
lemma pair_comp (p : ℝ) (d : Bool) :
    ∑ y : Bool × Bool, (if xor y.1 y.2 = d then bern p y.1 * bern p y.2 else 0)
      = bern (2 * p * (1 - p)) d := by
  rw [Fintype.sum_prod_type]
  cases d <;> simp [bern] <;> ring

/-- General pairing lemma: if `σ : Fin k × Bool ≃ Fin (2k)` pairs up the sites, the
probability of a given pattern of pair-xors is a product of `Bern(2p(1-p))`. -/
lemma pair_sum {k : ℕ} (σ : Fin k × Bool ≃ Fin (2 * k)) (p : ℝ) (w : Fin k → Bool) :
    ∑ x : Fin (2 * k) → Bool,
        (if ∀ i, xor (x (σ (i, false))) (x (σ (i, true))) = w i then ∏ j, bern p (x j) else 0)
      = ∏ i, bern (2 * p * (1 - p)) (w i) := by
  set G : (Fin k × Bool → Bool) → ℝ := fun y =>
    ∏ i, (if xor (y (i, false)) (y (i, true)) = w i
      then bern p (y (i, false)) * bern p (y (i, true)) else 0) with hG
  have h1 : ∀ x : Fin (2 * k) → Bool,
      (if ∀ i, xor (x (σ (i, false))) (x (σ (i, true))) = w i then ∏ j, bern p (x j) else 0)
        = G (fun q => x (σ q)) := by
    intro x
    rw [hG]
    simp only
    rw [Finset.prod_ite_zero]
    have hp : ∏ j, bern p (x j) = ∏ i, (bern p (x (σ (i, false))) * bern p (x (σ (i, true)))) := by
      calc ∏ j, bern p (x j) = ∏ q : Fin k × Bool, bern p (x (σ q)) :=
            (Equiv.prod_comp σ (fun j => bern p (x j))).symm
        _ = _ := by
            rw [Fintype.prod_prod_type]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [Fintype.prod_bool, mul_comm]
    rw [hp]
    simp
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  rw [Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ G
    (fun x => by simp [Equiv.arrowCongr]; rfl)]
  set h : Fin k → (Bool → Bool) → ℝ := fun i c =>
    if xor (c false) (c true) = w i then bern p (c false) * bern p (c true) else 0 with hh
  rw [Fintype.sum_equiv (Equiv.curry (Fin k) Bool Bool) G
    (fun g => ∏ i, h i (g i)) (fun y => rfl)]
  rw [← Fintype.prod_sum h]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pair_comp p (w i)]
  refine Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ (fun c => ?_)
  simp [hh, Equiv.boolArrowEquivProd]
  congr

/-- `(2i+2) mod 2k` for `i < k`. -/
lemma mod_two_succ {k i : ℕ} (hi : i < k) :
    (2 * i + 2) % (2 * k) = if i + 1 < k then 2 * i + 2 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have : 2 * i + 2 = 2 * k := by omega
    rw [this, Nat.mod_self]

/-- Pairing `(i, false) ↦ 2i`, `(i, true) ↦ 2i+1`. -/
def sigW (k : ℕ) : Fin k × Bool → Fin (2 * k) := fun p =>
  ⟨2 * p.1.val + (if p.2 then 1 else 0), by have := p.1.isLt; split_ifs <;> omega⟩

/-- Pairing `(i, false) ↦ 2i+1`, `(i, true) ↦ (2i+2) mod 2k`. -/
def sigW' (k : ℕ) : Fin k × Bool → Fin (2 * k) := fun p =>
  ⟨if p.2 then (2 * p.1.val + 2) % (2 * k) else 2 * p.1.val + 1,
    by
      have := p.1.isLt
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · omega⟩

lemma sigW_inj (k : ℕ) : Function.Injective (sigW k) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ h
  have h' := congrArg Fin.val h
  simp only [sigW] at h'
  have key : i.val = i'.val ∧ c = c' := by
    cases c <;> cases c' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h' <;>
      first | omega | exact ⟨by omega, rfl⟩
  exact Prod.ext (Fin.ext key.1) key.2

lemma sigW'_inj (k : ℕ) : Function.Injective (sigW' k) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ h
  have h' := congrArg Fin.val h
  simp only [sigW'] at h'
  have h1 := i.isLt
  have h2 := i'.isLt
  rw [mod_two_succ h1] at h'
  rw [mod_two_succ h2] at h'
  have key : i.val = i'.val ∧ c = c' := by
    cases c <;> cases c' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h' <;>
      (try split_ifs at h') <;>
      first | omega | exact ⟨by omega, rfl⟩
  exact Prod.ext (Fin.ext key.1) key.2

/-- Equivalence for the `M`-pairing. -/
def eqW (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) :=
  Equiv.ofBijective (sigW k) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨sigW_inj k, by simp [mul_comm]⟩)

/-- Equivalence for the `M'`-pairing. -/
def eqW' (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) :=
  Equiv.ofBijective (sigW' k) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨sigW'_inj k, by simp [mul_comm]⟩)

lemma push_wallW {k : ℕ} (p : ℝ) (w : Fin k → Bool) :
    push (wallW (k := k)) (fun x => ∏ j, bern p (x j)) w
      = ∏ i, bern (2 * p * (1 - p)) (w i) := by
  rw [← pair_sum (eqW k) p w]
  unfold push
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have : (wallW x = w) ↔ ∀ i, xor (x (eqW k (i, false))) (x (eqW k (i, true))) = w i := by
    rw [funext_iff]; rfl
  simp only [this]

lemma push_wallW' {k : ℕ} (p : ℝ) (w : Fin k → Bool) :
    push (wallW' (k := k)) (fun x => ∏ j, bern p (x j)) w
      = ∏ i, bern (2 * p * (1 - p)) (w i) := by
  rw [← pair_sum (eqW' k) p w]
  unfold push
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have : (wallW' x = w) ↔ ∀ i, xor (x (eqW' k (i, false))) (x (eqW' k (i, true))) = w i := by
    rw [funext_iff]; rfl
  simp only [this]

theorem ring_setup' {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    WallSetup (piRing q k) (rhoW q k) wallW wallW' := by
  have h0 := xs_pos hq
  have h1 := xs_lt_one hq
  have hb0 := beta_pos hq
  have hb1 := beta_lt_one hq
  have hbeta : 2 * xs q * (1 - xs q) = beta q := rfl
  refine ⟨⟨fun x => ?_, ?_⟩, fun x => ?_, fun w => ?_, ?_, ?_⟩
  · exact Finset.prod_nonneg (fun j _ => bern_nonneg h0.le h1.le _)
  · exact sum_prod_bern (n := 2 * k) (xs q)
  · exact Finset.prod_pos (fun j _ => bern_pos h0 h1 _)
  · exact Finset.prod_pos (fun j _ => bern_pos hb0 hb1 _)
  · funext w
    have := push_wallW (k := k) (xs q) w
    rw [hbeta] at this
    exact this
  · funext w
    have := push_wallW' (k := k) (xs q) w
    rw [hbeta] at this
    exact this

end PCG
