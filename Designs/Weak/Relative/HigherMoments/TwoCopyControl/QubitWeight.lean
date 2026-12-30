import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Concave
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.FourQubits
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Weight

/-!
# The weight for qubits, for every number of copies

For qubits and `k ≥ 4` copies the norm for three sites is `1/2` instead of `2/5`, so one gate at a set of two sites can
be worse than for two copies. After the next gate at one of the three sites, the bound is almost the one for two copies
(`FourQubits.lean`). So the bound for two gates with a common site (`PairBound`) is followed on its own. The result is a
weight with the exponent `θ = 21/25`: `φ(1) = 1` and `φ(a) = 0.463 · 0.46^(a - 2)` for `a ≥ 2`.

**`purityWeight_qubit`** is the main result.
-/

noncomputable section

namespace StrongKDesign

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V}

/-- The weight for qubits. -/
def qubitWeight (a : ℕ) : ℝ := if a = 1 then 1 else 0.463 * 0.46 ^ (a - 2)

theorem qubitWeight_one : qubitWeight 1 = 1 := ite_eq_left rfl

theorem qubitWeight_add_two (m : ℕ) : qubitWeight (m + 2) = 0.463 * 0.46 ^ m := by
  rw [qubitWeight, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem qubitWeight_two : qubitWeight 2 = 0.463 := by rw [qubitWeight_add_two 0, pow_zero, mul_one]

theorem qubitWeight_three : qubitWeight 3 = 0.463 * 0.46 := by rw [qubitWeight_add_two 1, pow_one]

theorem qubitWeight_pos (a : ℕ) : 0 < qubitWeight a := by
  unfold qubitWeight
  split_ifs
  · exact one_pos
  · positivity

/-! ## The inequalities for the numbers -/

/-- One gate at a single site. -/
theorem qubit_one_rpow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0.463 * u ^ (21 / 25 : ℝ) ≤ 1 * (2 / 5 * (u + v)) ^ (21 / 25 : ℝ) := by
  have e := sum_mul_rpow_le (A₁ := 0.463) (A₂ := 0) (A₃ := 0) (D := 1) (a₁ := 2 / 5) (a₂ := 2 / 5) (a₃ := 0)
    (p₁ := 0.998) (p₂ := 0) (p₃ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv (le_refl 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  calc _ = 0.463 * u ^ (21 / 25 : ℝ) + 0 * v ^ (21 / 25 : ℝ) + 0 * (0 : ℝ) ^ (21 / 25 : ℝ) := by ring
    _ ≤ _ := e
    _ = _ := by congr 2; ring

/-- One gate at a block with at least three sites, divided by the weight of the block. -/
theorem qubit_gate_rpow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0.8 * 0.46 * u ^ (21 / 25 : ℝ) + 0.2 / 0.46 * v ^ (21 / 25 : ℝ) ≤ 1 * (2 / 5 * (u + v)) ^ (21 / 25 : ℝ) := by
  have e := sum_mul_rpow_le (A₁ := 0.8 * 0.46) (A₂ := 0.2 / 0.46) (A₃ := 0) (D := 1) (a₁ := 2 / 5) (a₂ := 2 / 5)
    (a₃ := 0) (p₁ := 0.238) (p₂ := 0.674) (p₃ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv (le_refl 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  calc _ = 0.8 * 0.46 * u ^ (21 / 25 : ℝ) + 0.2 / 0.46 * v ^ (21 / 25 : ℝ) + 0 * (0 : ℝ) ^ (21 / 25 : ℝ) := by ring
    _ ≤ _ := e
    _ = _ := by congr 2; ring

/-- The numbers for a third gate inside `{x, y, z}`. -/
theorem qubit_triple_rpow {s g e : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (he : 0 ≤ e) :
    15 / 16 * (0.463 * 0.46 * s ^ (21 / 25 : ℝ)) + 1 / 16 * (0.463 * g ^ (21 / 25 : ℝ)) ≤
      0.463 * (2 / 5 * (s + 2 / 5 * (g + e))) ^ (21 / 25 : ℝ) := by
  have k := sum_mul_rpow_le (A₁ := 15 / 16 * (0.463 * 0.46)) (A₂ := 1 / 16 * 0.463) (A₃ := 0) (D := 0.463)
    (a₁ := 2 / 5) (a₂ := 4 / 25) (a₃ := 4 / 25) (p₁ := 0.641) (p₂ := 0.001) (p₃ := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hg he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc _ = 15 / 16 * (0.463 * 0.46) * s ^ (21 / 25 : ℝ) + 1 / 16 * 0.463 * g ^ (21 / 25 : ℝ) +
        0 * e ^ (21 / 25 : ℝ) := by ring
    _ ≤ _ := k
    _ = _ := by congr 2; ring

/-- The numbers for a third gate that connects `x` or `y` with a fourth site. -/
theorem qubit_path_rpow {s g e : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (he : 0 ≤ e) :
    0.636 * (0.463 * 0.46 ^ 2 * s ^ (21 / 25 : ℝ)) + 0.16 * (0.463 * g ^ (21 / 25 : ℝ)) +
      0.204 * (1 * e ^ (21 / 25 : ℝ)) ≤ 0.463 * (2 / 5 * (2 / 5 * (s + g) + e)) ^ (21 / 25 : ℝ) := by
  have k := sum_mul_rpow_le (A₁ := 0.636 * (0.463 * 0.46 ^ 2)) (A₂ := 0.16 * 0.463) (A₃ := 0.204) (D := 0.463)
    (a₁ := 4 / 25) (a₂ := 4 / 25) (a₃ := 2 / 5) (p₁ := 0.055) (p₂ := 0.16) (p₃ := 0.732) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hg he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc _ = 0.636 * (0.463 * 0.46 ^ 2) * s ^ (21 / 25 : ℝ) + 0.16 * 0.463 * g ^ (21 / 25 : ℝ) +
        0.204 * e ^ (21 / 25 : ℝ) := by ring
    _ ≤ _ := k
    _ = _ := by congr 2; ring

/-- The numbers for a third gate that connects `z` with a fourth site. -/
theorem qubit_brickwork_rpow {s g r e : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (hr : 0 ≤ r) (he : 0 ≤ e) :
    0.68 * (0.463 * 0.46 ^ 2 * s ^ (21 / 25 : ℝ)) + 0.16 * (0.463 * g ^ (21 / 25 : ℝ)) +
      0.16 * (0.463 * r ^ (21 / 25 : ℝ)) ≤
      0.463 * (2 / 5 * (2 / 5 * (s + g) + 2 / 5 * (r + e))) ^ (21 / 25 : ℝ) := by
  have k := sum_mul_rpow_le (A₁ := 0.68 * (0.463 * 0.46 ^ 2)) (A₂ := 0.16 * 0.463) (A₃ := 0.16 * 0.463) (D := 0.463)
    (a₁ := 4 / 25) (a₂ := 4 / 25) (a₃ := 4 / 25) (p₁ := 0.083) (p₂ := 0.16) (p₃ := 0.16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hg hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc _ = 0.68 * (0.463 * 0.46 ^ 2) * s ^ (21 / 25 : ℝ) + 0.16 * 0.463 * g ^ (21 / 25 : ℝ) +
        0.16 * 0.463 * r ^ (21 / 25 : ℝ) := by ring
    _ ≤ _ := k
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [he]) (by norm_num)) (by norm_num)

/-- A bound for the terms of a sum gives a bound for the sum. The constant `c` is a common factor. -/
theorem le_mul_of_two_terms {L c R r₁ r₂ K₁ K₂ t₁ t₂ : ℝ} (hc : 0 ≤ c) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h : L ≤ r₁ * K₁ + r₂ * K₂) (h₁ : K₁ ≤ c * t₁) (h₂ : K₂ ≤ c * t₂) (hR : r₁ * t₁ + r₂ * t₂ ≤ R) : L ≤ c * R := by
  have k₁ := mul_le_mul_of_nonneg_left h₁ hr₁
  have k₂ := mul_le_mul_of_nonneg_left h₂ hr₂
  have k := mul_le_mul_of_nonneg_left hR hc
  linarith only [h, k₁, k₂, k]

theorem le_mul_of_three_terms {L c R r₁ r₂ r₃ K₁ K₂ K₃ t₁ t₂ t₃ : ℝ} (hc : 0 ≤ c) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hr₃ : 0 ≤ r₃) (h : L ≤ r₁ * K₁ + r₂ * K₂ + r₃ * K₃) (h₁ : K₁ ≤ c * t₁) (h₂ : K₂ ≤ c * t₂) (h₃ : K₃ ≤ c * t₃)
    (hR : r₁ * t₁ + r₂ * t₂ + r₃ * t₃ ≤ R) : L ≤ c * R := by
  have k₁ := mul_le_mul_of_nonneg_left h₁ hr₁
  have k₂ := mul_le_mul_of_nonneg_left h₂ hr₂
  have k₃ := mul_le_mul_of_nonneg_left h₃ hr₃
  have k := mul_le_mul_of_nonneg_left hR hc
  linarith only [h, k₁, k₂, k₃, k]

/-! ## The values on two copies after a gate -/

section GateValue

variable {η : ℝ} {a b : ι} {u : Finset ι → ℝ} {A B C : Finset ι}

theorem gateValue_pair_comm (η : ℝ) (a b : ι) (u : Finset ι → ℝ) (A : Finset ι) :
    gateValue η a b u A = gateValue η b a u A :=
  if_congr (by tauto) (by rw [Finset.pair_comm]) rfl

theorem gateValue_of_left_mem (ha : a ∈ A) (hb : b ∉ A) (hB : A ∪ {a, b} = B) (hC : A \ {a, b} = C) :
    gateValue η a b u A = η * (u B + u C) := by
  rw [gateValue, ite_eq_left (Or.inl ⟨ha, hb⟩), hB, hC]

theorem gateValue_of_right_mem (ha : a ∉ A) (hb : b ∈ A) (hB : A ∪ {a, b} = B) (hC : A \ {a, b} = C) :
    gateValue η a b u A = η * (u B + u C) := by
  rw [gateValue, ite_eq_left (Or.inr ⟨ha, hb⟩), hB, hC]

/-- A gate with both sites or no site in `A` does not change the value of `A`. -/
theorem gateValue_of_mem_iff (h : a ∈ A ↔ b ∈ A) : gateValue η a b u A = u A := ite_eq_right (by tauto)

end GateValue

/-! ## The bound for two gates after a third gate -/

section Pair

variable {c : ℝ} {v : V} {u : Finset ι → ℝ} {x y z w a b : ι}

omit [DecidableEq ι] in
theorem BlockValueBound.qubit_one (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (x : ι) :
    ‖P {x} v‖ ^ 2 ≤ c * (1 * u {x} ^ (21 / 25 : ℝ)) := by
  have e := hv {x} (Finset.singleton_nonempty x)
  rwa [Finset.card_singleton, qubitWeight_one] at e

theorem BlockValueBound.qubit_two (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) :
    ‖P {x, y} v‖ ^ 2 ≤ c * (0.463 * u {x, y} ^ (21 / 25 : ℝ)) := by
  have e := hv {x, y} (Finset.insert_nonempty _ _)
  rwa [Finset.card_pair hxy, qubitWeight_two] at e

theorem BlockValueBound.qubit_three (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ‖P {x, y, z} v‖ ^ 2 ≤ c * (0.463 * 0.46 * u {x, y, z} ^ (21 / 25 : ℝ)) := by
  have e := hv {x, y, z} (Finset.insert_nonempty _ _)
  rwa [Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩, qubitWeight_three] at e

theorem BlockValueBound.qubit_four (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) :
    ‖P {x, y, z, w} v‖ ^ 2 ≤ c * (0.463 * 0.46 ^ 2 * u {x, y, z, w} ^ (21 / 25 : ℝ)) := by
  have e := hv {x, y, z, w} (Finset.insert_nonempty _ _)
  rwa [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
    Finset.card_eq_three.2 ⟨y, z, w, hyz, hyw, hzw, rfl⟩, qubitWeight_add_two 2] at e

/-- `PairBound` for the sites `x, y, z`, after the gate `{a, b}`. -/
def QubitPair (P : Finset ι → V →ₗ[ℂ] V) (c : ℝ) (v : V) (u : Finset ι → ℝ) (x y z a b : ι) : Prop :=
  ‖P {x, z} (P {x, y} (P {a, b} v))‖ ^ 2 ≤
    c * (qubitWeight 2 * (2 / 5 * (gateValue (2 / 5) a b u {x, y, z} + gateValue (2 / 5) a b u {z})) ^ (21 / 25 : ℝ))

theorem QubitPair.symm (h : QubitPair P c v u x y z a b) : QubitPair P c v u x y z b a := by
  rw [QubitPair] at h ⊢
  rwa [Finset.pair_comm b a, gateValue_pair_comm _ b a, gateValue_pair_comm _ b a]

/-- The gate has no site in `{x, y, z}`. -/
theorem qubitPair_of_notMem (h : RegionProj P) (hp : PairBound P (2 / 5) (21 / 25) qubitWeight c v u) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (ha : a ∉ ({x, y, z} : Finset ι)) (hb : b ∉ ({x, y, z} : Finset ι)) :
    QubitPair P c v u x y z a b := by
  have g₁ : gateValue (2 / 5) a b u {x, y, z} = u {x, y, z} := gateValue_of_mem_iff (iff_of_false ha hb)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have g₂ : gateValue (2 / 5) a b u {z} = u {z} := gateValue_of_mem_iff (by simp [ha.2.2, hb.2.2])
  have d₁ : Disjoint ({x, y} : Finset ι) {a, b} := by
    rw [Finset.disjoint_left]
    intro t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  have d₂ : Disjoint ({x, z} : Finset ι) {a, b} := by
    rw [Finset.disjoint_left]
    intro t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [QubitPair, g₁, g₂, h.comm d₁, h.comm d₂]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ _) 2).trans (hp x y z hxy hxz hyz)

/-- The gate is `{x, y}`. -/
theorem qubitPair_same (h : RegionProj P) (hp : PairBound P (2 / 5) (21 / 25) qubitWeight c v u) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : QubitPair P c v u x y z x y := by
  have g₁ : gateValue (2 / 5) x y u {x, y, z} = u {x, y, z} := gateValue_of_mem_iff (by simp)
  have g₂ : gateValue (2 / 5) x y u {z} = u {z} := gateValue_of_mem_iff (by simp [hxz, hyz])
  rw [QubitPair, g₁, g₂, h.fix (Finset.Subset.refl _)]
  exact hp x y z hxy hxz hyz

/-- The gate is `{x, z}` or `{y, z}`. -/
theorem qubitPair_inner (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (hc : 0 ≤ c) (hu : ∀ A, 0 ≤ u A)
    (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : a = x ∨ a = y) : QubitPair P c v u x y z a z := by
  have haz : a ≠ z := by rcases ha with rfl | rfl <;> assumption
  have g₁ : gateValue (2 / 5) a z u {x, y, z} = u {x, y, z} :=
    gateValue_of_mem_iff (by rcases ha with rfl | rfl <;> simp)
  have g₂ : gateValue (2 / 5) a z u {z} = 2 / 5 * (u {a, z} + u ∅) :=
    gateValue_of_right_mem (by simpa using haz) (by simp) (by ext; simp) (by ext; simp; tauto)
  have hg : ({a, z} : Finset ι) = {x, z} ∨ ({a, z} : Finset ι) = {y, z} := by rcases ha with rfl | rfl <;> simp
  rw [QubitPair, g₁, g₂, qubitWeight_two]
  exact le_mul_of_two_terms hc (by norm_num) (by norm_num) (h.norm_sq_triple_le h1 hxy hxz hyz hg v)
    (hv.qubit_three hxy hxz hyz) (hv.qubit_two haz) (qubit_triple_rpow (hu _) (hu _) (hu _))

/-- The gate connects `z` with a fourth site. -/
theorem qubitPair_brickwork (h : RegionProj P) (hc : 0 ≤ c) (hu : ∀ A, 0 ≤ u A)
    (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w)
    (hyw : y ≠ w) (hzw : z ≠ w)
    (hb : ∀ v, ‖P {x, z} (P {x, y} (P {z, w} v)) - P {x, y, z, w} v‖ ^ 2 ≤ 8 / 25 * ‖v‖ ^ 2) :
    QubitPair P c v u x y z z w := by
  have g₁ : gateValue (2 / 5) z w u {x, y, z} = 2 / 5 * (u {x, y, z, w} + u {x, y}) := by
    refine gateValue_of_left_mem (by simp) (by simp [hxw.symm, hyw.symm, hzw.symm]) ?_ ?_
    · ext t
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext t
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
  have g₂ : gateValue (2 / 5) z w u {z} = 2 / 5 * (u {z, w} + u ∅) :=
    gateValue_of_left_mem (by simp) (by simpa using hzw.symm) (by ext; simp) (by ext; simp; tauto)
  rw [QubitPair, g₁, g₂, qubitWeight_two]
  exact le_mul_of_three_terms hc (by norm_num) (by norm_num) (by norm_num)
    (h.norm_sq_brickwork_le hxy hxz hyz hxw hyw hzw hb v) (hv.qubit_four hxy hxz hyz hxw hyw hzw) (hv.qubit_two hxy)
    (hv.qubit_two hzw) (qubit_brickwork_rpow (hu _) (hu _) (hu _) (hu _))

/-- The gate connects `y` with a fourth site. -/
theorem qubitPair_path (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h2 : BlockSq P 1 1 2 (4 / 21))
    (hc : 0 ≤ c) (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) : QubitPair P c v u x y z y w := by
  have g₁ : gateValue (2 / 5) y w u {x, y, z} = 2 / 5 * (u {x, y, z, w} + u {x, z}) := by
    refine gateValue_of_left_mem (by simp) (by simp [hxw.symm, hyw.symm, hzw.symm]) ?_ ?_
    · ext t
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext t
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
  have g₂ : gateValue (2 / 5) y w u {z} = u {z} := gateValue_of_mem_iff (by simp [hyz, hzw.symm])
  rw [QubitPair, g₁, g₂, qubitWeight_two]
  exact le_mul_of_three_terms hc (by norm_num) (by norm_num) (by norm_num)
    (h.norm_sq_path_le h1 h2 hxy hxz hyz hxw hyw hzw v) (hv.qubit_four hxy hxz hyz hxw hyw hzw) (hv.qubit_two hxz)
    (hv.qubit_one z) (qubit_path_rpow (hu _) (hu _) (hu _))

/-- The gate connects `x` with a fourth site. The sites `x` and `y` can be exchanged after the gate `{x, y}`. -/
theorem qubitPair_path_symm (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h2 : BlockSq P 1 1 2 (4 / 21))
    (hs : ∀ v, ‖P {x, z} (P {x, y} v)‖ = ‖P {y, z} (P {x, y} v)‖)
    (hc : 0 ≤ c) (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P (21 / 25) qubitWeight c v u) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) : QubitPair P c v u x y z x w := by
  have e := qubitPair_path h h1 h2 hc hu hv hxy.symm hyz hxz hyw hxw hzw
  rw [QubitPair] at e ⊢
  rwa [hs, Finset.pair_comm x y, Finset.insert_comm x y]

/-- **`PairBound` holds after every gate.** -/
theorem PairBound.qubit_gate (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h2 : BlockSq P 1 1 2 (4 / 21))
    (hb : ∀ x y z w : ι, x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → z ≠ w → ∀ v,
      ‖P {x, z} (P {x, y} (P {z, w} v)) - P {x, y, z, w} v‖ ^ 2 ≤ 8 / 25 * ‖v‖ ^ 2)
    (hs : ∀ x y z : ι, x ≠ y → x ≠ z → y ≠ z → ∀ v, ‖P {x, z} (P {x, y} v)‖ = ‖P {y, z} (P {x, y} v)‖)
    (hc : 0 ≤ c) (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P (21 / 25) qubitWeight c v u)
    (hp : PairBound P (2 / 5) (21 / 25) qubitWeight c v u) (hab : a ≠ b) :
    PairBound P (2 / 5) (21 / 25) qubitWeight c (P {a, b} v) (gateValue (2 / 5) a b u) := by
  intro x y z hxy hxz hyz
  have key : ∀ a b, a ≠ b → a ∈ ({x, y, z} : Finset ι) → QubitPair P c v u x y z a b := by
    intro a b hab ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with e | e | e <;> rw [e] at hab ⊢
    · by_cases hy : b = y
      · rw [hy]
        exact qubitPair_same h hp hxy hxz hyz
      by_cases hz : b = z
      · rw [hz]
        exact qubitPair_inner h h1 hc hu hv hxy hxz hyz (Or.inl rfl)
      exact qubitPair_path_symm h h1 h2 (hs x y z hxy hxz hyz) hc hu hv hxy hxz hyz hab (Ne.symm hy) (Ne.symm hz)
    · by_cases hx : b = x
      · rw [hx]
        exact (qubitPair_same h hp hxy hxz hyz).symm
      by_cases hz : b = z
      · rw [hz]
        exact qubitPair_inner h h1 hc hu hv hxy hxz hyz (Or.inr rfl)
      exact qubitPair_path h h1 h2 hc hu hv hxy hxz hyz (Ne.symm hx) hab (Ne.symm hz)
    · by_cases hx : b = x
      · exact (qubitPair_inner h h1 hc hu hv hxy hxz hyz (Or.inl hx)).symm
      by_cases hy : b = y
      · exact (qubitPair_inner h h1 hc hu hv hxy hxz hyz (Or.inr hy)).symm
      exact qubitPair_brickwork h hc hu hv hxy hxz hyz (Ne.symm hx) (Ne.symm hy) hab
        (hb x y z b hxy hxz hyz (Ne.symm hx) (Ne.symm hy) hab)
  change QubitPair P c v u x y z a b
  by_cases ha : a ∈ ({x, y, z} : Finset ι)
  · exact key a b hab ha
  by_cases hb' : b ∈ ({x, y, z} : Finset ι)
  · exact (key b a hab.symm hb').symm
  exact qubitPair_of_notMem h hp hxy hxz hyz ha hb'

end Pair

/-- **The weight for qubits**, with the exponent `21/25`. The assumptions hold for the twirls on every number of
copies. -/
theorem purityWeight_qubit (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h2 : BlockSq P 1 1 2 (4 / 21))
    (h3 : ∀ l, 2 ≤ l → BlockSq P 1 1 l (1 / 5))
    (hb : ∀ x y z w : ι, x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → z ≠ w → ∀ v,
      ‖P {x, z} (P {x, y} (P {z, w} v)) - P {x, y, z, w} v‖ ^ 2 ≤ 8 / 25 * ‖v‖ ^ 2)
    (hs : ∀ x y z : ι, x ≠ y → x ≠ z → y ≠ z → ∀ v, ‖P {x, z} (P {x, y} v)‖ = ‖P {y, z} (P {x, y} v)‖) :
    PurityWeight P (2 / 5) (21 / 25) qubitWeight where
  pos a _ := qubitWeight_pos a
  one u v hu hv := by
    rw [qubitWeight_one, qubitWeight_two]
    exact qubit_one_rpow hu hv
  gate a ha := by
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
    refine ⟨1 / 5, by norm_num, by norm_num, h3 _ (by omega), fun u v hu hv => ?_⟩
    have q₁ : qubitWeight (m + 3 + 1) = 0.463 * 0.46 ^ (m + 2) := qubitWeight_add_two (m + 2)
    have q₂ : qubitWeight (m + 3 - 1) = 0.463 * 0.46 ^ m := qubitWeight_add_two m
    have q₃ : qubitWeight (m + 3) = 0.463 * 0.46 ^ (m + 1) := qubitWeight_add_two (m + 1)
    rw [q₁, q₂, q₃]
    have hm : (0 : ℝ) ≤ 0.463 * 0.46 ^ (m + 1) := by positivity
    calc _ = 0.463 * 0.46 ^ (m + 1) * (0.8 * 0.46 * u ^ (21 / 25 : ℝ) + 0.2 / 0.46 * v ^ (21 / 25 : ℝ)) := by
          rw [pow_succ _ (m + 1), pow_succ _ m]
          ring
      _ ≤ 0.463 * 0.46 ^ (m + 1) * (1 * (2 / 5 * (u + v)) ^ (21 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left (qubit_gate_rpow hu hv) hm
      _ = _ := by rw [one_mul]
  pair _ _ _ hc hu hv hp _ _ hab := hp.qubit_gate h h1 h2 hb hs hc hu hv hab

end StrongKDesign

end
