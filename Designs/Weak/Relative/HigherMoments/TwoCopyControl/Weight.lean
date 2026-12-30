import Designs.Weak.Relative.HigherMoments.Merging.WindowGap

/-!
# Weights that compare `k` copies with two copies

Let `P S` be the projections of the twirls over sets `S` of sites on `k` copies, and let `K(S) = ‖P S v‖²`. On two
copies let `u(S)` be the pairing with the swap of the copies outside `S`. A gate `{a, b}` with exactly one site in `S`
replaces `u(S)` by `η (u(S ∪ {a, b}) + u(S \ {a, b}))` with `η = q/(q² + 1)` (`gateValue`). A weight `φ` with exponent
`θ` (`PurityWeight`) is a function of the number of sites such that every gate keeps the two bounds

* `K(S) ≤ c φ(|S|) u(S)^θ` for every nonempty `S`;
* `‖P_{x,z} P_{x,y} v‖² ≤ c φ(2) (η (u({x, y, z}) + u({z})))^θ` for all different `x, y, z` (`PairBound`).

The left side of the second bound is `K({x, z})` after the gate `{x, y}`, so it gives the first bound for sets of two
sites after a gate. For `q ≥ 3` it follows from the first bound. For qubits and `k ≥ 4` it does not, and it has to be
followed on its own (`QubitWeight.lean`).

## Main results

* `PurityWeight.norm_sq_gate_le`: the first bound after a gate with exactly one site in `S`.
* `RegionProj.norm_sq_gate_le_of_iff`: a gate with both sites or no site in `S` does not increase `K(S)`.
* `purityWeight_of_gate`: the second bound follows, if the one-gate inequality holds for sets of two sites too.
* **`purityWeight_of_corner`**: the weight `φ(a) = 1/[a]`, `[a] = q^a - q^(-a)`, with `θ = 1`.
-/

noncomputable section

namespace StrongKDesign

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V}

/-- The values on two copies after the gate `{a, b}`. -/
def gateValue (η : ℝ) (a b : ι) (u : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then η * (u (A ∪ {a, b}) + u (A \ {a, b})) else u A

theorem gateValue_nonneg {η : ℝ} (hη : 0 ≤ η) (a b : ι) {u : Finset ι → ℝ} (hu : ∀ A, 0 ≤ u A) (A : Finset ι) :
    0 ≤ gateValue η a b u A := by
  unfold gateValue
  split_ifs
  · exact mul_nonneg hη (add_nonneg (hu _) (hu _))
  · exact hu A

/-- The value after a gate `{x, y}` with `x ∈ A` and `y ∉ A`. -/
theorem gateValue_of_mem (η : ℝ) {x y : ι} (u : Finset ι → ℝ) {A : Finset ι} (hx : x ∈ A) (hy : y ∉ A) :
    gateValue η x y u A = η * (u (insert y A) + u (A.erase x)) := by
  have e1 : A ∪ {x, y} = insert y A := by
    rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union,
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hx)]
  have e2 : A \ {x, y} = A.erase x := by
    rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hy]
  unfold gateValue
  rw [ite_eq_left (Or.inl ⟨hx, hy⟩), e1, e2]

theorem gateValue_comm (η : ℝ) (a b : ι) (u : Finset ι → ℝ) (A : Finset ι) :
    gateValue η a b u A = gateValue η b a u A := by
  unfold gateValue
  rw [Finset.pair_comm a b]
  exact if_congr (by tauto) rfl rfl

/-- A gate with both sites or no site in `A` does not change the value of `A`. -/
theorem gateValue_of_iff (η : ℝ) {a b : ι} (u : Finset ι → ℝ) {A : Finset ι} (h : a ∈ A ↔ b ∈ A) :
    gateValue η a b u A = u A := by
  unfold gateValue
  exact ite_eq_right (by tauto)

/-- The bound for sets of sites. -/
def BlockValueBound (P : Finset ι → V →ₗ[ℂ] V) (θ : ℝ) (φ : ℕ → ℝ) (c : ℝ) (v : V) (u : Finset ι → ℝ) : Prop :=
  ∀ A : Finset ι, A.Nonempty → ‖P A v‖ ^ 2 ≤ c * (φ A.card * u A ^ θ)

/-- The bound for two gates with a common site. -/
def PairBound (P : Finset ι → V →ₗ[ℂ] V) (η θ : ℝ) (φ : ℕ → ℝ) (c : ℝ) (v : V) (u : Finset ι → ℝ) : Prop :=
  ∀ x y z : ι, x ≠ y → x ≠ z → y ≠ z →
    ‖P {x, z} (P {x, y} v)‖ ^ 2 ≤ c * (φ 2 * (η * (u {x, y, z} + u {z})) ^ θ)

/-- A gate with both sites or no site in `A` does not increase `‖P A v‖`. -/
theorem RegionProj.norm_sq_gate_le_of_iff (h : RegionProj P) {A : Finset ι} {a b : ι} (hab : a ∈ A ↔ b ∈ A) (v : V) :
    ‖P A (P {a, b} v)‖ ^ 2 ≤ ‖P A v‖ ^ 2 := by
  by_cases ha : a ∈ A
  · rw [h.absorb (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hab.1 ha)))]
  · have hd : Disjoint A {a, b} := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨ha, fun hb => ha (hab.2 hb)⟩
    rw [h.comm hd]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ _) 2

/-- The one-gate inequality for a set of one site. -/
theorem BlockValueBound.gate_of_card_eq_one (h : RegionProj P) {η θ c : ℝ} {φ : ℕ → ℝ} (hc : 0 ≤ c) {v : V}
    {u : Finset ι → ℝ} (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P θ φ c v u)
    (hone : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → φ 2 * u ^ θ ≤ φ 1 * (η * (u + v)) ^ θ) {A : Finset ι} {x y : ι}
    (hx : x ∈ A) (hy : y ∉ A) (h1 : A.card = 1) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ c * (φ A.card * (η * (u (insert y A) + u (A.erase x))) ^ θ) := by
  have h3 := hv (insert y A) (Finset.insert_nonempty _ _)
  rw [Finset.card_insert_of_notMem hy, h1] at h3
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1
  obtain rfl := Finset.mem_singleton.1 hx
  rw [h.fix (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y})), Finset.pair_comm x y]
  refine h3.trans ?_
  rw [Finset.card_singleton]
  exact mul_le_mul_of_nonneg_left (hone _ _ (hu _) (hu _)) hc

/-- The one-gate inequality for a set of at least two sites, from the inequality of `PurityWeight.gate` for its size. -/
theorem BlockValueBound.gate_of_two_le_card (h : RegionProj P) {η θ c : ℝ} {φ : ℕ → ℝ} (hc : 0 ≤ c) {v : V}
    {u : Finset ι → ℝ} (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P θ φ c v u) {A : Finset ι} {x y : ι}
    (hx : x ∈ A) (hy : y ∉ A) (h1 : 2 ≤ A.card)
    (hgate : ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ BlockSq P 1 1 (A.card - 1) b ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (1 - b) * (φ (A.card + 1) * u ^ θ) + b * (φ (A.card - 1) * v ^ θ) ≤ φ A.card * (η * (u + v)) ^ θ) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ c * (φ A.card * (η * (u (insert y A) + u (A.erase x))) ^ θ) := by
  obtain ⟨b, hb0, hb1, hb, hφ⟩ := hgate
  have h2 := h.norm_sq_gate_le hx hy hb0 hb v
  have h3 := hv (insert y A) (Finset.insert_nonempty _ _)
  rw [Finset.card_insert_of_notMem hy] at h3
  have h4 := hv (A.erase x) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega))
  rw [Finset.card_erase_of_mem hx] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hb1)
  have h6 := mul_le_mul_of_nonneg_left h4 hb0
  have h7 := mul_le_mul_of_nonneg_left (hφ _ _ (hu (insert y A)) (hu (A.erase x))) hc
  linarith only [h2, h5, h6, h7]

/-- **A weight that compares `k` copies with two copies.** For a gate at the boundary of a block with `a ≥ 3` sites, the
mean of `φ(a + 1) u^θ` and `φ(a - 1) v^θ` with the weights of `RegionProj.norm_sq_gate_le` is at most
`φ(a) (η (u + v))^θ`, where `u` and `v` are the values on two copies for the larger and the smaller block. For `a = 1`
the block always grows. For `a = 2` the bound is `PairBound`, and every gate keeps it. -/
structure PurityWeight (P : Finset ι → V →ₗ[ℂ] V) (η θ : ℝ) (φ : ℕ → ℝ) : Prop where
  pos : ∀ a, 1 ≤ a → 0 < φ a
  one : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → φ 2 * u ^ θ ≤ φ 1 * (η * (u + v)) ^ θ
  gate : ∀ a, 3 ≤ a → ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ BlockSq P 1 1 (a - 1) b ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    (1 - b) * (φ (a + 1) * u ^ θ) + b * (φ (a - 1) * v ^ θ) ≤ φ a * (η * (u + v)) ^ θ
  pair : ∀ (c : ℝ) (v : V) (u : Finset ι → ℝ), 0 ≤ c → (∀ A, 0 ≤ u A) → BlockValueBound P θ φ c v u →
    PairBound P η θ φ c v u → ∀ a b, a ≠ b → PairBound P η θ φ c (P {a, b} v) (gateValue η a b u)

/-- A gate at the boundary of a block keeps the bound by the values on two copies. -/
theorem PurityWeight.norm_sq_gate_le {η θ : ℝ} {φ : ℕ → ℝ} (w : PurityWeight P η θ φ) (h : RegionProj P) {c : ℝ}
    (hc : 0 ≤ c) {v : V} {u : Finset ι → ℝ} (hu : ∀ A, 0 ≤ u A) (hv : BlockValueBound P θ φ c v u)
    (hp : PairBound P η θ φ c v u) {A : Finset ι} {x y : ι} (hx : x ∈ A) (hy : y ∉ A) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ c * (φ A.card * (η * (u (insert y A) + u (A.erase x))) ^ θ) := by
  have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
  rcases hcard.eq_or_lt with h1 | h1
  · exact hv.gate_of_card_eq_one h hc hu w.one hx hy h1.symm
  · rcases (Nat.succ_le_of_lt h1).eq_or_lt with h2 | h2
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (A.erase x).card = 1 by
        rw [Finset.card_erase_of_mem hx]
        omega)
      obtain rfl : A = {x, z} := (Finset.insert_erase hx).symm.trans (by rw [hz])
      have hxz : x ≠ z := (Finset.ne_of_mem_erase (hz ▸ Finset.mem_singleton_self z)).symm
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hz, Finset.card_pair hxz, Finset.insert_comm y x]
      exact hp x y z (Ne.symm hy.1) hxz hy.2
    · exact hv.gate_of_two_le_card h hc hu hx hy h1 (w.gate A.card h2)

/-- **If the one-gate inequality holds for all blocks with at least two sites, then the bound for two gates
follows.** -/
theorem purityWeight_of_gate (h : RegionProj P) {η θ : ℝ} {φ : ℕ → ℝ} (hη : 0 ≤ η) (hpos : ∀ a, 1 ≤ a → 0 < φ a)
    (hone : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → φ 2 * u ^ θ ≤ φ 1 * (η * (u + v)) ^ θ)
    (hgate : ∀ a, 2 ≤ a → ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ BlockSq P 1 1 (a - 1) b ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (1 - b) * (φ (a + 1) * u ^ θ) + b * (φ (a - 1) * v ^ θ) ≤ φ a * (η * (u + v)) ^ θ) :
    PurityWeight P η θ φ := by
  have key : ∀ {c : ℝ} {v : V} {u : Finset ι → ℝ}, 0 ≤ c → (∀ A, 0 ≤ u A) → BlockValueBound P θ φ c v u →
      ∀ {A : Finset ι} {x y : ι}, x ∈ A → y ∉ A →
        ‖P A (P {x, y} v)‖ ^ 2 ≤ c * (φ A.card * (η * (u (insert y A) + u (A.erase x))) ^ θ) := by
    intro c v u hc hu hv A x y hx hy
    have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
    rcases hcard.eq_or_lt with h1 | h1
    · exact hv.gate_of_card_eq_one h hc hu hone hx hy h1.symm
    · exact hv.gate_of_two_le_card h hc hu hx hy h1 (hgate A.card h1)
  refine ⟨hpos, hone, fun a ha => hgate a (by omega), fun c v u hc hu hv _ a b _ x y z hxy hxz hyz => ?_⟩
  have hv' : BlockValueBound P θ φ c (P {a, b} v) (gateValue η a b u) := by
    intro A hA
    by_cases hab : a ∈ A ↔ b ∈ A
    · rw [gateValue_of_iff η u hab]
      exact (h.norm_sq_gate_le_of_iff hab v).trans (hv A hA)
    · by_cases ha : a ∈ A
      · have hb : b ∉ A := fun hb => hab ⟨fun _ => hb, fun _ => ha⟩
        rw [gateValue_of_mem η u ha hb]
        exact key hc hu hv ha hb
      · have hb : b ∈ A := by tauto
        rw [gateValue_comm, gateValue_of_mem η u hb ha, Finset.pair_comm a b]
        exact key hc hu hv hb ha
  have hy : y ∉ ({x, z} : Finset ι) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxy.symm, hyz⟩
  have h1 := key hc (gateValue_nonneg hη a b hu) hv' (Finset.mem_insert_self x {z}) hy
  rwa [Finset.card_pair hxz, Finset.insert_comm y x, Finset.erase_insert (mt Finset.mem_singleton.1 hxz)] at h1

/-- The weight `φ(a) = 1/[a] = q^a / (q^(2a) - 1)`, with `θ = 1`. -/
theorem purityWeight_of_corner (hP : RegionProj P) {q : ℕ} (hq : 2 ≤ q)
    (h : ∀ l, 1 ≤ l → BlockSq P 1 1 l (cornerSq ((q : ℝ) ^ 2) l)) :
    PurityWeight P ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) 1 (fun a => (q : ℝ) ^ a / (((q : ℝ) ^ 2) ^ a - 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have hpos : ∀ a, 1 ≤ a → (0 : ℝ) < (q : ℝ) ^ a / (((q : ℝ) ^ 2) ^ a - 1) := fun a h1 =>
    div_pos (pow_pos hq0 a) (sub_pos.2 (one_lt_pow₀ ha (by omega)))
  refine purityWeight_of_gate hP (by positivity) hpos (fun u v hu hv => ?_) fun a h2 => ?_
  · have e : (q : ℝ) ^ 2 / (((q : ℝ) ^ 2) ^ 2 - 1) =
        (q : ℝ) ^ 1 / (((q : ℝ) ^ 2) ^ 1 - 1) * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) := by
      have h1 : (q : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.2 ha).ne'
      have h3 : ((q : ℝ) ^ 2) ^ 2 - 1 = ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 + 1) := by ring
      rw [h3, pow_one, pow_one]
      field_simp
    rw [Real.rpow_one, Real.rpow_one, e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) (mul_nonneg (hpos 1 le_rfl).le (by positivity))
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    refine ⟨cornerSq ((q : ℝ) ^ 2) m, cornerSq_nonneg ha m, (cornerSq_lt_one ha hm).le, h m hm, fun u v _ _ => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := values_pos ha hm
    have c1 : ((q : ℝ) ^ 2) ^ (m + 1 + 1) = ((q : ℝ) ^ 2) ^ 2 * ((q : ℝ) ^ 2) ^ m := by ring
    have c2 : ((q : ℝ) ^ 2) ^ (m + 1) = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ m := by ring
    have e1 : (1 - cornerSq ((q : ℝ) ^ 2) m) * ((q : ℝ) ^ (m + 1 + 1) / (((q : ℝ) ^ 2) ^ (m + 1 + 1) - 1)) =
        (q : ℝ) ^ (m + 1) / (((q : ℝ) ^ 2) ^ (m + 1) - 1) * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) := by
      rw [one_sub_cornerSq ha hm, c1, c2, pow_succ (q : ℝ) (m + 1)]
      generalize ((q : ℝ) ^ 2) ^ m = y at p3 p4 p5 ⊢
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : cornerSq ((q : ℝ) ^ 2) m * ((q : ℝ) ^ m / (((q : ℝ) ^ 2) ^ m - 1)) =
        (q : ℝ) ^ (m + 1) / (((q : ℝ) ^ 2) ^ (m + 1) - 1) * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) := by
      unfold cornerSq
      rw [c2, pow_succ (q : ℝ) m]
      generalize ((q : ℝ) ^ 2) ^ m = y at p3 p4 p5 ⊢
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [Nat.add_sub_cancel, Real.rpow_one, Real.rpow_one, Real.rpow_one, ← mul_assoc, ← mul_assoc, e1, e2]
    exact le_of_eq (by ring)

end StrongKDesign

end
