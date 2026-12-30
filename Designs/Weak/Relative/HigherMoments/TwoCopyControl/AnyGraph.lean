import Designs.Weak.Relative.HigherMoments.ChainGap.WindowBound
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Schedules

/-!
# Two copies control `k` copies, for every random circuit

Proofs of `GapOfTwoCopies` and `GapOfTwoCopiesQubit` (`Statement.lean`). Let `Φ` be the average over a random circuit on
`k` copies, or on two copies, and let `E` be the global twirl. If `‖Φ Z‖ ≤ δ ‖Z‖` for all `Z` on two copies with
`E Z = 0`, then `‖Φ X‖² ≤ δ^θ ‖X‖²` for all `X` on `k` copies with `E X = 0`. Here `θ = 1` for `q ≥ 3` and for `k ≤ 3`,
and `θ = 2/3` for qubits and every `k`.

## Proof

Let `η = q/(q² + 1)`. For a set `A` of sites let `K(A) = ‖E_A X‖²`, where `E_A` is the twirl over `A`, and let `u(A)`
be the pairing of `Z` with the swap of the two copies outside `A`.

1. *One gate, two copies.* A gate `{x, y}` with `x ∈ A` and `y ∉ A` replaces `u(A)` by
   `η (u(A ∪ {y}) + u(A \ {x}))`. This is an equality.
2. *One gate, `k` copies.* The same gate replaces `K(A)` by at most `(1 - b) K(A ∪ {y}) + b K(A \ {x})`, where `b` is a
   bound for `‖P_{x,y} E_A - E_(A ∪ {y})‖²` (`RegionProj.norm_sq_gate_le`). For `q ≥ 3` and for `k ≤ 3` one can take
   `b = [1][a - 1] / ([2][a])` with `a = |A|` and `[a] = q^a - q^(-a)`. Then `1 - b = [1][a + 1] / ([2][a])`, and
   `[1]/[2] = η`. So `[|A|] K(A)` follows the rule of step 1 with `≤` in place of `=`.
3. *The invariant* (`DominatedBy`). By 1 and 2 a gate keeps the bound `[|A|] K(A) ≤ c u(A)` for all `A`. The left side is
   convex in `X` and the right side is linear in `Z`, so an average over random lists of gates keeps it too. It also
   keeps `‖X - E_x X‖² ≤ c u({x})` for every site `x`: a gate at `x` makes the left side zero, and any other gate does
   not change the right side.
4. *The start.* For `Z` take the state `|0…0⟩⟨0…0|` on both copies minus its Haar average. Then `u(A) > 0` unless `A` is
   empty or contains all sites, so the bound holds for every `X` with `E X = 0` and some `c`.
5. *The end.* `‖X‖² = K({x}) + ‖X - E_x X‖²` for any site `x`. So the pairing `u({x})` bounds the norm. After `m` uses
   of `Ψ = Φ† Φ` on both sides it is at most `C δ^(2m)`. Hence `‖Ψ^m X‖² ≤ C' δ^(2m)`, and the constant disappears
   (`hsN_schedCE_le_of_pow`): `‖Φ X‖² ≤ δ ‖X‖²`.

For qubits and `k ≥ 4` the bound `b` is `1/4` for `|A| = 2`, larger than `4/25`. The proof is the same with
`K(A) ≤ c φ(|A|) u(A)^(2/3)`, because `u^(2/3)` is concave. Step 2 then uses Hölder's inequality
(`add_mul_rpow_le`), and the weight is `φ(1) = 1`, `φ(a) = 2.16 · 2^(-a)` for `a ≥ 2`.

## Main results

* `PurityWeight`: what steps 1 and 2 need from the weight `φ`. `purityWeight_of_corner`: `φ(a) = 1/[a]` with `θ = 1`.
  `purityWeight_qubit`: the weight for qubits with `θ = 2/3`.
* `DominatedBy`: the invariant. `DominatedBy.gate`, `DominatedBy.schedCE`: step 3. `exists_dominatedBy`: step 4.
* **`hsN_schedCE_le_of_purityWeight`**: step 5, for `t` copies of the unitary and `t'` copies of its conjugate.
* **`gapOfTwoCopies : GapOfTwoCopies`**, **`gapOfTwoCopiesQubit : GapOfTwoCopiesQubit`**.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The weight -/

section Weight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V}

/-- **A weight that compares `k` copies with two copies.** For a gate at the boundary of a block with `a` sites, the
mean of `φ(a + 1) u^θ` and `φ(a - 1) v^θ` with the weights of `RegionProj.norm_sq_gate_le` is at most
`φ(a) (η (u + v))^θ`, where `u` and `v` are the values on two copies for the larger and the smaller block. For `a = 1`
the block always grows. -/
structure PurityWeight (P : Finset ι → V →ₗ[ℂ] V) (η θ : ℝ) (φ : ℕ → ℝ) : Prop where
  pos : ∀ a, 1 ≤ a → 0 < φ a
  one : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → φ 2 * u ^ θ ≤ φ 1 * (η * (u + v)) ^ θ
  gate : ∀ a, 2 ≤ a → ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ BlockSq P 1 1 (a - 1) b ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    (1 - b) * (φ (a + 1) * u ^ θ) + b * (φ (a - 1) * v ^ θ) ≤ φ a * (η * (u + v)) ^ θ

/-- A gate at the boundary of a block keeps the bound by the values on two copies. -/
theorem PurityWeight.norm_sq_gate_le {η θ : ℝ} {φ : ℕ → ℝ} (w : PurityWeight P η θ φ) (h : RegionProj P) {c : ℝ}
    (hc : 0 ≤ c) {v : V} {u : Finset ι → ℝ} (hu : ∀ A, 0 ≤ u A)
    (hv : ∀ A : Finset ι, A.Nonempty → ‖P A v‖ ^ 2 ≤ c * (φ A.card * u A ^ θ)) {A : Finset ι} {x y : ι}
    (hx : x ∈ A) (hy : y ∉ A) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ c * (φ A.card * (η * (u (insert y A) + u (A.erase x))) ^ θ) := by
  have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
  have h3 := hv (insert y A) (Finset.insert_nonempty _ _)
  rw [Finset.card_insert_of_notMem hy] at h3
  rcases hcard.eq_or_lt with h1 | h1
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1.symm
    obtain rfl := Finset.mem_singleton.1 hx
    rw [h.fix (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y})), Finset.pair_comm x y]
    refine h3.trans ?_
    rw [Finset.card_singleton]
    exact mul_le_mul_of_nonneg_left (w.one _ _ (hu _) (hu _)) hc
  · obtain ⟨b, hb0, hb1, hb, hφ⟩ := w.gate A.card h1
    have h2 := h.norm_sq_gate_le hx hy hb0 hb v
    have h4 := hv (A.erase x) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega))
    rw [Finset.card_erase_of_mem hx] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hb1)
    have h6 := mul_le_mul_of_nonneg_left h4 hb0
    have h7 := mul_le_mul_of_nonneg_left (hφ _ _ (hu (insert y A)) (hu (A.erase x))) hc
    linarith only [h2, h5, h6, h7]

/-- The weight `φ(a) = 1/[a] = q^a / (q^(2a) - 1)`, with `θ = 1`. -/
theorem purityWeight_of_corner {q : ℕ} (hq : 2 ≤ q)
    (h : ∀ l, 1 ≤ l → BlockSq P 1 1 l (cornerSq ((q : ℝ) ^ 2) l)) :
    PurityWeight P ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) 1 (fun a => (q : ℝ) ^ a / (((q : ℝ) ^ 2) ^ a - 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have hpos : ∀ a, 1 ≤ a → (0 : ℝ) < (q : ℝ) ^ a / (((q : ℝ) ^ 2) ^ a - 1) := fun a h1 =>
    div_pos (pow_pos hq0 a) (sub_pos.2 (one_lt_pow₀ ha (by omega)))
  refine ⟨hpos, fun u v hu hv => ?_, fun a h2 => ?_⟩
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

/-- Hölder's inequality for two terms, with the exponents `3` and `3/2`. -/
theorem add_mul_rpow_le {A B D η u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : A ^ 3 + B ^ 3 ≤ D ^ 3 * η ^ 2) :
    A * u ^ (2 / 3 : ℝ) + B * v ^ (2 / 3 : ℝ) ≤ D * (η * (u + v)) ^ (2 / 3 : ℝ) := by
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin 2)) (p := 3) (q := 3 / 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) (f := ![A, B])
    (g := ![u ^ (2 / 3 : ℝ), v ^ (2 / 3 : ℝ)])
    (fun i _ => by fin_cases i <;> simp [hA, hB])
    (fun i _ => by fin_cases i <;> simp [Real.rpow_nonneg hu, Real.rpow_nonneg hv])
  have e : ∀ {z : ℝ}, 0 ≤ z → (z ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = z := fun hz => by
    rw [← Real.rpow_mul hz, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have e3 : ∀ z : ℝ, z ^ (3 : ℝ) = z ^ 3 := fun z => by exact_mod_cast Real.rpow_natCast z 3
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e hu, e hv, e3] at h1
  rw [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at h1
  refine h1.trans ?_
  have h2 : (A ^ 3 + B ^ 3) ^ (1 / 3 : ℝ) ≤ D * η ^ (2 / 3 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hD, ← Real.rpow_mul hη]
    norm_num
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (add_nonneg hu hv) _)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hη (add_nonneg hu hv), mul_assoc]

/-- The weight for qubits: `φ(1) = 1` and `φ(a) = 2.16 · 2^(-a)` for `a ≥ 2`, with `θ = 2/3`. -/
theorem purityWeight_qubit (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h : ∀ l, 2 ≤ l → BlockSq P 1 1 l (1 / 5)) :
    PurityWeight P (2 / 5) (2 / 3) (fun a => if a = 1 then 1 else 2.16 * (1 / 2) ^ a) := by
  refine ⟨fun a _ => ?_, fun u v hu hv => ?_, fun a ha => ?_⟩
  · split_ifs <;> positivity
  · have h2 := add_mul_rpow_le (A := 2.16 * (1 / 2) ^ 2) (B := 0) (D := 1) (η := 2 / 5) (by norm_num) le_rfl
      zero_le_one (by norm_num) hu hv (by norm_num)
    rw [zero_mul, add_zero] at h2
    exact h2
  · rcases ha.eq_or_lt with rfl | ha
    · refine ⟨(1 / 2) ^ 2, by norm_num, by norm_num, h1, fun u v hu hv => ?_⟩
      have h2 := add_mul_rpow_le (A := (1 - (1 / 2) ^ 2) * (2.16 * (1 / 2) ^ 3)) (B := (1 / 2) ^ 2 * 1)
        (D := 2.16 * (1 / 2) ^ 2) (η := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv
        (by norm_num)
      refine (le_of_eq ?_).trans h2
      norm_num [mul_assoc]
      ring
    · refine ⟨1 / 5, by norm_num, by norm_num, h _ (by omega), fun u v hu hv => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      have hz : (0 : ℝ) < (1 / 2) ^ m := by positivity
      have h2 := add_mul_rpow_le (A := (1 - 1 / 5) * (2.16 * (1 / 2) ^ (m + 1 + 1))) (B := 1 / 5 * (2.16 * (1 / 2) ^ m))
        (D := 2.16 * (1 / 2) ^ (m + 1)) (η := 2 / 5) (by positivity) (by positivity) (by positivity) (by norm_num)
        hu hv (by
          rw [pow_succ _ (m + 1), pow_succ _ m]
          have h3 : (0 : ℝ) < ((1 / 2) ^ m) ^ 3 := by positivity
          nlinarith only [h3])
      rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ← mul_assoc, ← mul_assoc (1 / 5 : ℝ)]
      exact h2

end Weight

/-! ## The invariant -/

section Channel

variable {n q : ℕ} {t t' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **`Z` on two copies bounds `X` on `k` copies.** Let `u(A)` be the pairing of `Z` with the swap of the two copies
outside `A`. Then `u(A) ≥ 0`, `‖E_A X‖² ≤ c φ(|A|) u(A)^θ` for every nonempty set `A` of sites, and
`‖X - E_x X‖² ≤ c u({x})^θ` for every site `x`. -/
structure DominatedBy (φ : ℕ → ℝ) (θ c : ℝ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)
    (Z : TwoMat n q) : Prop where
  nonneg : ∀ A, 0 ≤ (wallPair Z A).re
  block : ∀ A : Finset (Fin n), A.Nonempty → hsN (regionCE t t' α A X) ≤ c * (φ A.card * (wallPair Z A).re ^ θ)
  site : ∀ x, hsN (X - regionCE t t' α {x} X) ≤ c * (wallPair Z {x}).re ^ θ

variable {φ : ℕ → ℝ} {θ c : ℝ}

/-- For a gate with exactly one site in `A`, the sets `A ∪ e` and `A \ e`. -/
theorem union_sdiff_of_isConflict {A : Finset (Fin n)} {e : Edge n} (he : IsConflict A e) :
    ∃ x y, x ∈ A ∧ y ∉ A ∧ ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} ∧ A ∪ {e.1.1, e.1.2} = insert y A ∧
      A \ {e.1.1, e.1.2} = A.erase x := by
  have key : ∀ x y, x ∈ A → y ∉ A → A ∪ {x, y} = insert y A ∧ A \ {x, y} = A.erase x := fun x y hx hy => by
    constructor
    · rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union,
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hx)]
    · rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hy]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, h1, h2, rfl, key _ _ h1 h2⟩
  · refine ⟨_, _, h2, h1, Finset.pair_comm _ _, ?_⟩
    rw [Finset.pair_comm]
    exact key _ _ h2 h1

/-- **A gate keeps the bound.** -/
theorem DominatedBy.gate (hq : 2 ≤ q) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) (e : Edge n) :
    DominatedBy φ θ c (gateCE t t' α e X) (gateCE 2 0 Unit e Z) := by
  have hre : ∀ {A : Finset (Fin n)}, IsConflict A e → (wallPair (gateCE 2 0 Unit e Z) A).re =
      (q : ℝ) / ((q : ℝ) ^ 2 + 1) *
        ((wallPair Z (A ∪ {e.1.1, e.1.2})).re + (wallPair Z (A \ {e.1.1, e.1.2})).re) := fun he => by
    rw [wallPair_gateCE_of_isConflict hq he, Complex.re_ofReal_mul, Complex.add_re]
  refine ⟨re_wallPair_gateCE_nonneg hq h.nonneg e, fun A hA => ?_, fun x => ?_⟩
  · by_cases he : IsConflict A e
    · obtain ⟨x, y, hx, hy, e1, e2, e3⟩ := union_sdiff_of_isConflict he
      rw [hre he, e2, e3, gateCE_eq_regionCE_pair, e1, ← norm_sq_regionOp, ← regionOp_vecE]
      exact w.norm_sq_gate_le (regionProj_regionOp (n := n) (q := q) t t' α hq) hc h.nonneg
        (fun B hB => by
          rw [norm_sq_regionOp]
          exact h.block B hB) hx hy
    · rw [wallPair_gateCE_of_not_isConflict he]
      exact (hsN_regionCE_gateCE_le he X).trans (h.block A hA)
  · by_cases hx : x ∈ ({e.1.1, e.1.2} : Finset (Fin n))
    · rw [gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t t' (Finset.singleton_subset_iff.2 hx), sub_self]
      exact (le_of_eq (by simp [hsN])).trans
        (mul_nonneg hc (Real.rpow_nonneg (re_wallPair_gateCE_nonneg hq h.nonneg e _) θ))
    · have he : ¬ IsConflict {x} e := by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rintro (⟨h1, -⟩ | ⟨-, h1⟩)
        · exact hx.1 (Finset.mem_singleton.1 h1).symm
        · exact hx.2 (Finset.mem_singleton.1 h1).symm
      have hd : Disjoint ({x} : Finset (Fin n)) {e.1.1, e.1.2} := Finset.disjoint_singleton_left.2 hx
      have hcomm := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t t' α hd) X
      simp only [LinearMap.comp_apply] at hcomm
      rw [wallPair_gateCE_of_not_isConflict he, gateCE_eq_regionCE_pair, hcomm, ← map_sub]
      exact (hsN_map_le (isCondExp_regionCE t t' α _) _).trans (h.site x)

/-- A list of gates keeps the bound. -/
theorem DominatedBy.chanList (hq : 2 ≤ q) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (l : List (Edge n))
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) :
    DominatedBy φ θ c (StrongKDesign.chanList t t' α l X) (StrongKDesign.chanList 2 0 Unit l Z) := by
  induction l generalizing X Z with
  | nil => exact h
  | cons e l ih => exact ih (h.gate hq hc w e)

/-- A bound of a squared norm by a concave power passes to the average over a random list. -/
theorem hsN_map_schedCE_le {S : RandomSchedule n} (L : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {K : ℝ} (hK : 0 ≤ K) {u : S.Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω) {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ}
    (h : ∀ ω, hsN (L (chanList t t' α (S.sched ω) X)) ≤ K * u ω ^ θ) :
    hsN (L (schedCE t t' α S X)) ≤ K * (∑ ω, S.prob ω * u ω) ^ θ := by
  have h1 : ∑ ω, S.prob ω * u ω ^ θ ≤ (∑ ω, S.prob ω * u ω) ^ θ := by
    have h2 := (Real.concaveOn_rpow hθ0 hθ1).le_map_sum (t := Finset.univ) (w := S.prob) (p := u)
      (fun ω _ => S.prob_nonneg ω) S.sum_prob (fun ω _ => Set.mem_Ici.2 (hu ω))
    simpa only [smul_eq_mul] using h2
  rw [schedCE_apply, map_sum]
  simp only [map_smul]
  refine (hsN_sum_smul_le S.prob_nonneg S.sum_prob _).trans ?_
  calc ∑ ω, S.prob ω * hsN (L (chanList t t' α (S.sched ω) X))
      ≤ ∑ ω, S.prob ω * (K * u ω ^ θ) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (S.prob_nonneg ω)
    _ = K * ∑ ω, S.prob ω * u ω ^ θ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK

/-- **The average over a random list of gates keeps the bound.** -/
theorem DominatedBy.schedCE (hq : 2 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (S : RandomSchedule n)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) :
    DominatedBy φ θ c (StrongKDesign.schedCE t t' α S X) (StrongKDesign.schedCE 2 0 Unit S Z) := by
  have hl := fun ω => h.chanList hq hc w (S.sched ω)
  refine ⟨re_wallPair_schedCE_nonneg hq S h.nonneg, fun A hA => ?_, fun x => ?_⟩
  · rw [re_wallPair_schedCE, ← mul_assoc]
    refine hsN_map_schedCE_le (regionCE t t' α A) hθ0 hθ1 (mul_nonneg hc (w.pos _ (Finset.card_pos.2 hA)).le)
      (fun ω => (hl ω).nonneg A) fun ω => ?_
    rw [mul_assoc]
    exact (hl ω).block A hA
  · rw [re_wallPair_schedCE]
    have h1 := hsN_map_schedCE_le (LinearMap.id - regionCE t t' α {x}) hθ0 hθ1 hc (fun ω => (hl ω).nonneg {x})
      (X := X) fun ω => by
        rw [LinearMap.sub_apply, LinearMap.id_apply]
        exact (hl ω).site x
    rwa [LinearMap.sub_apply, LinearMap.id_apply] at h1

/-- `Ψ^m` on both sides keeps the bound. -/
theorem DominatedBy.schedSq_pow (hq : 2 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (S : RandomSchedule n)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) (m : ℕ) :
    DominatedBy φ θ c ((schedSq t t' α S ^ m) X) ((schedSq 2 0 Unit S ^ m) Z) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [schedSq_pow_succ, schedSq_pow_succ]
    exact (ih.schedCE hq hθ0 hθ1 hc w S).schedCE hq hθ0 hθ1 hc w (reversedSchedule S)

/-- **The start.** A matrix on two copies whose pairings are positive, except those with the identity and the global swap,
bounds every `X` with `E X = 0`. -/
theorem exists_dominatedBy (hn : 2 ≤ n) (hφ : ∀ a, 1 ≤ a → 0 < φ a) {Z : TwoMat n q}
    (h0 : ∀ A, 0 ≤ (wallPair Z A).re) (h1 : ∀ A, ¬ Absorbed A → 0 < (wallPair Z A).re)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    ∃ c, 0 ≤ c ∧ DominatedBy φ θ c X Z := by
  obtain ⟨c₁, h₁⟩ := (Set.finite_range fun A : Finset (Fin n) =>
    hsN X / (φ A.card * (wallPair Z A).re ^ θ)).bddAbove
  obtain ⟨c₂, h₂⟩ := (Set.finite_range fun x : Fin n => hsN X / (wallPair Z {x}).re ^ θ).bddAbove
  have hc : 0 ≤ max 0 (max c₁ c₂) := le_max_left _ _
  refine ⟨max 0 (max c₁ c₂), hc, h0, fun A hA => ?_, fun x => ?_⟩
  · by_cases hu : A = Finset.univ
    · rw [hu, ← haarCE_eq_regionCE_univ, hX]
      refine (le_of_eq (by simp [hsN])).trans (mul_nonneg hc (mul_nonneg (hφ _ ?_).le (Real.rpow_nonneg (h0 _) _)))
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    · have hpos := mul_pos (hφ _ (Finset.card_pos.2 hA)) (Real.rpow_pos_of_pos (h1 A (by
          rintro (h | h)
          · exact hA.ne_empty h
          · exact hu h)) θ)
      refine (hsN_map_le (isCondExp_regionCE t t' α A) X).trans ((div_le_iff₀ hpos).1 ?_)
      exact (h₁ ⟨A, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hpos := Real.rpow_pos_of_pos (h1 {x} (by
      rintro (h | h)
      · exact Finset.singleton_ne_empty x h
      · have h2 := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
        omega)) θ
    refine (hsN_sub_map_le (isCondExp_regionCE t t' α {x}) X).trans ((div_le_iff₀ hpos).1 ?_)
    exact (h₂ ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ## The comparison -/

/-- **The purities decay with the rate `δ`.** There is a matrix `Z` on two copies whose pairings are positive, except those
with the identity and the global swap, and the pairings of `(Φ†Φ)^m Z` with the swaps outside one site are of order
`δ^(2m)`. -/
def PurityDecay (q : ℕ) (S : RandomSchedule n) (δ : ℝ) : Prop :=
  ∃ Z : TwoMat n q, (∀ A, 0 ≤ (wallPair Z A).re) ∧ (∀ A, ¬ Absorbed A → 0 < (wallPair Z A).re) ∧
    ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (x : Fin n), (wallPair ((schedSq 2 0 Unit S ^ m) Z) {x}).re ≤ C * δ ^ (2 * m)

/-- A bound for `Φ` on two copies is a rate of decay of the purities: start with the state `|0…0⟩⟨0…0|` on both copies
minus its Haar average. -/
theorem purityDecay_of_hsN (hq : 2 ≤ q) {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h2 : ∀ Z : TwoMat n q, haarCE 2 0 Unit Z = 0 → hsN (schedCE 2 0 Unit S Z) ≤ δ ^ 2 * hsN Z) :
    PurityDecay q S δ := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, hZ⟩ := exists_wallPair_schedSq_pow_le hδ h2 (haarCE_purityExcess (n := n) (q := q))
  exact ⟨purityExcess n q, wallPair_purityExcess_nonneg hq, fun _ hA => wallPair_purityExcess_pos hq hA, C, hC,
    fun m x => hZ m {x}⟩

/-- **Two copies control every sector.** Let `Φ` be the average over a random circuit, with any distribution of the list
of gates. If the purities decay with the rate `δ`, then `‖Φ X‖² ≤ δ^θ ‖X‖²` for all `X` with `E X = 0`, on `t` copies of the unitary and `t'` copies of its conjugate, whenever there is a weight with the exponent
`θ`. -/
theorem hsN_schedCE_le_of_purityWeight (hq : 2 ≤ q) (hn : 2 ≤ n) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) {S : RandomSchedule n}
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : PurityDecay q S δ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ ^ θ * hsN X := by
  obtain ⟨Z, hZ0, hZ1, C, hC, hZ⟩ := hd
  obtain ⟨c, hc, hD⟩ := exists_dominatedBy (θ := θ) hn w.pos hZ0 hZ1 hX
  let x : Fin n := ⟨0, by omega⟩
  refine hsN_schedCE_le_of_pow t t' α (C := c * (φ 1 + 1) * C ^ θ) (Real.rpow_nonneg hδ θ) S X fun m => ?_
  have hm := hD.schedSq_pow hq hθ0.le hθ1 hc w S m
  have h3 := hm.block {x} (Finset.singleton_nonempty x)
  have h4 := hm.site x
  rw [Finset.card_singleton] at h3
  have h5 : (wallPair ((schedSq 2 0 Unit S ^ m) Z) {x}).re ^ θ ≤ C ^ θ * (δ ^ θ) ^ (2 * m) := by
    refine (Real.rpow_le_rpow (hm.nonneg _) (hZ m x) hθ0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC (pow_nonneg hδ _), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hδ,
      ← Real.rpow_mul hδ, mul_comm θ]
  have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc (add_nonneg (w.pos 1 le_rfl).le zero_le_one))
  rw [hsN_pythagoras (isCondExp_regionCE t t' α {x})]
  linarith only [h3, h4, h7]

variable (t t' α)

/-- The value of two copies for the block norm `N(1 | 1 | l)²`, from the three-site bound. -/
theorem blockSq_regionOp_of_threeSiteBound (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {l : ℕ} (hl : 1 ≤ l) :
    BlockSq (regionOp (n := n) (q := q) t t' α) 1 1 l (cornerSq ((q : ℝ) ^ 2) l) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have key : BlockSq (regionOp (n := n) (q := q) t t' α) 1 1 1 (PathGap.overlap q ^ 2) :=
    blockSq_one_one_one fun a b d hab had hbd => prodSqLe_regionOp t t' α
      (hsN_regionCE_three_le_of_threeSiteBound t t' α h3 hab had hbd)
  have eo : PathGap.overlap q ^ 2 = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) ^ 2 := div_pow _ _ _
  have ec : cornerSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, cornerSq_one ha]
  have em : middleSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, middleSq_one ha]
  exact (blockSq_of_start (regionProj_regionOp t t' α hq) ha le_rfl (ec ▸ key) (em ▸ key) hl).1

variable {t t' α}

/-- **The purities control every sector in which the three-site bound holds**: `‖Φ X‖² ≤ δ ‖X‖²`. -/
theorem hsN_schedCE_le_of_decay (hq : 2 ≤ q) (hn : 2 ≤ n) (h3 : PathGap.ThreeSiteBound q (t + t'))
    {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ) (hd : PurityDecay q S δ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ * hsN X := by
  have h := hsN_schedCE_le_of_purityWeight hq hn one_pos le_rfl
    (purityWeight_of_corner hq fun l hl => blockSq_regionOp_of_threeSiteBound (n := n) t t' α hq h3 hl) hδ hd hX
  rwa [Real.rpow_one] at h

/-- **The purities control every sector, for qubits**: `‖Φ X‖² ≤ δ^(2/3) ‖X‖²`. -/
theorem hsN_schedCE_le_of_decay_qubit (hn : 2 ≤ n) {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : PurityDecay 2 S δ) {X : Matrix (PReg n 2 t t' × α) (PReg n 2 t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ ^ (2 / 3 : ℝ) * hsN X := by
  have hB := blockBounds_regionOp_qubit (n := n) t t' α
  have w := purityWeight_qubit (hB.corner_half 1 le_rfl) fun l hl => (hB.corner l hl).mono (by norm_num)
  refine hsN_schedCE_le_of_purityWeight (φ := fun a => if a = 1 then 1 else 2.16 * (1 / 2) ^ a) le_rfl hn
    (by norm_num) (by norm_num) ?_ hδ hd hX
  rw [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1) = 2 / 5 by norm_num]
  exact w

end Channel

/-! ## The theorems -/

/-- **Two copies control `k` copies, for every random circuit on every graph**: the proof of `GapOfTwoCopies`. -/
theorem gapOfTwoCopies : GapOfTwoCopies := fun q n k _ _ hqk hn hδ h2 _ _ _ X =>
  sqNorm_le_of_hsN_schedCE_le hδ (fun _ hY => hsN_schedCE_le_of_decay (by omega) hn
    (threeSiteBound_of (k := k + 0) hqk) hδ (purityDecay_of_hsN (by omega) hδ (hsN_schedCE_le_of_sqNorm h2)) hY) X

/-- **Two copies control `k` copies, for qubits and every `k`**: the proof of `GapOfTwoCopiesQubit`. -/
theorem gapOfTwoCopiesQubit : GapOfTwoCopiesQubit := fun _ _ _ _ hn hδ h2 _ _ _ X =>
  sqNorm_le_of_hsN_schedCE_le (Real.rpow_nonneg hδ _) (fun _ hY =>
    hsN_schedCE_le_of_decay_qubit hn hδ (purityDecay_of_hsN le_rfl hδ (hsN_schedCE_le_of_sqNorm h2)) hY) X

end StrongKDesign

end
