import Designs.KCopies.HilbertSchmidt.Sweep
import Designs.Model.Windows
import Designs.Operational.Strong
import Designs.Strong.Relative.Matchings.RegionTwirls
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import Results.SpectralGap

/-!
# The spectral gap of every circuit that connects all sites: proof

Proofs of `WindowGap` and `WindowProductGap` (`Results/SpectralGap.lean`). Let `M` be the `k`-copy average of a window,
a list of gates that connects all sites, and let `E` be the global twirl. Then `‖M X - E X‖² ≤ 2q/(q² + 1) ‖X‖²`.

## Proof

Let `E X = 0`. For a set `A` of sites let `E_A` be the twirl over `A`, and `K(A) = ‖E_A X‖²`.

1. *One gate.* A gate with both sites or no site in `A` does not increase `K(A)`. A gate `{x, y}` with `x ∈ A` and
   `y ∉ A` replaces `K(A)` by at most `(1 - b) K(A ∪ {y}) + b K(A \ {x})`, where `b` is a bound for
   `‖P_{x,y} E_A - E_(A ∪ {y})‖²` (`RegionProj.norm_sq_gate_le`). For every number of copies `b = 0` if `|A| = 1`, and
   `b = 1/(q² + 1)` otherwise, except `b = 1/4` for two qubits.
2. *The weight.* `(1 - b) q^(-(a + 1)) + b q^(-(a - 1)) = 2q/(q² + 1) q^(-a)` for `b = 1/(q² + 1)`. So a bound
   `K(A) ≤ c q^(-|A|)` for all `A` improves at `A` by the factor `2q/(q² + 1)`. For qubits the weight of a single site
   is `2/5` instead of `1/2` (`BlockWeight`).
3. *One window.* If `A` is not the set of all sites, then the window contains a gate with exactly one site in `A`. For
   the set of all sites `K(A) = 0`. So one window improves the bound by this factor for every `A` (`BlockGain`).
4. *The constant disappears.* `m` windows give `‖M' X‖² ≤ C lam^m ‖X‖²`, where `C` does not depend on `m`. The adjoint
   of the average of a word `l` is that of the reversed word. Hence
   `‖M_l X‖² = ⟨X, M_(l l^rev) X⟩ ≤ ‖X‖ ‖M_(l l^rev) X‖`. Start from the window and replace `l` by `l l^rev` again and
   again (`mirrorPow`). After `r` steps the word consists of `2^r` windows, and
   `(‖M X‖² / ‖X‖²)^(2^r) ≤ C lam^(2^r)`. For `r → ∞` this gives `‖M X‖² ≤ lam ‖X‖²`.

A product of windows follows by induction, because each window keeps the condition `E X = 0`.

The proof is for `t` copies of the unitary and `t'` copies of its complex conjugate. The statement needs `t' = 0`, the
strong designs in `Designs/Strong/Relative/EveryArchitecture.lean` need both.

## Main results

* **`RegionProj.norm_sq_gate_le`**: step 1. `blockWeight_of_corner`, `blockWeight_of_corner_two`: step 2.
* `hsN_chanList_le_of_mirrorPow`: step 4 for any factor `lam > 0` and any constant `C`.
* **`hsN_chanList_le_of_isWindow`**: one window contracts every `X` with `E X = 0` by the factor `2q/(q² + 1)`.
* `sqNorm_moment_sub_le_of_windows`: if every window contracts by `lam`, the gap of a circuit with `T` disjoint windows
  is `lam^T`, in the form of the statement.
* `moment_submatrix_fwdEquiv`, `groupTwirl_circuitLaw_parRepA`, `sqNorm_moment_sub_eq`: the averages of the statement as
  the maps of the proof.
* **`windowProductGap : WindowProductGap`**, **`windowGap : WindowGap`**.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw circuitUnitary continuous_circuitUnitary circuitLaw_eq_map fwdEquiv
  tensorPow_kronecker_one)

/-! ## A gate at the boundary of one block -/

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V}

/-- **A gate at the boundary of a block.** Let `x ∈ A` and `y ∉ A`. With a bound `b` for
`‖P_{x,y} P_A - P_(A ∪ {y})‖²`,
`‖P_A P_{x,y} v‖² ≤ (1 - b) ‖P_(A ∪ {y}) v‖² + b ‖P_(A \ {x}) v‖²`. -/
theorem RegionProj.norm_sq_gate_le (h : RegionProj P) {A : Finset ι} {x y : ι} (hx : x ∈ A) (hy : y ∉ A) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : BlockSq P 1 1 (A.card - 1) b) (v : V) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ (1 - b) * ‖P (insert y A) v‖ ^ 2 + b * ‖P (A.erase x) v‖ ^ 2 := by
  have hxy : y ≠ x := fun e => hy (e ▸ hx)
  have hye : y ∉ A.erase x := fun e => hy (Finset.mem_of_mem_erase e)
  have hd : Disjoint ({x, y} : Finset ι) (A.erase x) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨Finset.notMem_erase x A, hye⟩
  have h1 := hb {y} {x} (A.erase x) (Finset.disjoint_singleton.2 hxy) (Finset.disjoint_singleton_left.2 hye)
    (Finset.disjoint_singleton_left.2 (Finset.notMem_erase x A)) (Finset.card_singleton y) (Finset.card_singleton x)
    (Finset.card_erase_of_mem hx)
  have e1 : ({y} : Finset ι) ∪ {x} = {x, y} := by rw [Finset.union_comm, ← Finset.insert_eq]
  have e2 : ({x} : Finset ι) ∪ A.erase x = A := by rw [← Finset.insert_eq, Finset.insert_erase hx]
  have e3 : ({y} : Finset ι) ∪ {x} ∪ A.erase x = insert y A := by
    rw [Finset.union_assoc, e2, ← Finset.insert_eq]
  rw [e3, e1, e2] at h1
  have hA := Finset.subset_insert y A
  have hE : ({x, y} : Finset ι) ⊆ insert y A :=
    Finset.insert_subset (hA hx) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self y A))
  have hS := (Finset.erase_subset x A).trans hA
  have h2 := h1.symm hb0 (h.proj _) (h.proj _) (h.proj _) (P (A.erase x) v - P (insert y A) v)
  rw [map_sub, map_sub, map_sub, h.comm hd, h.absorb (Finset.erase_subset x A), h.fix hE, h.fix hA, h.absorb hS,
    h.fix (Finset.Subset.refl _), sub_self, sub_zero] at h2
  have p1 := Rqc.symProj_norm_sq_sub (h.proj (insert y A)) (P A (P {x, y} v))
  rw [h.absorb hA, h.absorb hE] at p1
  have p2 := Rqc.symProj_norm_sq_sub (h.proj (insert y A)) (P (A.erase x) v)
  rw [h.absorb hS] at p2
  rw [p1, p2] at h2
  linarith only [h2]

/-- **A weight for one block.** `φ a > 0` is a function of the number `a` of sites of the block. A gate at the boundary
of a block with `a` sites replaces its squared norm by the mean of those of a block with `a + 1` and one with `a - 1`
sites, and the mean of `φ` with the same weights is at most `lam φ a`. For `a = 1` the block always grows. -/
structure BlockWeight (P : Finset ι → V →ₗ[ℂ] V) (lam : ℝ) (φ : ℕ → ℝ) : Prop where
  pos : ∀ a, 0 < φ a
  one : φ 2 ≤ lam * φ 1
  gate : ∀ a, 2 ≤ a → ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ BlockSq P 1 1 (a - 1) b ∧ (1 - b) * φ (a + 1) + b * φ (a - 1) ≤ lam * φ a

/-- A gate at the boundary of a block improves the bound by the factor `lam`. -/
theorem BlockWeight.norm_sq_gate_le {lam : ℝ} {φ : ℕ → ℝ} (w : BlockWeight P lam φ) (h : RegionProj P) {c : ℝ}
    (hc : 0 ≤ c) {v : V} (hv : ∀ A : Finset ι, A.Nonempty → ‖P A v‖ ^ 2 ≤ c * φ A.card) {A : Finset ι} {x y : ι}
    (hx : x ∈ A) (hy : y ∉ A) : ‖P A (P {x, y} v)‖ ^ 2 ≤ lam * (c * φ A.card) := by
  have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
  rcases hcard.eq_or_lt with h1 | h1
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1.symm
    obtain rfl := Finset.mem_singleton.1 hx
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have h2 := hv {x, y} (Finset.insert_nonempty _ _)
    rw [Finset.card_pair hxy] at h2
    rw [h.fix (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y})), Finset.card_singleton]
    have h3 := mul_le_mul_of_nonneg_left w.one hc
    linarith only [h2, h3]
  · obtain ⟨b, hb0, hb1, hb, hφ⟩ := w.gate A.card h1
    have h2 := h.norm_sq_gate_le hx hy hb0 hb v
    have h3 := hv (insert y A) (Finset.insert_nonempty _ _)
    have h4 := hv (A.erase x) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega))
    rw [Finset.card_insert_of_notMem hy] at h3
    rw [Finset.card_erase_of_mem hx] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hb1)
    have h6 := mul_le_mul_of_nonneg_left h4 hb0
    have h7 := mul_le_mul_of_nonneg_left hφ hc
    linarith only [h2, h5, h6, h7]

/-- The weight for `q ≥ 3`: `φ a = q^(-a)`, with the factor `2q/(q² + 1)`. -/
theorem blockWeight_of_corner {q : ℕ} (hq : 2 ≤ q) (h : ∀ l, 1 ≤ l → BlockSq P 1 1 l (1 / ((q : ℝ) ^ 2 + 1))) :
    BlockWeight P (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) (fun a => (1 / (q : ℝ)) ^ a) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have h2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  refine ⟨fun a => by positivity, ?_, fun a ha => ⟨1 / ((q : ℝ) ^ 2 + 1), by positivity, ?_, h _ (by omega), ?_⟩⟩
  · rw [pow_one, div_pow, one_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ (q : ℝ) * ((q : ℝ) ^ 2 - 1) := mul_nonneg hq0.le (by nlinarith only [hq2])
    linarith only [h3]
  · rw [div_le_one h2]
    nlinarith only [hq2]
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    refine le_of_eq ?_
    rw [Nat.add_sub_cancel, pow_succ _ (m + 1), pow_succ _ m]
    generalize (1 / (q : ℝ)) ^ m = z
    field_simp
    ring

/-- The weight for qubits: `φ 1 = 2/5` and `φ a = 2^(-a)` for `a ≥ 2`, with the factor `4/5`. A block with two sites has
the larger bound `1/4`. -/
theorem blockWeight_of_corner_two (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) (h : ∀ l, 2 ≤ l → BlockSq P 1 1 l (1 / 5)) :
    BlockWeight P (4 / 5) (fun a => if a = 1 then 2 / 5 else (1 / 2) ^ a) := by
  refine ⟨fun a => ?_, by norm_num, fun a ha => ?_⟩
  · split_ifs <;> positivity
  · rcases ha.eq_or_lt with rfl | ha
    · exact ⟨(1 / 2) ^ 2, by norm_num, by norm_num, h1, by norm_num⟩
    · refine ⟨1 / 5, by norm_num, by norm_num, h _ (by omega), ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        pow_succ _ (m + 1), pow_succ _ m]
      refine le_of_eq ?_
      ring

end Projections

/-! ## Repeated reflection of a word -/

section Mirror

variable {n : ℕ}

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

end Mirror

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

/-- **The constant disappears, for numbers.** Let `y r ≥ 0` with `y r ^ 2 ≤ x * y (r + 1)` and
`y r ≤ C lam^(2^r) x` for every `r`. Then `y 0 ≤ lam x`. -/
theorem le_mul_of_sq_le_mul_succ {x lam C : ℝ} (hlam : 0 < lam) (hx : 0 < x) {y : ℕ → ℝ} (hy0 : ∀ r, 0 ≤ y r)
    (hs : ∀ r, y r ^ 2 ≤ x * y (r + 1)) (h : ∀ r, y r ≤ C * lam ^ 2 ^ r * x) : y 0 ≤ lam * x := by
  have hp : ∀ r, (y 0 / x) ^ 2 ^ r ≤ y r / x := by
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
  exact (div_le_iff₀ hx).1 (le_of_pow_two_pow_le (C := C) hlam fun r => (hp r).trans ((div_le_iff₀ hx).2 (h r)))

section Channel

variable {n q : ℕ} (t : ℕ) {t' : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

/-- `‖M_l X‖⁴ ≤ ‖X‖² ‖M_(l l^rev) X‖²`, because the adjoint of the average of a word is that of the reversed word. -/
theorem hsN_chanList_sq_le (l : List (Edge n)) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN (chanList t t' α l X) ^ 2 ≤ hsN X * hsN (chanList t t' α (l ++ l.reverse) X) := by
  have e : hsN (chanList t t' α l X) = Rqc.hsRe X (chanList t t' α (l ++ l.reverse) X) := by
    rw [chanList_append, hsRe_chanList, List.reverse_reverse]
    rfl
  have h := abs_re_trace_le X (chanList t t' α (l ++ l.reverse) X)
  rw [e, ← hsNorm_sq X, ← hsNorm_sq (chanList t t' α (l ++ l.reverse) X), ← mul_pow]
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- **The constant disappears.** If `‖M' X‖² ≤ C lam^(2^r) ‖X‖²` for the average `M'` of `mirrorPow W r` and every `r`,
then `‖M_W X‖² ≤ lam ‖X‖²`. -/
theorem hsN_chanList_le_of_mirrorPow {lam C : ℝ} (hlam : 0 < lam) (W : List (Edge n))
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)
    (h : ∀ r : ℕ, hsN (chanList t t' α (mirrorPow W r) X) ≤ C * lam ^ 2 ^ r * hsN X) :
    hsN (chanList t t' α W X) ≤ lam * hsN X := by
  rcases (hsN_nonneg X).eq_or_lt with hx | hx
  · have h1 := hsN_chanList_le_hsN α W X
    rw [← hx] at h1 ⊢
    rwa [mul_zero]
  · exact le_mul_of_sq_le_mul_succ (y := fun r => hsN (chanList t t' α (mirrorPow W r) X)) hlam hx
      (fun r => hsN_nonneg _) (fun r => hsN_chanList_sq_le t α _ X) h

/-! ## The contraction of a word of gates -/

variable {t α}

/-- `‖E_A X‖² ≤ c φ(|A|)` for every nonempty set `A` of sites. -/
def BlockBound (φ : ℕ → ℝ) (c : ℝ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → hsN (regionCE t t' α A X) ≤ c * φ A.card

theorem norm_sq_regionOp (A : Finset (Fin n)) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    ‖regionOp t t' α A (Rqc.vecE X)‖ ^ 2 = hsN (regionCE t t' α A X) := by
  rw [regionOp_vecE, Rqc.norm_sq_vecE]
  rfl

/-- A gate with both sites in `A`, or with no site in `A`, does not increase `‖E_A X‖²`. -/
theorem hsN_regionCE_gateCE_le {A : Finset (Fin n)} {e : Edge n} (he : ¬ IsConflict A e)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN (regionCE t t' α A (gateCE t t' α e X)) ≤ hsN (regionCE t t' α A X) := by
  rw [gateCE_eq_regionCE_pair]
  by_cases h1 : e.1.1 ∈ A
  · have h2 : e.1.2 ∈ A := by
      by_contra h2
      exact he (Or.inl ⟨h1, h2⟩)
    rw [regionCE_regionCE_of_subset' α t t' (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))]
  · have h2 : e.1.2 ∉ A := fun h2 => he (Or.inr ⟨h1, h2⟩)
    have hd : Disjoint A {e.1.1, e.1.2} := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨h1, h2⟩
    rw [show regionCE t t' α A (regionCE t t' α {e.1.1, e.1.2} X) =
      regionCE t t' α {e.1.1, e.1.2} (regionCE t t' α A X) from
        LinearMap.congr_fun (regionCE_comm_of_disjoint t t' α hd) X]
    exact hsN_map_le (isCondExp_regionCE t t' α _) _

variable {lam : ℝ} {φ : ℕ → ℝ}

/-- A gate at the boundary of `A` improves the bound by the factor `lam`. -/
theorem BlockBound.hsN_gateCE_le (hq : 2 ≤ q) (w : BlockWeight (regionOp (n := n) (q := q) t t' α) lam φ) {c : ℝ}
    (hc : 0 ≤ c) {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : BlockBound φ c X) {A : Finset (Fin n)}
    {e : Edge n} (he : IsConflict A e) : hsN (regionCE t t' α A (gateCE t t' α e X)) ≤ lam * (c * φ A.card) := by
  have hP := regionProj_regionOp (n := n) (q := q) t t' α hq
  have hv : ∀ B : Finset (Fin n), B.Nonempty → ‖regionOp t t' α B (Rqc.vecE X)‖ ^ 2 ≤ c * φ B.card := fun B hB => by
    rw [norm_sq_regionOp]
    exact hX B hB
  rw [gateCE_eq_regionCE_pair, ← norm_sq_regionOp, ← regionOp_vecE]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact w.norm_sq_gate_le hP hc hv h1 h2
  · rw [Finset.pair_comm]
    exact w.norm_sq_gate_le hP hc hv h2 h1

/-- A list of gates keeps the bound, and improves it by the factor `lam` for every set `A` that one of its gates
crosses. -/
theorem BlockBound.chanList (hq : 2 ≤ q) (hlam1 : lam ≤ 1)
    (w : BlockWeight (regionOp (n := n) (q := q) t t' α) lam φ) {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : BlockBound φ c X) (l : List (Edge n)) :
    BlockBound φ c (StrongKDesign.chanList t t' α l X) ∧ ∀ A : Finset (Fin n), A.Nonempty → (∃ e ∈ l, IsConflict A e) →
      hsN (regionCE t t' α A (StrongKDesign.chanList t t' α l X)) ≤ lam * (c * φ A.card) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨hX, fun A _ ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
  | append_singleton l e ih =>
    rw [chanList_append, chanList_cons, chanList_nil]
    refine ⟨fun A hA => ?_, fun A hA hl => ?_⟩
    · by_cases he : IsConflict A e
      · exact (ih.1.hsN_gateCE_le hq w hc he).trans (mul_le_of_le_one_left (mul_nonneg hc (w.pos _).le) hlam1)
      · exact (hsN_regionCE_gateCE_le he _).trans (ih.1 A hA)
    · by_cases he : IsConflict A e
      · exact ih.1.hsN_gateCE_le hq w hc he
      · obtain ⟨f, hf, hfA⟩ := hl
        refine (hsN_regionCE_gateCE_le he _).trans (ih.2 A hA ⟨f, ?_, hfA⟩)
        rcases List.mem_append.1 hf with h' | h'
        · exact h'
        · exact absurd (List.mem_singleton.1 h' ▸ hfA) he

variable (t α) in
/-- The word `W` improves the bound by `m` factors `lam`, for every `X` with `E X = 0`. -/
def BlockGain (t' q : ℕ) (lam : ℝ) (φ : ℕ → ℝ) (m : ℕ) (W : List (Edge n)) : Prop :=
  ∀ (c : ℝ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ), 0 ≤ c → haarCE t t' α X = 0 → BlockBound φ c X →
    BlockBound φ (lam ^ m * c) (chanList t t' α W X)

theorem blockGain_of_isWindow (hq : 2 ≤ q) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (w : BlockWeight (regionOp (n := n) (q := q) t t' α) lam φ) {W : List (Edge n)} (hW : IsWindow W) :
    BlockGain t α t' q lam φ 1 W := by
  intro c X hc hX h A hA
  rw [pow_one, mul_assoc]
  by_cases hu : A = Finset.univ
  · rw [hu, ← haarCE_eq_regionCE_univ, haarCE_chanList, hX]
    refine (le_of_eq ?_).trans (mul_nonneg hlam (mul_nonneg hc (w.pos _).le))
    simp [hsN]
  · have hV : ¬ Absorbed A := by
      rintro (h' | h')
      · exact hA.ne_empty h'
      · exact hu h'
    exact (h.chanList hq hlam1 w hc W).2 A hA (Coins.exists_conflict_of_isWindow hW hV)

theorem BlockGain.append (hlam : 0 ≤ lam) {a b : ℕ} {V W : List (Edge n)} (hV : BlockGain t α t' q lam φ a V)
    (hW : BlockGain t α t' q lam φ b W) : BlockGain t α t' q lam φ (a + b) (V ++ W) := by
  intro c X hc hX h
  rw [chanList_append, add_comm, pow_add, mul_assoc]
  exact hW _ _ (mul_nonneg (pow_nonneg hlam a) hc) ((haarCE_chanList t t' α V X).trans hX) (hV c X hc hX h)

theorem blockGain_mirrorPow (hlam : 0 ≤ lam) {W : List (Edge n)} (h : BlockGain t α t' q lam φ 1 W)
    (h' : BlockGain t α t' q lam φ 1 W.reverse) (r : ℕ) :
    BlockGain t α t' q lam φ (2 ^ r) (mirrorPow W r) ∧ BlockGain t α t' q lam φ (2 ^ r) (mirrorPow W r).reverse := by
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

/-- Every `X` satisfies the bound with a constant that depends only on `φ` and `n`, times `‖X‖²`. -/
theorem exists_blockBound (hφ : ∀ a, 0 < φ a) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    ∃ C, 0 ≤ C ∧ BlockBound φ (C * hsN X) X := by
  have hs : ∀ a ∈ Finset.range (n + 1), 0 ≤ 1 / φ a := fun a _ => (one_div_pos.2 (hφ a)).le
  refine ⟨∑ a ∈ Finset.range (n + 1), 1 / φ a, Finset.sum_nonneg hs, fun A _ => ?_⟩
  have h1 : 1 / φ A.card ≤ ∑ a ∈ Finset.range (n + 1), 1 / φ a :=
    Finset.single_le_sum (f := fun a => 1 / φ a) hs
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))))
  rw [div_le_iff₀ (hφ _)] at h1
  refine (hsN_map_le (isCondExp_regionCE t t' α A) X).trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (hsN_nonneg X) h1

/-- **One window contracts.** If `E X = 0` and `φ` is a weight with the factor `lam`, then `‖M X‖² ≤ lam ‖X‖²` for the
average `M` of a window. -/
theorem hsN_chanList_le_of_blockWeight (hq : 2 ≤ q) (hn : 2 ≤ n) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (w : BlockWeight (regionOp (n := n) (q := q) t t' α) lam φ) {W : List (Edge n)} (hW : IsWindow W)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (chanList t t' α W X) ≤ lam * hsN X := by
  obtain ⟨C, hC, hb⟩ := exists_blockBound w.pos X
  let k : Fin n := ⟨0, by omega⟩
  obtain ⟨e, he, hek⟩ := exists_gate_of_isWindow hn hW k
  refine hsN_chanList_le_of_mirrorPow t α (C := C * φ 1) hlam W X fun r => ?_
  have h := (blockGain_mirrorPow hlam.le (blockGain_of_isWindow hq hlam.le hlam1 w hW)
    (blockGain_of_isWindow hq hlam.le hlam1 w (isWindow_reverse hW)) r).1 _ X
    (mul_nonneg hC (hsN_nonneg X)) hX hb {k} (Finset.singleton_nonempty k)
  rw [siteTw_regionCE_singleton_chanList t α _ ⟨e, mem_mirrorPow he r, hek⟩ X, Finset.card_singleton] at h
  exact h.trans (le_of_eq (by ring))

/-- For every `q ≥ 2` and every number of copies there is a weight with the factor `2q/(q² + 1)`. -/
theorem exists_blockWeight (n t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) :
    ∃ φ, BlockWeight (regionOp (n := n) (q := q) t t' α) (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) φ := by
  rcases hq.eq_or_lt with rfl | h3
  · have hB := blockBounds_regionOp_qubit (n := n) t t' α
    have w := blockWeight_of_corner_two (hB.corner_half 1 le_rfl) fun l hl => (hB.corner l hl).mono (by norm_num)
    rw [show (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1)) = 4 / 5 by norm_num]
    exact ⟨_, w⟩
  · exact ⟨_, blockWeight_of_corner hq (blockBounds_regionOp (n := n) t t' α h3).corner⟩

/-- `0 < 2q/(q² + 1) ≤ 1`. -/
theorem windowFactor_mem (hq : 2 ≤ q) :
    0 < 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ∧ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  nlinarith only [sq_nonneg ((q : ℝ) - 1)]

/-- **One window contracts by the factor `2q/(q² + 1)`.** If `E X = 0`, then `‖M X‖² ≤ 2q/(q² + 1) ‖X‖²` for the average
`M` of a window, for every number of copies. -/
theorem hsN_chanList_le_of_isWindow (hq : 2 ≤ q) (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (chanList t t' α W X) ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * hsN X := by
  obtain ⟨φ, w⟩ := exists_blockWeight n t t' α hq
  exact hsN_chanList_le_of_blockWeight hq hn (windowFactor_mem hq).1 (windowFactor_mem hq).2 w hW hX

/-- **Many windows.** Let every word of the type `P`, for example every window, bring `‖X‖²` down by the factor `lam` if
`E X = 0`. Then a word with `T` disjoint blocks of the type `P` brings it down by the factor `lam^T`. -/
theorem hsN_chanList_le_of_windows {P : List (Edge n) → Prop} {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ {B : List (Edge n)}, P B → ∀ {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ},
      haarCE t t' α X = 0 → hsN (chanList t t' α B X) ≤ lam * hsN X) {T : ℕ} :
    ∀ {l : List (Edge n)}, HasWindowsL l T P → ∀ {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ},
      haarCE t t' α X = 0 → hsN (chanList t t' α l X) ≤ lam ^ T * hsN X := by
  induction T with
  | zero =>
    intro l _ X _
    rw [pow_zero, one_mul]
    exact hsN_chanList_le_hsN α l X
  | succ T ih =>
    intro l hl X hX
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 hl
    have h1 : haarCE t t' α (chanList t t' α x X) = 0 := by rw [haarCE_chanList, hX]
    have h2 : haarCE t t' α (chanList t t' α B (chanList t t' α x X)) = 0 := by rw [haarCE_chanList, h1]
    rw [chanList_append, chanList_append]
    calc hsN (chanList t t' α y (chanList t t' α B (chanList t t' α x X)))
        ≤ lam ^ T * hsN (chanList t t' α B (chanList t t' α x X)) := ih hy h2
      _ ≤ lam ^ T * (lam * hsN X) :=
        mul_le_mul_of_nonneg_left ((hW hB h1).trans
          (mul_le_mul_of_nonneg_left (hsN_chanList_le_hsN α x X) hlam)) (pow_nonneg hlam T)
      _ = lam ^ (T + 1) * hsN X := by
        rw [pow_succ]
        ring

/-- **The gap of a word with `T` disjoint blocks of the type `P`**: `‖M X - E X‖² ≤ lam^T ‖X‖²` for every `X`. -/
theorem hsN_chanList_sub_haarCE_le_of_windows {P : List (Edge n) → Prop} {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ {B : List (Edge n)}, P B → ∀ {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ},
      haarCE t t' α X = 0 → hsN (chanList t t' α B X) ≤ lam * hsN X) {T : ℕ}
    {l : List (Edge n)} (hl : HasWindowsL l T P) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN (chanList t t' α l X - haarCE t t' α X) ≤ lam ^ T * hsN X := by
  have hE := isCondExp_haarCE (n := n) (q := q) t t' α
  have hZ : haarCE t t' α (X - haarCE t t' α X) = 0 := by rw [map_sub, hE.idem, sub_self]
  have e : chanList t t' α l X - haarCE t t' α X = chanList t t' α l (X - haarCE t t' α X) := by
    rw [map_sub, chanList_haarCE]
  rw [e]
  exact (hsN_chanList_le_of_windows hlam hW hl hZ).trans
    (mul_le_mul_of_nonneg_left (hsN_sub_map_le hE X) (pow_nonneg hlam T))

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

/-- The difference of the two averages of the statement is `M Y - E Y` for the maps `M` and `E` of the proof. -/
theorem sqNorm_moment_sub_eq {L : ℕ} (S : Fin L → Edge n) (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) :
    sqNorm (moment (circuitLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))) =
      hsN (chanList k 0 R (List.ofFn S) Y - haarCE k 0 R Y) := by
  have e : moment (circuitLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) =
      (chanList k 0 R (List.ofFn S) Y - haarCE k 0 R Y).submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) := by
    rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_circuitLaw_parRepA]
    rfl
  rw [e]
  exact hsN_submatrix_relabel _ _

/-- **The gap from the contraction of one window.** If the average `M` of every word of the type `P`, for example of
every window, satisfies `‖M Y‖² ≤ lam ‖Y‖²` for all `Y` with `E Y = 0`, then a circuit with `T` disjoint blocks of the
type `P` satisfies `‖M X - E X‖² ≤ lam^T ‖X‖²` for every `X`. -/
theorem sqNorm_moment_sub_le_of_windows {P : List (Edge n) → Prop} {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ {B : List (Edge n)}, P B → ∀ {Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ},
      haarCE k 0 R Y = 0 → hsN (chanList k 0 R B Y) ≤ lam * hsN Y) {L T : ℕ}
    {S : Fin L → Edge n} (hS : HasWindows S T P)
    (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ) :
    sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ lam ^ T * sqNorm X := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ,
      X = Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) :=
    ⟨X.submatrix (fwdEquiv n q k R).symm (fwdEquiv n q k R).symm, by
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
  rw [sqNorm_moment_sub_eq]
  refine (hsN_chanList_sub_haarCE_le_of_windows hlam hW ((hasWindows_iff S T P).1 hS) Y).trans (le_of_eq ?_)
  exact congrArg (lam ^ T * ·) (hsN_submatrix_relabel _ _).symm

end Bridge

/-- A circuit that is a window contains one window. -/
theorem hasWindows_one {n L : ℕ} {S : Fin L → Edge n} (hS : IsWindow (List.ofFn S)) : HasWindows S 1 IsWindow :=
  (hasWindows_iff S 1 IsWindow).2 (hasWindowsL_succ.2 ⟨[], List.ofFn S, [], hS, hasWindowsL_zero _ _, by simp⟩)

/-! ## The theorems -/

/-- **The gap of a product of different windows**: the proof of `WindowProductGap`. -/
theorem windowProductGap : WindowProductGap := fun _ _ k _ _ _ hq hn hS R _ _ X =>
  sqNorm_moment_sub_le_of_windows (by positivity) (fun hB _ hY => hsN_chanList_le_of_isWindow hq hn hB hY) hS X

/-- **The spectral gap of every circuit that connects all sites**: the proof of `WindowGap`, the case of one window. -/
theorem windowGap : WindowGap := by
  intro q n k L S hq hn hS R _ _ X
  have h := windowProductGap q n k L 1 S hq hn (hasWindows_one hS) R X
  rwa [pow_one] at h

end StrongKDesign

end
