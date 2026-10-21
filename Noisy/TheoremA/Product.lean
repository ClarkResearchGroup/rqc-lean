import Noisy.TheoremA.Hierarchy
import RqcLean.Analysis.Gronwall
import Mathlib.Data.Finset.Sym

/-!
# Noisy/TheoremA/Product: product moments and the linear operator `𝓛` (`moment_theorem.tex` §5, "Partitions and the
product hierarchy"; Lemma 9(4); the Euler defect in the proof of Proposition 11)

* `PW W`: the finite set of multisets `κ` of naturals `≥ 2` with `|κ| = ∑ κ ≤ W` (including `∅ = 0`), `mem_PW`;
  `PWp W = PW W \ {∅}`.
* `prodMom m κ = π_κ(m) = ∏_{k ∈ κ} m_k` (definitionally `mtProd κ X` for `m = (mt · X)`).
* `dprod a f κ = ∑_i f(k_i) ∏_{l ≠ i} a(k_l)` (multiset form, `dprod_cons`).
* **Product expansion.** `prod_expand_le` (per-factor form, used for Lemma 7):
  `|∏(aᵢ+bᵢ) − ∏aᵢ − ∑ᵢ bᵢ∏_{l≠i}a_l| ≤ r ∑ᵢ (bᵢ²/Mᵢ) ∏_{l≠i} M_l` whenever `|aᵢ| + |bᵢ| ≤ Mᵢ`, `Mᵢ > 0`;
  `prod_expand_unif`: `… ≤ C(r,2) B² (A+B)^{r−2}` for `|aᵢ| ≤ A`, `|bᵢ| ≤ B`; `prod_expand_finset` (Finset families).
* The operator `𝓛 = v 𝓛_A + γ 𝓛_B` (eq:Lop) as a multiset of (coefficient, target) pairs `terms v γ κ`:
  `Lop v γ π κ = ∑ c · π(target)`, readable form `Lop_eq`; its matrix `Lmat v γ κ λ`; `Lop_eq_sum`, `Lop_eq_sum_PWp`;
  linearity `Lop_add`, `Lop_sub`, `Lop_smul`.
* **Algebraic identity** `alg_id` (eq:alg-id): `(𝓛 π(m))_κ = ∑ᵢ ∏_{l≠i} m_{k_l} (v 𝖠_{kᵢ}(m) + γ 𝖡_{kᵢ}(m))` for
  every sequence with `m 1 = 1` (`m 0` never enters, since all parts are `≥ 2`).
* **Triangularity** with `rk W κ = (W+1)|κ| − ℓ(κ)`: `Lmat_diag` (`= −γ|κ|`), `Lmat_tri`, `Lmat_offrow_le`
  (off-diagonal row sums `≤ W²(v+γ)`), `abs_Lmat_le` (all entries `≤ W²(v+γ)`).
* **Gronwall interface** `prod_gronwall_b`, `prod_gronwall_a`: `Rqc.tri_gronwall_linear_unif`/`Rqc.tri_gronwall_linear_fin` for
  `X(t+1) = X(t) + 𝓛X(t) + r(t)` on `PWp W` with `X_∅ = 0`.
* **Euler scheme of the product system** `eul_prod_step`, `abs_eulErr_le`: `q(t) = π(eul v γ t)` satisfies
  `q(t+1) = (I + 𝓛) q(t) + e′(t)`, `|e′_κ(t)| ≤ (v+γ)² · eulErrC W M` whenever `eul v γ t W ≤ M`
  (bounds via the monotonicity of Lemma 9(1); no log-convexity of the hierarchy is used).
-/

open Finset

noncomputable section

namespace NoisyA

/-! ## The index set `PW W` -/

/-- multisets of parts `≥ 2` with sum `≤ W` -/
def PW (W : ℕ) : Finset (Multiset ℕ) :=
  ((range (W + 1)).biUnion fun n => ((Icc 2 W).sym n).image fun s : Sym ℕ n => (s : Multiset ℕ)).filter
    fun κ => κ.sum ≤ W

theorem two_mul_card_le_sum {κ : Multiset ℕ} (h : ∀ x ∈ κ, 2 ≤ x) : 2 * Multiset.card κ ≤ κ.sum := by
  have := Multiset.card_nsmul_le_sum h
  simpa [smul_eq_mul, mul_comm] using this

theorem mem_PW {W : ℕ} {κ : Multiset ℕ} : κ ∈ PW W ↔ (∀ x ∈ κ, 2 ≤ x) ∧ κ.sum ≤ W := by
  constructor
  · intro h
    simp only [PW, mem_filter, mem_biUnion, mem_range, mem_image] at h
    obtain ⟨⟨n, _, s, hs, rfl⟩, hsum⟩ := h
    refine ⟨fun x hx => ?_, hsum⟩
    exact (mem_Icc.mp ((mem_sym_iff.mp hs) x (Sym.mem_coe.mp hx))).1
  · rintro ⟨h2, hs⟩
    have hc := two_mul_card_le_sum h2
    simp only [PW, mem_filter, mem_biUnion, mem_range, mem_image]
    refine ⟨⟨Multiset.card κ, by omega, (⟨κ, rfl⟩ : Sym ℕ (Multiset.card κ)), ?_, rfl⟩, hs⟩
    exact mem_sym_iff.mpr fun x hx =>
      mem_Icc.mpr ⟨h2 x hx, (Multiset.le_sum_of_mem (Sym.mem_coe.mpr hx)).trans hs⟩

theorem zero_mem_PW (W : ℕ) : (0 : Multiset ℕ) ∈ PW W := mem_PW.mpr ⟨by simp, by simp⟩

/-- the nonempty elements of `PW W` (the index set of the Gronwall argument; `X_∅ = 0` there) -/
def PWp (W : ℕ) : Finset (Multiset ℕ) := (PW W).erase 0

theorem mem_PWp {W : ℕ} {κ : Multiset ℕ} : κ ∈ PWp W ↔ κ ≠ 0 ∧ κ ∈ PW W := mem_erase

theorem PWp_subset (W : ℕ) : PWp W ⊆ PW W := erase_subset _ _

theorem two_le_sum_of_mem_PWp {W : ℕ} {κ : Multiset ℕ} (h : κ ∈ PWp W) : 2 ≤ κ.sum := by
  obtain ⟨hne, h⟩ := mem_PWp.mp h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ((mem_PW.mp h).1 x hx).trans (Multiset.le_sum_of_mem hx)

/-! ## Product moments and the multiset product rule -/

/-- `π_κ(m) = ∏_{k ∈ κ} m_k` -/
def prodMom (m : ℕ → ℝ) (κ : Multiset ℕ) : ℝ := (κ.map m).prod

@[simp] theorem prodMom_zero (m : ℕ → ℝ) : prodMom m 0 = 1 := by simp [prodMom]

theorem prodMom_cons (m : ℕ → ℝ) (k : ℕ) (κ : Multiset ℕ) : prodMom m (k ::ₘ κ) = m k * prodMom m κ := by
  simp [prodMom]

/-- `∑_i f(k_i) ∏_{l ≠ i} a(k_l)` over the elements of a multiset (with multiplicity) -/
def dprod {α : Type*} [DecidableEq α] (a f : α → ℝ) (s : Multiset α) : ℝ :=
  (s.map fun k => f k * ((s.erase k).map a).prod).sum

section dprod

variable {α : Type*} [DecidableEq α]

@[simp] theorem dprod_zero (a f : α → ℝ) : dprod a f 0 = 0 := by simp [dprod]

theorem dprod_cons (a f : α → ℝ) (j : α) (s : Multiset α) :
    dprod a f (j ::ₘ s) = f j * (s.map a).prod + a j * dprod a f s := by
  unfold dprod
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun k hk => ?_)
  rw [Multiset.erase_cons_tail_of_mem hk, Multiset.map_cons, Multiset.prod_cons]
  ring

theorem dprod_nonneg {a f : α → ℝ} {s : Multiset α} (ha : ∀ k ∈ s, 0 ≤ a k) (hf : ∀ k ∈ s, 0 ≤ f k) :
    0 ≤ dprod a f s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [dprod_cons]
    have hs : ∀ k ∈ s, 0 ≤ a k := fun k hk => ha k (Multiset.mem_cons_of_mem hk)
    have hp : 0 ≤ (s.map a).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx; exact hs k hk
    have := ih hs fun k hk => hf k (Multiset.mem_cons_of_mem hk)
    have h1 := hf j (Multiset.mem_cons_self j s)
    have h2 := ha j (Multiset.mem_cons_self j s)
    positivity

/-- `dprod` for a Finset family: `∑_{i ∈ s} f i ∏_{l ∈ s \ {i}} a l` -/
theorem dprod_finset {ι : Type*} [DecidableEq ι] (a f : ι → ℝ) (s : Finset ι) :
    dprod a f s.val = ∑ i ∈ s, f i * ∏ l ∈ s.erase i, a l := by
  unfold dprod
  rw [Finset.sum_eq_multiset_sum]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  rw [Finset.prod_eq_multiset_prod, Finset.erase_val]

end dprod

/-! ## The product expansion -/

section expand

variable {α : Type*} [DecidableEq α]

/-- AM–GM step: `c · ∑ᵢ |bᵢ| ∏_{l≠i} M_l ≤ (r/2)(c²/μ) ∏ M + (μ/2) ∑ᵢ (bᵢ²/Mᵢ) ∏_{l≠i} M_l` -/
theorem mul_dprod_abs_le (s : Multiset α) (b M : α → ℝ) (hM0 : ∀ k ∈ s, 0 < M k) {c μ : ℝ} (hμ : 0 < μ) :
    c * dprod M (fun k => |b k|) s ≤ Multiset.card s / 2 * (c ^ 2 / μ) * (s.map M).prod
      + μ / 2 * dprod M (fun k => b k ^ 2 / M k) s := by
  have hcard : ((s.map fun k => M k * ((s.erase k).map M).prod).sum) = Multiset.card s * (s.map M).prod := by
    rw [Multiset.map_congr rfl (g := fun _ => (s.map M).prod) fun k hk => by
      rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hk]]
    simp
  unfold dprod
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
  have key : ∀ k ∈ s, c * (|b k| * ((s.erase k).map M).prod)
      ≤ (c ^ 2 / μ) / 2 * (M k * ((s.erase k).map M).prod)
        + μ / 2 * (b k ^ 2 / M k * ((s.erase k).map M).prod) := by
    intro k hk
    have hMk := hM0 k hk
    have hP : 0 ≤ ((s.erase k).map M).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx
      exact (hM0 l (Multiset.mem_of_mem_erase hl)).le
    have amgm : c * |b k| ≤ (c ^ 2 / μ) / 2 * M k + μ / 2 * (b k ^ 2 / M k) := by
      have e : (c ^ 2 / μ) / 2 * M k + μ / 2 * (b k ^ 2 / M k) - c * |b k|
          = (c * M k - μ * |b k|) ^ 2 / (2 * μ * M k) := by
        rw [← sq_abs (b k)]; field_simp; ring
      have : 0 ≤ (c * M k - μ * |b k|) ^ 2 / (2 * μ * M k) := by positivity
      linarith
    calc c * (|b k| * ((s.erase k).map M).prod) = (c * |b k|) * ((s.erase k).map M).prod := by ring
      _ ≤ ((c ^ 2 / μ) / 2 * M k + μ / 2 * (b k ^ 2 / M k)) * ((s.erase k).map M).prod :=
          mul_le_mul_of_nonneg_right amgm hP
      _ = _ := by ring
  calc (s.map fun k => c * (|b k| * ((s.erase k).map M).prod)).sum
      ≤ (s.map fun k => (c ^ 2 / μ) / 2 * (M k * ((s.erase k).map M).prod)
          + μ / 2 * (b k ^ 2 / M k * ((s.erase k).map M).prod)).sum := Multiset.sum_map_le_sum_map _ _ key
    _ = _ := by
        rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, hcard]
        ring

/-- **Product expansion, per-factor form.** If `|a k| + |b k| ≤ M k` and `M k > 0` on `s`, then
`|∏(a+b) − ∏a − ∑ᵢ bᵢ∏_{l≠i}a_l| ≤ r ∑ᵢ (bᵢ²/Mᵢ) ∏_{l≠i} M_l` (`r = card s`). -/
theorem prod_expand_le (s : Multiset α) (a b M : α → ℝ) (hM : ∀ k ∈ s, |a k| + |b k| ≤ M k)
    (hM0 : ∀ k ∈ s, 0 < M k) :
    |(s.map fun k => a k + b k).prod - (s.map a).prod - dprod a b s|
      ≤ Multiset.card s * dprod M (fun k => b k ^ 2 / M k) s := by
  -- strengthened statement: bounds on `∏(a+b)`, `∏(a+b) − ∏a` and the remainder
  suffices H : |(s.map fun k => a k + b k).prod| ≤ (s.map M).prod ∧
      |(s.map fun k => a k + b k).prod - (s.map a).prod| ≤ dprod M (fun k => |b k|) s ∧
      |(s.map fun k => a k + b k).prod - (s.map a).prod - dprod a b s|
        ≤ Multiset.card s * dprod M (fun k => b k ^ 2 / M k) s from H.2.2
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    have hMs : ∀ k ∈ s, |a k| + |b k| ≤ M k := fun k hk => hM k (Multiset.mem_cons_of_mem hk)
    have hM0s : ∀ k ∈ s, 0 < M k := fun k hk => hM0 k (Multiset.mem_cons_of_mem hk)
    obtain ⟨hP, hF, hE⟩ := ih hMs hM0s
    have hj := hM j (Multiset.mem_cons_self j s)
    have hj0 := hM0 j (Multiset.mem_cons_self j s)
    have hHs : 0 ≤ (s.map M).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx; exact (hM0s l hl).le
    have hG : 0 ≤ dprod M (fun k => b k ^ 2 / M k) s :=
      dprod_nonneg (fun k hk => (hM0s k hk).le) fun k hk => div_nonneg (sq_nonneg _) (hM0s k hk).le
    have hFb : 0 ≤ dprod M (fun k => |b k|) s :=
      dprod_nonneg (fun k hk => (hM0s k hk).le) fun k _ => abs_nonneg _
    simp only [Multiset.map_cons, Multiset.prod_cons, dprod_cons, Multiset.card_cons]
    set P := (s.map fun k => a k + b k).prod
    set P0 := (s.map a).prod
    set D := dprod a b s
    set H := (s.map M).prod
    set G := dprod M (fun k => b k ^ 2 / M k) s
    set F := dprod M (fun k => |b k|) s
    have haj : |a j| ≤ M j := by linarith [abs_nonneg (b j)]
    have hbj : |b j| ≤ M j := by linarith [abs_nonneg (a j)]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul (abs_add_le _ _ |>.trans hj) hP (abs_nonneg _) hj0.le
    · have e : (a j + b j) * P - a j * P0 = a j * (P - P0) + b j * P := by ring
      rw [e]
      calc |a j * (P - P0) + b j * P| ≤ |a j| * |P - P0| + |b j| * |P| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M j * F + |b j| * H := by
            gcongr
        _ = |b j| * H + M j * F := by ring
    · have e : (a j + b j) * P - a j * P0 - (b j * P0 + a j * D) = a j * (P - P0 - D) + b j * (P - P0) := by ring
      rw [e]
      have amgm := mul_dprod_abs_le s b M hM0s (c := |b j|) hj0
      have hcs : (0 : ℝ) ≤ Multiset.card s := Nat.cast_nonneg _
      have hbH : 0 ≤ b j ^ 2 / M j * H := mul_nonneg (div_nonneg (sq_nonneg _) hj0.le) hHs
      have hsq : |b j| ^ 2 = b j ^ 2 := sq_abs _
      rw [hsq] at amgm
      calc |a j * (P - P0 - D) + b j * (P - P0)| ≤ |a j| * |P - P0 - D| + |b j| * |P - P0| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M j * (Multiset.card s * G) + |b j| * F := by
            gcongr
        _ ≤ M j * (Multiset.card s * G) + (Multiset.card s / 2 * (b j ^ 2 / M j) * H + M j / 2 * G) := by
            linarith
        _ ≤ ((Multiset.card s : ℕ) + 1 : ℕ) * (b j ^ 2 / M j * H + M j * G) := by
            push_cast
            nlinarith [mul_nonneg hj0.le hG]

/-- **Product expansion, uniform form** (`moment_theorem.tex`, proof of Lemma 7 and of Prop. 11):
`|∏(aᵢ+bᵢ) − ∏aᵢ − ∑ᵢ bᵢ∏_{l≠i}a_l| ≤ C(r,2) B² (A+B)^{r−2}` for `|aᵢ| ≤ A`, `|bᵢ| ≤ B`. -/
theorem prod_expand_unif (s : Multiset α) (a b : α → ℝ) {A B : ℝ} (hA : ∀ k ∈ s, |a k| ≤ A)
    (hB : ∀ k ∈ s, |b k| ≤ B) :
    |(s.map fun k => a k + b k).prod - (s.map a).prod - dprod a b s|
      ≤ (Multiset.card s).choose 2 * B ^ 2 * (A + B) ^ (Multiset.card s - 2) := by
  suffices H : |(s.map fun k => a k + b k).prod| ≤ (A + B) ^ Multiset.card s ∧
      |(s.map fun k => a k + b k).prod - (s.map a).prod|
        ≤ Multiset.card s * B * (A + B) ^ (Multiset.card s - 1) ∧
      |(s.map fun k => a k + b k).prod - (s.map a).prod - dprod a b s|
        ≤ (Multiset.card s).choose 2 * B ^ 2 * (A + B) ^ (Multiset.card s - 2) from H.2.2
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    obtain ⟨hP, hF, hE⟩ := ih (fun k hk => hA k (Multiset.mem_cons_of_mem hk))
      (fun k hk => hB k (Multiset.mem_cons_of_mem hk))
    have haj := hA j (Multiset.mem_cons_self j s)
    have hbj := hB j (Multiset.mem_cons_self j s)
    have hA0 : 0 ≤ A := (abs_nonneg _).trans haj
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hbj
    simp only [Multiset.map_cons, Multiset.prod_cons, dprod_cons, Multiset.card_cons]
    set r := Multiset.card s
    set P := (s.map fun k => a k + b k).prod
    set P0 := (s.map a).prod
    set D := dprod a b s
    have hAB : 0 ≤ A + B := by linarith
    -- exponent bookkeeping
    have hpow1 : (r : ℝ) * (A * (A + B) ^ (r - 1)) ≤ r * (A + B) ^ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · simp [h]
      · obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        rw [hq, Nat.add_sub_cancel, pow_succ]
        have : A * (A + B) ^ q ≤ (A + B) ^ q * (A + B) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hAB q)
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have hpow2 : ((r.choose 2 : ℕ) : ℝ) * (A * (A + B) ^ (r - 2)) ≤ (r.choose 2 : ℕ) * (A + B) ^ (r + 1 - 2) := by
      rcases Nat.lt_or_ge r 2 with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp
      · obtain ⟨q, hq⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
        rw [hq, show q + 2 + 1 - 2 = q + 1 by omega, Nat.add_sub_cancel, pow_succ]
        have : A * (A + B) ^ q ≤ (A + B) ^ q * (A + B) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hAB q)
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, pow_succ, mul_comm]
      exact mul_le_mul hP ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (pow_nonneg hAB _)
    · have e : (a j + b j) * P - a j * P0 = a j * (P - P0) + b j * P := by ring
      rw [e, Nat.add_sub_cancel]
      calc |a j * (P - P0) + b j * P| ≤ |a j| * |P - P0| + |b j| * |P| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ A * (r * B * (A + B) ^ (r - 1)) + B * (A + B) ^ r := by gcongr
        _ = B * ((r : ℝ) * (A * (A + B) ^ (r - 1))) + B * (A + B) ^ r := by ring
        _ ≤ B * (r * (A + B) ^ r) + B * (A + B) ^ r := by gcongr
        _ = ((r + 1 : ℕ) : ℝ) * B * (A + B) ^ r := by push_cast; ring
    · have e : (a j + b j) * P - a j * P0 - (b j * P0 + a j * D) = a j * (P - P0 - D) + b j * (P - P0) := by ring
      rw [e]
      have hch : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      have hr1 : r + 1 - 2 = r - 1 := by omega
      calc |a j * (P - P0 - D) + b j * (P - P0)| ≤ |a j| * |P - P0 - D| + |b j| * |P - P0| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ A * ((r.choose 2 : ℕ) * B ^ 2 * (A + B) ^ (r - 2)) + B * (r * B * (A + B) ^ (r - 1)) := by
            gcongr
        _ = B ^ 2 * (((r.choose 2 : ℕ) : ℝ) * (A * (A + B) ^ (r - 2))) + B ^ 2 * (r * (A + B) ^ (r - 1)) := by
            ring
        _ ≤ B ^ 2 * ((r.choose 2 : ℕ) * (A + B) ^ (r + 1 - 2)) + B ^ 2 * (r * (A + B) ^ (r - 1)) := by
            gcongr
        _ = (((r + 1).choose 2 : ℕ) : ℝ) * B ^ 2 * (A + B) ^ (r + 1 - 2) := by
            rw [hch, hr1]; push_cast; ring

/-- the uniform product expansion for a Finset family (`Finset.prod_add` form) -/
theorem prod_expand_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) {A B : ℝ}
    (hA : ∀ i ∈ s, |a i| ≤ A) (hB : ∀ i ∈ s, |b i| ≤ B) :
    |∏ i ∈ s, (a i + b i) - ∏ i ∈ s, a i - ∑ i ∈ s, b i * ∏ l ∈ s.erase i, a l|
      ≤ s.card.choose 2 * B ^ 2 * (A + B) ^ (s.card - 2) := by
  have := prod_expand_unif s.val a b hA hB
  rwa [dprod_finset] at this

end expand

/-! ## The operator `𝓛` -/

/-- delete the parts `< 2` (in the application only parts equal to `1` occur) -/
def norm2 (μ : Multiset ℕ) : Multiset ℕ := μ.filter (2 ≤ ·)

/-- target of the `𝓛_A` term splitting the part `k` into `(i+1, k−1−i)` -/
def tA (κ : Multiset ℕ) (k i : ℕ) : Multiset ℕ := norm2 ((i + 1) ::ₘ (k - 1 - i) ::ₘ κ.erase k)

/-- target of the `𝓛_B` term replacing the part `k` by `k − 1` -/
def tB (κ : Multiset ℕ) (k : ℕ) : Multiset ℕ := norm2 ((k - 1) ::ₘ κ.erase k)

/-- the diagonal (coefficient, target) pairs `(−γ k_i, κ)` of the row `κ` -/
def diagTerms (γ : ℝ) (κ : Multiset ℕ) : Multiset (ℝ × Multiset ℕ) := κ.map fun k : ℕ => (-(γ * k), κ)

/-- the off-diagonal (coefficient, target) pairs of the row `κ`:
`(γ k_i, tB κ k_i)` and `(v k_i/2, tA κ k_i i)` for `i < k_i − 1` -/
def offTerms (v γ : ℝ) (κ : Multiset ℕ) : Multiset (ℝ × Multiset ℕ) :=
  κ.bind fun k => (γ * k, tB κ k) ::ₘ (range (k - 1)).val.map fun i => (v * ((k : ℝ) / 2), tA κ k i)

def terms (v γ : ℝ) (κ : Multiset ℕ) : Multiset (ℝ × Multiset ℕ) := diagTerms γ κ + offTerms v γ κ

/-- the operator `𝓛 = v 𝓛_A + γ 𝓛_B` of (eq:Lop), acting on `π : Multiset ℕ → ℝ` -/
def Lop (v γ : ℝ) (π : Multiset ℕ → ℝ) (κ : Multiset ℕ) : ℝ := ((terms v γ κ).map fun p => p.1 * π p.2).sum

/-- the matrix entries `c_{κλ}` of `𝓛` -/
def Lmat (v γ : ℝ) (κ l : Multiset ℕ) : ℝ := ((terms v γ κ).map fun p => if p.2 = l then p.1 else 0).sum

/-- (eq:Lop) in the form of the tex:
`(𝓛π)_κ = ∑_{k ∈ κ} [v (k/2) ∑_{j=1}^{k−1} π_{κ∖k ∪ {j, k−j}} − γ k (π_κ − π_{κ∖k ∪ {k−1}})]` -/
theorem Lop_eq (v γ : ℝ) (π : Multiset ℕ → ℝ) (κ : Multiset ℕ) :
    Lop v γ π κ = (κ.map fun k : ℕ => v * ((k : ℝ) / 2 * ∑ i ∈ range (k - 1), π (tA κ k i))
      - γ * k * (π κ - π (tB κ k))).sum := by
  unfold Lop terms diagTerms offTerms
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
    ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun k _ => ?_)
  simp only [Function.comp, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rw [Multiset.sum_map_mul_left]
  ring

/-- `𝓛π` is linear in `π` -/
theorem Lop_add (v γ : ℝ) (π π' : Multiset ℕ → ℝ) (κ : Multiset ℕ) :
    Lop v γ (π + π') κ = Lop v γ π κ + Lop v γ π' κ := by
  unfold Lop; rw [← Multiset.sum_map_add]; simp only [Pi.add_apply, mul_add]

theorem Lop_sub (v γ : ℝ) (π π' : Multiset ℕ → ℝ) (κ : Multiset ℕ) :
    Lop v γ (π - π') κ = Lop v γ π κ - Lop v γ π' κ := by
  unfold Lop; rw [← Multiset.sum_map_sub]; simp only [Pi.sub_apply, mul_sub]

theorem Lop_smul (v γ c : ℝ) (π : Multiset ℕ → ℝ) (κ : Multiset ℕ) :
    Lop v γ (c • π) κ = c * Lop v γ π κ := by
  unfold Lop; rw [← Multiset.sum_map_mul_left]; simp only [Pi.smul_apply, smul_eq_mul]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by ring)

/-- swap a multiset sum and a Finset sum -/
theorem msum_fsum {β δ : Type*} (T : Multiset β) (S : Finset δ) (f : β → δ → ℝ) :
    (T.map fun p => ∑ l ∈ S, f p l).sum = ∑ l ∈ S, (T.map fun p => f p l).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [ih, Finset.sum_add_distrib]

/-- matrix form of `𝓛`: if every target of the row `κ` lies in `S`, then `(𝓛π)_κ = ∑_{λ ∈ S} c_{κλ} π_λ` -/
theorem Lop_eq_sum (v γ : ℝ) (π : Multiset ℕ → ℝ) {κ : Multiset ℕ} (S : Finset (Multiset ℕ))
    (hS : ∀ p ∈ terms v γ κ, p.2 ∈ S) : Lop v γ π κ = ∑ l ∈ S, Lmat v γ κ l * π l := by
  unfold Lmat
  simp_rw [← Multiset.sum_map_mul_right]
  rw [← msum_fsum]
  unfold Lop
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (s := S) (a := p.2) (b := fun l => p.1 * π l)]
  simp [hS p hp]

/-! ## The algebraic identity (eq:alg-id) -/

theorem prodMom_norm2 {m : ℕ → ℝ} (hm : m 1 = 1) {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 1 ≤ x) :
    prodMom m (norm2 μ) = prodMom m μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [norm2]
  | cons a μ ih =>
    have ih' := ih fun x hx => hμ x (Multiset.mem_cons_of_mem hx)
    unfold norm2 at ih' ⊢
    by_cases h : 2 ≤ a
    · rw [Multiset.filter_cons_of_pos _ h, prodMom_cons, prodMom_cons, ih']
    · rw [Multiset.filter_cons_of_neg _ h, ih', prodMom_cons]
      have : a = 1 := by have := hμ a (Multiset.mem_cons_self a μ); omega
      rw [this, hm, one_mul]

theorem prodMom_erase (m : ℕ → ℝ) {κ : Multiset ℕ} {k : ℕ} (hk : k ∈ κ) :
    prodMom m κ = m k * prodMom m (κ.erase k) := by
  rw [← prodMom_cons, Multiset.cons_erase hk]

/-- **Algebraic identity** (eq:alg-id): for every sequence `m` with `m 1 = 1` and every `κ` with parts `≥ 2`,
`(𝓛 π(m))_κ = ∑ᵢ ∏_{l≠i} m_{k_l} (v 𝖠_{kᵢ}(m) + γ 𝖡_{kᵢ}(m))`. -/
theorem alg_id (v γ : ℝ) {m : ℕ → ℝ} (hm : m 1 = 1) {κ : Multiset ℕ} (hκ : ∀ x ∈ κ, 2 ≤ x) :
    Lop v γ (prodMom m) κ = dprod m (fun k => v * hA m k + γ * hB m k) κ := by
  rw [Lop_eq]
  unfold dprod
  refine congrArg _ (Multiset.map_congr rfl fun k hk => ?_)
  have hk2 := hκ k hk
  have hrest : ∀ x ∈ κ.erase k, 1 ≤ x := fun x hx => by
    have := hκ x (Multiset.mem_of_mem_erase hx); omega
  have htA : ∀ i ∈ range (k - 1), prodMom m (tA κ k i)
      = m (i + 1) * m (k - 1 - i) * prodMom m (κ.erase k) := by
    intro i hi
    rw [mem_range] at hi
    unfold tA
    rw [prodMom_norm2 hm, prodMom_cons, prodMom_cons, mul_assoc]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    exact hrest x hx
  have htB : prodMom m (tB κ k) = m (k - 1) * prodMom m (κ.erase k) := by
    unfold tB
    rw [prodMom_norm2 hm, prodMom_cons]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    exact hrest x hx
  rw [sum_congr rfl htA, htB, prodMom_erase m hk, ← sum_mul]
  unfold hA hB
  simp only [prodMom]
  ring

/-! ## Triangularity -/

theorem two_le_of_mem_norm2 {μ : Multiset ℕ} {x : ℕ} (h : x ∈ norm2 μ) : 2 ≤ x := (Multiset.mem_filter.mp h).2

/-- deleting the parts `< 2` of a multiset with parts `≥ 1` either changes nothing or lowers the degree -/
theorem norm2_cases (μ : Multiset ℕ) (hμ : ∀ x ∈ μ, 1 ≤ x) : norm2 μ = μ ∨ (norm2 μ).sum < μ.sum := by
  induction μ using Multiset.induction_on with
  | empty => left; simp [norm2]
  | cons a μ ih =>
    have ih' := ih fun x hx => hμ x (Multiset.mem_cons_of_mem hx)
    have ha := hμ a (Multiset.mem_cons_self a μ)
    by_cases h : 2 ≤ a
    · rw [show norm2 (a ::ₘ μ) = a ::ₘ norm2 μ from Multiset.filter_cons_of_pos _ h]
      rcases ih' with e | e
      · left; rw [e]
      · right; simp only [Multiset.sum_cons]; omega
    · rw [show norm2 (a ::ₘ μ) = norm2 μ from Multiset.filter_cons_of_neg _ h]
      right
      simp only [Multiset.sum_cons]
      rcases ih' with e | e
      · rw [e]; omega
      · omega

theorem sum_norm2_le (μ : Multiset ℕ) (hμ : ∀ x ∈ μ, 1 ≤ x) : (norm2 μ).sum ≤ μ.sum := by
  rcases norm2_cases μ hμ with e | e
  · rw [e]
  · exact e.le

/-- `λ ≺ κ`: lower degree, or equal degree and more parts -/
def Lower (l κ : Multiset ℕ) : Prop :=
  l.sum < κ.sum ∨ (l.sum = κ.sum ∧ Multiset.card κ < Multiset.card l)

theorem Lower.ne {l κ : Multiset ℕ} (h : Lower l κ) : l ≠ κ := by
  rintro rfl; rcases h with h | ⟨_, h⟩ <;> omega

/-- every off-diagonal target is `≺ κ`, has parts `≥ 2` and degree `≤ |κ|` -/
theorem offTerms_spec (v γ : ℝ) {κ : Multiset ℕ} (hκ : ∀ x ∈ κ, 2 ≤ x) :
    ∀ p ∈ offTerms v γ κ, Lower p.2 κ ∧ (∀ x ∈ p.2, 2 ≤ x) ∧ p.2.sum ≤ κ.sum := by
  intro p hp
  unfold offTerms at hp
  obtain ⟨k, hk, hp⟩ := Multiset.mem_bind.mp hp
  have hk2 := hκ k hk
  have hsum : k + (κ.erase k).sum = κ.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hk]
  have hcard : Multiset.card (κ.erase k) + 1 = Multiset.card κ := by
    rw [← Multiset.card_cons, Multiset.cons_erase hk]
  have hrest : ∀ x ∈ κ.erase k, 1 ≤ x := fun x hx => by
    have := hκ x (Multiset.mem_of_mem_erase hx); omega
  rcases Multiset.mem_cons.mp hp with rfl | hp
  · -- the `𝓛_B` target
    have hμ : ∀ x ∈ (k - 1) ::ₘ κ.erase k, 1 ≤ x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hrest x hx
    have h1 := sum_norm2_le _ hμ
    simp only [Multiset.sum_cons] at h1
    refine ⟨Or.inl ?_, fun x hx => two_le_of_mem_norm2 hx, ?_⟩ <;> simp only [tB] <;> omega
  · -- the `𝓛_A` targets
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp
    have hi' : i < k - 1 := Finset.mem_range.mp (Finset.mem_def.mpr hi)
    have hμ : ∀ x ∈ (i + 1) ::ₘ (k - 1 - i) ::ₘ κ.erase k, 1 ≤ x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      exact hrest x hx
    have hμs : ((i + 1) ::ₘ (k - 1 - i) ::ₘ κ.erase k).sum = κ.sum := by
      simp only [Multiset.sum_cons]; omega
    have hμc : Multiset.card ((i + 1) ::ₘ (k - 1 - i) ::ₘ κ.erase k) = Multiset.card κ + 1 := by
      simp only [Multiset.card_cons]; omega
    refine ⟨?_, fun x hx => two_le_of_mem_norm2 hx, ?_⟩
    · simp only [tA]
      rcases norm2_cases _ hμ with e | e
      · right; rw [e, hμs, hμc]; omega
      · left; omega
    · simp only [tA]; have := sum_norm2_le _ hμ; omega

/-- the rank `rk κ = (W+1)|κ| − ℓ(κ)` (a linear extension of `≺` on `PW W`) -/
def rk (W : ℕ) (κ : Multiset ℕ) : ℕ := (W + 1) * κ.sum - Multiset.card κ

theorem rk_lt_of_lower {W : ℕ} {l κ : Multiset ℕ} (hl : Multiset.card l ≤ l.sum) (hκ : Multiset.card κ ≤ W)
    (h : Lower l κ) : rk W l < rk W κ := by
  unfold rk
  rcases h with h | ⟨h1, h2⟩
  · have h3 : (W + 1) * l.sum + (W + 1) ≤ (W + 1) * κ.sum := by
      have := Nat.mul_le_mul_left (W + 1) (Nat.succ_le_of_lt h)
      rwa [Nat.mul_succ] at this
    have h4 : (W + 1) * l.sum - Multiset.card l ≤ (W + 1) * l.sum := Nat.sub_le _ _
    omega
  · rw [h1]
    have h3 : κ.sum ≤ (W + 1) * κ.sum := Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
    omega

theorem Lmat_eq_off (v γ : ℝ) {κ l : Multiset ℕ} (hl : l ≠ κ) :
    Lmat v γ κ l = ((offTerms v γ κ).map fun p => if p.2 = l then p.1 else 0).sum := by
  unfold Lmat terms diagTerms
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  simp [Function.comp, Ne.symm hl]

/-- **diagonal entry** `c_{κκ} = −γ|κ|` -/
theorem Lmat_diag (v γ : ℝ) {κ : Multiset ℕ} (hκ : ∀ x ∈ κ, 2 ≤ x) : Lmat v γ κ κ = -(γ * κ.sum) := by
  unfold Lmat terms diagTerms
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  have hoff : ((offTerms v γ κ).map fun p => if p.2 = κ then p.1 else 0).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    simp [(offTerms_spec v γ hκ p hp).1.ne]
  rw [hoff, add_zero]
  simp only [Function.comp, ite_true, Nat.cast_multiset_sum, Multiset.sum_map_neg, Multiset.sum_map_mul_left]

theorem Lmat_ne_zero (v γ : ℝ) {κ l : Multiset ℕ} (hl : l ≠ κ) (h : Lmat v γ κ l ≠ 0) :
    ∃ p ∈ offTerms v γ κ, p.2 = l := by
  by_contra hc
  push Not at hc
  apply h
  rw [Lmat_eq_off v γ hl]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  simp [hc p hp]

/-- **lower triangularity**: every nonzero off-diagonal entry lowers the rank -/
theorem Lmat_tri (v γ : ℝ) {W : ℕ} {κ l : Multiset ℕ} (hκ : κ ∈ PW W) (hl : l ≠ κ) (h : Lmat v γ κ l ≠ 0) :
    rk W l < rk W κ := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  obtain ⟨p, hp, rfl⟩ := Lmat_ne_zero v γ hl h
  obtain ⟨hlow, h2, _⟩ := offTerms_spec v γ hκ2 p hp
  have := two_mul_card_le_sum h2
  have := two_mul_card_le_sum hκ2
  exact rk_lt_of_lower (by omega) (by omega) hlow

theorem abs_Lmat_le_off (v γ : ℝ) {κ l : Multiset ℕ} (hl : l ≠ κ) :
    |Lmat v γ κ l| ≤ ((offTerms v γ κ).map fun p => if p.2 = l then |p.1| else 0).sum := by
  rw [Lmat_eq_off v γ hl]
  refine Multiset.abs_sum_le_sum_abs.trans (le_of_eq ?_)
  rw [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  simp only [Function.comp]
  split_ifs <;> simp

theorem offTerms_abs_sum (v γ : ℝ) (hv : 0 ≤ v) (hγ : 0 ≤ γ) (κ : Multiset ℕ) :
    ((offTerms v γ κ).map fun p => |p.1|).sum
      = (κ.map fun k : ℕ => γ * k + ((k - 1 : ℕ) : ℝ) * (v * ((k : ℝ) / 2))).sum := by
  unfold offTerms
  rw [Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun k _ => ?_)
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp, Multiset.map_const',
    Multiset.sum_replicate, Finset.card_val, Finset.card_range, nsmul_eq_mul]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

/-- sum of the absolute values of all off-diagonal coefficients of the row `κ`: `≤ W²(v+γ)` -/
theorem offTerms_abs_sum_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    ((offTerms v γ κ).map fun p => |p.1|).sum ≤ W ^ 2 * (v + γ) := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  rw [offTerms_abs_sum v γ hv hγ]
  have hSW : (κ.sum : ℝ) ≤ W := by exact_mod_cast hκW
  have hS0 : (0 : ℝ) ≤ κ.sum := Nat.cast_nonneg _
  calc (κ.map fun k : ℕ => γ * k + ((k - 1 : ℕ) : ℝ) * (v * ((k : ℝ) / 2))).sum
      ≤ (κ.map fun k : ℕ => (v + γ) * κ.sum * k).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun k hk => ?_
        have hkS : (k : ℝ) ≤ κ.sum := by exact_mod_cast Multiset.le_sum_of_mem hk
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hκ2 k hk
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ κ.sum := by
          have : k - 1 ≤ κ.sum := (Nat.sub_le k 1).trans (Multiset.le_sum_of_mem hk)
          exact_mod_cast this
        have hk10 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have e1 : γ * k ≤ γ * κ.sum * k := by
          have : γ * k * 1 ≤ γ * k * κ.sum := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have e2 : ((k - 1 : ℕ) : ℝ) * (v * ((k : ℝ) / 2)) ≤ v * κ.sum * k := by
          have : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / 2) ≤ κ.sum * k := by nlinarith
          nlinarith
        nlinarith
    _ = (v + γ) * κ.sum * κ.sum := by
        rw [Multiset.sum_map_mul_left, Nat.cast_multiset_sum]
    _ ≤ (v + γ) * W * W := by
        have : 0 ≤ v + γ := by linarith
        gcongr
    _ = W ^ 2 * (v + γ) := by ring

/-- **off-diagonal row sums** `∑_{λ ≠ κ} |c_{κλ}| ≤ W²(v+γ)` -/
theorem Lmat_offrow_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W)
    (S : Finset (Multiset ℕ)) : ∑ l ∈ S.erase κ, |Lmat v γ κ l| ≤ W ^ 2 * (v + γ) := by
  calc ∑ l ∈ S.erase κ, |Lmat v γ κ l|
      ≤ ∑ l ∈ S.erase κ, ((offTerms v γ κ).map fun p => if p.2 = l then |p.1| else 0).sum :=
        sum_le_sum fun l hl => abs_Lmat_le_off v γ (ne_of_mem_erase hl)
    _ = ((offTerms v γ κ).map fun p => ∑ l ∈ S.erase κ, if p.2 = l then |p.1| else 0).sum :=
        (msum_fsum _ _ _).symm
    _ ≤ ((offTerms v γ κ).map fun p => |p.1|).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun p _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
    _ ≤ W ^ 2 * (v + γ) := offTerms_abs_sum_le hv hγ hκ

/-- **all entries** `|c_{κλ}| ≤ W²(v+γ)` (including the diagonal `−γ|κ|`) -/
theorem abs_Lmat_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W)
    (l : Multiset ℕ) : |Lmat v γ κ l| ≤ W ^ 2 * (v + γ) := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  by_cases hl : l = κ
  · subst hl
    rw [Lmat_diag v γ hκ2, abs_neg, abs_of_nonneg (by positivity)]
    have hSW : (l.sum : ℝ) ≤ W := by exact_mod_cast hκW
    have hWW : (W : ℝ) ≤ W ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero W
    nlinarith
  · refine (abs_Lmat_le_off v γ hl).trans ((Multiset.sum_map_le_sum_map _ _ fun p _ => ?_).trans
      (offTerms_abs_sum_le hv hγ hκ))
    split_ifs <;> simp

/-! ## Matrix form on `PW W` and the Gronwall interface -/

theorem terms_mem_PW (v γ : ℝ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W) : ∀ p ∈ terms v γ κ, p.2 ∈ PW W := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  intro p hp
  rcases Multiset.mem_add.mp hp with hp | hp
  · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hp
    exact hκ
  · obtain ⟨_, h2, hs⟩ := offTerms_spec v γ hκ2 p hp
    exact mem_PW.mpr ⟨h2, hs.trans hκW⟩

/-- `(𝓛π)_κ = ∑_{λ ∈ PW W \ {∅}} c_{κλ} π_λ` when `π_∅ = 0` -/
theorem Lop_eq_sum_PWp (v γ : ℝ) {W : ℕ} (π : Multiset ℕ → ℝ) {κ : Multiset ℕ} (hκ : κ ∈ PW W) (h0 : π 0 = 0) :
    Lop v γ π κ = ∑ l : ↥(PWp W), Lmat v γ κ l * π l := by
  rw [Lop_eq_sum v γ π (PW W) (terms_mem_PW v γ hκ), ← Finset.add_sum_erase _ _ (zero_mem_PW W), h0,
    mul_zero, zero_add]
  exact (Finset.sum_coe_sort (PWp W) (fun l => Lmat v γ κ l * π l)).symm

/-- **Lemma 10(b) for the product system.** If `X(t+1) = X(t) + 𝓛X(t) + r(t)` on `PWp W`, `X_∅ ≡ 0`,
`X(0) = 0`, `|r| ≤ r̄`, `γ > 0`, `γW ≤ 1`, then `|X_κ(t)| ≤ (r̄/2γ)(1 + W²(v+γ)N/(2γ))^{rk κ}`,
`N = #PWp W`. -/
theorem prod_gronwall_b {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) {W : ℕ} (hW : γ * W ≤ 1)
    (X r : ℕ → Multiset ℕ → ℝ) {rbar : ℝ} (hr0 : 0 ≤ rbar) (hX0 : ∀ t, X t 0 = 0)
    (hX : ∀ t, ∀ κ ∈ PWp W, X (t + 1) κ = X t κ + Lop v γ (X t) κ + r t κ)
    (hr : ∀ t, ∀ κ ∈ PWp W, |r t κ| ≤ rbar) (hinit : ∀ κ ∈ PWp W, X 0 κ = 0) :
    ∀ t, ∀ κ ∈ PWp W,
      |X t κ| ≤ rbar / (2 * γ) * (1 + W ^ 2 * (v + γ) * (PWp W).card / (2 * γ)) ^ rk W κ := by
  intro t κ hκ
  have hW2 : (2 : ℝ) ≤ W := by
    have h1 := two_le_sum_of_mem_PWp hκ
    have h2 := (mem_PW.mp (PWp_subset W hκ)).2
    exact_mod_cast h1.trans h2
  have ha1 : 2 * γ ≤ 1 := by nlinarith
  have key := Rqc.tri_gronwall_linear_unif (ι := ↥(PWp W)) (fun κ => rk W κ.1) (fun κ l => Lmat v γ κ.1 l.1)
    (fun κ => γ * κ.1.sum) (fun t κ => X t κ.1) (fun t κ => r t κ.1) (a := 2 * γ) (b := W ^ 2 * (v + γ))
    (by positivity) ha1 (by positivity) hr0
    (fun t κ => by
      rw [hX t κ.1 κ.2, Lop_eq_sum_PWp v γ (X t) (PWp_subset W κ.2) (hX0 t)])
    (fun κ => Lmat_diag v γ (mem_PW.mp (PWp_subset W κ.2)).1)
    (fun κ => by
      have h1 : (2 : ℝ) ≤ κ.1.sum := by exact_mod_cast two_le_sum_of_mem_PWp κ.2
      have h2 : (κ.1.sum : ℝ) ≤ W := by exact_mod_cast (mem_PW.mp (PWp_subset W κ.2)).2
      constructor <;> nlinarith)
    (fun κ l hne hL => Lmat_tri v γ (PWp_subset W κ.2) (fun h => hne (Subtype.ext h)) hL)
    (fun κ l _ => abs_Lmat_le hv hγ.le (PWp_subset W κ.2) l.1)
    (fun t κ => hr t κ.1 κ.2) (fun κ => hinit κ.1 κ.2) t ⟨κ, hκ⟩
  simpa only [Fintype.card_coe] using key

/-- **Lemma 10(a) for the product system**: `|X_κ(t)| ≤ t r̄ e^{W²(v+γ) N t}`. -/
theorem prod_gronwall_a {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ}
    (X r : ℕ → Multiset ℕ → ℝ) {rbar : ℝ} (hr0 : 0 ≤ rbar) (hX0 : ∀ t, X t 0 = 0)
    (hX : ∀ t, ∀ κ ∈ PWp W, X (t + 1) κ = X t κ + Lop v γ (X t) κ + r t κ)
    (hr : ∀ t, ∀ κ ∈ PWp W, |r t κ| ≤ rbar) (hinit : ∀ κ ∈ PWp W, X 0 κ = 0) :
    ∀ t, ∀ κ ∈ PWp W, |X t κ| ≤ t * rbar * Real.exp (W ^ 2 * (v + γ) * (PWp W).card * t) := by
  intro t κ hκ
  have key := Rqc.tri_gronwall_linear_fin (ι := ↥(PWp W)) (fun κ l => Lmat v γ κ.1 l.1) (fun t κ => X t κ.1) (fun t κ => r t κ.1)
    (c := W ^ 2 * (v + γ)) (by positivity) hr0
    (fun t κ => by
      rw [hX t κ.1 κ.2, Lop_eq_sum_PWp v γ (X t) (PWp_subset W κ.2) (hX0 t)])
    (fun κ l => abs_Lmat_le hv hγ (PWp_subset W κ.2) l.1)
    (fun t κ => hr t κ.1 κ.2) (fun κ => hinit κ.1 κ.2) t ⟨κ, hκ⟩
  simpa only [Fintype.card_coe] using key

/-! ## The Euler scheme of the product system -/

theorem eul_mono_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (t : ℕ) {n n' : ℕ}
    (h : n ≤ n') (hn' : n' ≤ W) : eul v γ t n ≤ eul v γ t n' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans ((eul_basic hv hγ hW t).2 (n + d) (by omega))

/-- `|v 𝖠_k(m) + γ 𝖡_k(m)| ≤ (v+γ) W² M²` for `2 ≤ k ≤ W` when `1 ≤ m_j ≤ M` on `[1, W]` -/
theorem abs_hAB_le {m : ℕ → ℝ} {W : ℕ} {M : ℝ} (hm : ∀ j, 1 ≤ j → j ≤ W → 1 ≤ m j ∧ m j ≤ M) {v γ : ℝ}
    (hv : 0 ≤ v) (hγ : 0 ≤ γ) {k : ℕ} (hk2 : 2 ≤ k) (hkW : k ≤ W) :
    |v * hA m k + γ * hB m k| ≤ (v + γ) * (W ^ 2 * M ^ 2) := by
  have hM1 : 1 ≤ M := (hm k (by omega) hkW).1.trans (hm k (by omega) hkW).2
  have hkR : (k : ℝ) ≤ W := by exact_mod_cast hkW
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hWW : (W : ℝ) ≤ W ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero W
  have hMM : M ≤ M ^ 2 := by nlinarith
  -- `0 ≤ 𝖠_k ≤ W² M²`
  have hsum : ∑ i ∈ range (k - 1), m (i + 1) * m (k - 1 - i) ≤ (k - 1 : ℕ) * M ^ 2 := by
    calc ∑ i ∈ range (k - 1), m (i + 1) * m (k - 1 - i) ≤ ∑ _i ∈ range (k - 1), M ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          have h1 := hm (i + 1) (by omega) (by omega)
          have h2 := hm (k - 1 - i) (by omega) (by omega)
          rw [sq]
          exact mul_le_mul h1.2 h2.2 (by linarith) (by linarith)
      _ = (k - 1 : ℕ) * M ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hsum0 : 0 ≤ ∑ i ∈ range (k - 1), m (i + 1) * m (k - 1 - i) :=
    sum_nonneg fun i hi => by
      rw [mem_range] at hi
      have h1 := hm (i + 1) (by omega) (by omega)
      have h2 := hm (k - 1 - i) (by omega) (by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hk1 : ((k - 1 : ℕ) : ℝ) ≤ W := by
    have : k - 1 ≤ W := by omega
    exact_mod_cast this
  have hA0 : 0 ≤ hA m k := by unfold hA; positivity
  have hA1 : hA m k ≤ W ^ 2 * M ^ 2 := by
    unfold hA
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    calc (k : ℝ) / 2 * ∑ i ∈ range (k - 1), m (i + 1) * m (k - 1 - i) ≤ (k : ℝ) / 2 * ((k - 1 : ℕ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ W * (W * M ^ 2) := by
          have : ((k - 1 : ℕ) : ℝ) * M ^ 2 ≤ W * M ^ 2 := mul_le_mul_of_nonneg_right hk1 hM2
          have h0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * M ^ 2 := by positivity
          nlinarith
      _ = W ^ 2 * M ^ 2 := by ring
  -- `|𝖡_k| ≤ W² M²`
  have hB1 : |hB m k| ≤ W ^ 2 * M ^ 2 := by
    unfold hB
    have h1 := hm k (by omega) hkW
    have h2 := hm (k - 1) (by omega) (by omega)
    rw [abs_mul, abs_neg, Nat.abs_cast]
    have hd : |m k - m (k - 1)| ≤ M := by rw [abs_le]; constructor <;> linarith
    calc (k : ℝ) * |m k - m (k - 1)| ≤ W * M := mul_le_mul hkR hd (abs_nonneg _) (by positivity)
      _ ≤ W ^ 2 * M ^ 2 := mul_le_mul hWW hMM (by linarith) (by positivity)
  calc |v * hA m k + γ * hB m k| ≤ v * |hA m k| + γ * |hB m k| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hγ]
    _ ≤ v * (W ^ 2 * M ^ 2) + γ * (W ^ 2 * M ^ 2) := by
        rw [abs_of_nonneg hA0]; gcongr
    _ = (v + γ) * (W ^ 2 * M ^ 2) := by ring

/-- the Euler defect `e′(t) = π(eul(t+1)) − (I + 𝓛) π(eul(t))` of the product system -/
def eulErr (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) : ℝ :=
  prodMom (eul v γ (t + 1)) κ - prodMom (eul v γ t) κ - Lop v γ (prodMom (eul v γ t)) κ

/-- `q(t+1) = (I + 𝓛) q(t) + e′(t)` for `q(t) = π(eul v γ t)` -/
theorem eul_prod_step (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) :
    prodMom (eul v γ (t + 1)) κ = prodMom (eul v γ t) κ + Lop v γ (prodMom (eul v γ t)) κ + eulErr v γ t κ := by
  unfold eulErr; ring

/-- the constant in the Euler defect bound -/
def eulErrC (W : ℕ) (M : ℝ) : ℝ := W ^ 2 * (W ^ 2 * M ^ 2) ^ 2 * (2 * W ^ 2 * M ^ 2) ^ W

/-- the Euler defect is the remainder of the product expansion (by the algebraic identity) -/
theorem eulErr_eq (v γ : ℝ) (t : ℕ) {κ : Multiset ℕ} (hκ : ∀ x ∈ κ, 2 ≤ x) :
    eulErr v γ t κ = (κ.map fun k => eul v γ t k + (v * hA (eul v γ t) k + γ * hB (eul v γ t) k)).prod
      - (κ.map (eul v γ t)).prod - dprod (eul v γ t) (fun k => v * hA (eul v γ t) k + γ * hB (eul v γ t) k) κ := by
  unfold eulErr
  rw [alg_id v γ (eul_one v γ t) hκ]
  unfold prodMom
  congr 3
  refine Multiset.map_congr rfl fun k _ => ?_
  rw [eul_succ, eulStep]; ring

/-- **Euler defect of the product system** (proof of Prop. 11): if `v, γ ≥ 0`, `γW ≤ 1`, `v + γ ≤ 1` and
`eul v γ t W ≤ M`, then `|e′_κ(t)| ≤ (v+γ)² · eulErrC W M` for every `κ ∈ PW W`. (Only the monotonicity
`1 ≤ m_1 ≤ … ≤ m_W` of Lemma 9(1) is used; `M` is supplied by `eul_le_stat` resp. `eul_le_noiseless_exp`.) -/
theorem abs_eulErr_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1)
    {t : ℕ} {M : ℝ} (hM : eul v γ t W ≤ M) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |eulErr v γ t κ| ≤ (v + γ) ^ 2 * eulErrC W M := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  have hm : ∀ j, 1 ≤ j → j ≤ W → 1 ≤ eul v γ t j ∧ eul v γ t j ≤ M := fun j _ hj =>
    ⟨(eul_basic hv hγ hW t).1 j hj, (eul_mono_le hv hγ hW t hj le_rfl).trans hM⟩
  have hM1 : 1 ≤ M := ((eul_basic hv hγ hW t).1 W le_rfl).trans hM
  have hkW : ∀ k ∈ κ, k ≤ W := fun k hk => (Multiset.le_sum_of_mem hk).trans hκW
  rw [eulErr_eq v γ t hκ2]
  have hexp := prod_expand_unif κ (eul v γ t) (fun k => v * hA (eul v γ t) k + γ * hB (eul v γ t) k)
    (A := M) (B := (v + γ) * (W ^ 2 * M ^ 2))
    (fun k hk => by
      have h := hm k (by have := hκ2 k hk; omega) (hkW k hk)
      rw [abs_of_nonneg (by linarith [h.1])]; exact h.2)
    (fun k hk => abs_hAB_le hm hv hγ (hκ2 k hk) (hkW k hk))
  refine hexp.trans ?_
  have hvγ0 : 0 ≤ v + γ := by linarith
  have hC0 : 0 ≤ eulErrC W M := by unfold eulErrC; positivity
  rcases Nat.lt_or_ge (Multiset.card κ) 2 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp only [Nat.cast_zero, zero_mul]; positivity
  · have hr : 2 * Multiset.card κ ≤ W := (two_mul_card_le_sum hκ2).trans hκW
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
    have hW2 : (1 : ℝ) ≤ W ^ 2 := by nlinarith
    have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    have hch : ((Multiset.card κ).choose 2 : ℝ) ≤ W ^ 2 := by
      have h1 := Nat.choose_le_pow (Multiset.card κ) 2
      have h2 : Multiset.card κ ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact_mod_cast h1.trans h2
    have hAB : M + (v + γ) * (W ^ 2 * M ^ 2) ≤ 2 * W ^ 2 * M ^ 2 := by
      have : (v + γ) * (W ^ 2 * M ^ 2) ≤ 1 * (W ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_right hvγ (by positivity)
      have : M ≤ W ^ 2 * M ^ 2 := by nlinarith
      linarith
    have hpow : (M + (v + γ) * (W ^ 2 * M ^ 2)) ^ (Multiset.card κ - 2) ≤ (2 * W ^ 2 * M ^ 2) ^ W :=
      (pow_le_pow_left₀ (by positivity) hAB _).trans (pow_le_pow_right₀ (by nlinarith) (by omega))
    unfold eulErrC
    calc ((Multiset.card κ).choose 2 : ℝ) * ((v + γ) * (W ^ 2 * M ^ 2)) ^ 2
          * (M + (v + γ) * (W ^ 2 * M ^ 2)) ^ (Multiset.card κ - 2)
        ≤ W ^ 2 * ((v + γ) * (W ^ 2 * M ^ 2)) ^ 2 * (2 * W ^ 2 * M ^ 2) ^ W := by gcongr
      _ = (v + γ) ^ 2 * (W ^ 2 * (W ^ 2 * M ^ 2) ^ 2 * (2 * W ^ 2 * M ^ 2) ^ W) := by ring

end NoisyA

#print axioms NoisyA.mem_PW
#print axioms NoisyA.prod_expand_le
#print axioms NoisyA.prod_expand_unif
#print axioms NoisyA.prod_expand_finset
#print axioms NoisyA.alg_id
#print axioms NoisyA.Lop_eq_sum_PWp
#print axioms NoisyA.Lmat_diag
#print axioms NoisyA.Lmat_tri
#print axioms NoisyA.Lmat_offrow_le
#print axioms NoisyA.abs_Lmat_le
#print axioms NoisyA.prod_gronwall_b
#print axioms NoisyA.prod_gronwall_a
#print axioms NoisyA.abs_eulErr_le
