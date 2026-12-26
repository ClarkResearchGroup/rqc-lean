import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Misc.Designs.Sharpenings.Merge.Count
import Misc.Designs.Sharpenings.Merge.EveryCircuitStatement

/-!
# Weak relative-error `k`-designs on every architecture, with an explicit constant: proof

## Main results

* `procK_le_exp`: the start bound `exp (Λ (m - 1))` for `m` blocks, `Λ = (34 + 4 log₂ q) k log (2 k)`.
* `hsN_chanList_le_explicit`: `(2400 c + 120) mergeCount k n ε` windows, `c = 34 + 4 log₂ q`, bring the squared norm of
  every PSD matrix within the factor `1 + ε` of its value after the global Haar twirl.
* **`relKDesignSharp`**: the proof of `RelKDesignSharp`.

The squared norm satisfies the merge recursion (`mergeRecursionBound`). For every word it is at most `exp (Λ (m - 1))`
times its Haar value, where `m` is the number of blocks and `Λ = c k log (2 k)`, and at most `exp β` times that value,
`β = 2 n k log q`. `MergeRecC.le_of_windows` turns this into a number of windows. The two halves of the circuit are
combined by `relDesignLe_of_hsN`, as in the proof of `relKDesign`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The merge recursion is stable under multiplication by a nonnegative number. -/
theorem MergeRecC.const_mul {n : ℕ} {c : ℝ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRecC c K) {a : ℝ}
    (ha : 0 ≤ a) : MergeRecC c fun l P => a * K l P where
  perm l P P' hP h := by rw [hK.perm l P P' hP h]
  inside l P e A hP hA h₁ h₂ := mul_le_mul_of_nonneg_left (hK.inside l P e A hP hA h₁ h₂) ha
  merge l e A B R hP h₁ h₂ := (mul_le_mul_of_nonneg_left (hK.merge l e A B R hP h₁ h₂) ha).trans_eq (by ring)

/-- The logarithm of the start bound `relKappa` is at most `Λ = (34 + 4 log₂ q) k log (2 k)`: the squared norm after the
twirls of `m` blocks is at most `exp (Λ (m - 1))` times its value after the global Haar twirl. -/
theorem procK_le_exp {q k n t : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef)
    (l : List (Edge n)) {P : List (Finset (Fin n))} (hP : ValidP P) :
    procK t (Fin t → Reg n q) Y l P ≤ Real.exp ((34 + 4 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) *
      (nBlocks P - 1)) * hsN (haarCE t 0 _ Y) := by
  have hκ1 : 1 ≤ relKappa q k := one_le_relKappa (by omega)
  have h := hsN_partCE_le _ hq ht hP (posSemidef_chanList t 0 (Fin t → Reg n q) l hY)
  rw [haarCE_chanList] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (hP.one_le_nBlocks hn), mul_comm, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (zero_le_one.trans hκ1) ?_ _
  rw [← Real.exp_log (one_pos.trans_le hκ1)]
  exact Real.exp_le_exp.2 (by linarith only [relKappa_log_le hq hk])

/-- `1 + log n ≤ 3 mergeCount k n ε`. In particular `mergeCount k n ε` is at least `1/3`. -/
theorem one_le_three_mul_mergeCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n ≤ 3 * mergeCount k n ε := by
  have h1 := one_add_log_le hk hn
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have h4 : (0 : ℝ) ≤ k - 1 := sub_nonneg.2 (by exact_mod_cast hk)
  rw [mergeCount, mul_assoc (k : ℝ)]
  generalize Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) = z at *
  linarith only [h1, h2, mul_nonneg h4 (by linarith only [h1, h3] : 0 ≤ z)]

/-- **Norm bound after an explicit number of windows.** For every `t ≤ k` and every PSD matrix the squared norm after
the gate twirls is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_chanList_le_explicit {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {l : List (Edge n)} {N : ℕ} (hl : HasWindowsL l N IsWindow)
    (hN : (2400 * (34 + 4 * (Real.log q / Real.log 2)) + 120) * mergeCount k n ε ≤ N) {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  -- the constants
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc⟩ : ∃ c, c = 34 + 4 * (Real.log q / Real.log 2) := ⟨_, rfl⟩
  have hcq : Real.log q ≤ c ∧ 34 ≤ c := by
    have h : Real.log q ≤ Real.log q / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2])]
      exact mul_le_of_le_one_right hlq.le (by linarith only [hlog2'])
    constructor <;> linarith only [hc, h, hlq]
  have hκ := relKappa_log_le hq hk
  have hκ1 : 1 ≤ relKappa q k := one_le_relKappa (by omega)
  have hlogn := one_add_log_le hk (by omega : 1 ≤ n)
  have hL2 := log_two_le_log_two_mul hk
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [← hc] at hκ hN
  rw [mergeCount] at hN
  generalize hLdef : Real.log (2 * k) = L at *
  have hL : 0 < L := by linarith only [hL2, hlog2]
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = c * (k * L) := ⟨_, rfl⟩
  rw [← hΛdef] at hκ
  have hΛ : 1 ≤ Λ := by linarith only [hκ, Real.log_nonneg hκ1]
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨β, hβdef⟩ : ∃ β, β = 2 * n * k * Real.log q := ⟨_, rfl⟩
  have hβ : 0 ≤ β := by rw [hβdef]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (1 + β / (2 * Λ)) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    have : 0 ≤ β / (2 * Λ) := by positivity
    rw [hy]; exact Real.log_nonneg (by linarith only [this])
  have hyM : y ≤ Real.log (1 + n / L) := by
    have h : β / (2 * Λ) ≤ n / L := by
      rw [div_le_div_iff₀ (by positivity) hL, hβdef, hΛdef]
      have h1 := mul_le_mul_of_nonneg_left hcq.1 (by positivity : 0 ≤ 2 * n * k * L)
      linarith only [h1]
    rw [hy]
    exact Real.log_le_log (by positivity) (by linarith only [h])
  -- the number of windows
  have hsum : ⌈1600 * Λ * y⌉₊ + ⌈800 * Λ * y⌉₊ + ⌈40 * Real.log (n / ε)⌉₊ ≤ N := by
    have hnε : 0 ≤ Real.log (n / ε) := by
      refine Real.log_nonneg ((one_le_div hε).2 (hε1.trans ?_))
      exact_mod_cast (by omega : 1 ≤ n)
    have c1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1600 * Λ * y)).le
    have c2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * Λ * y)).le
    have c3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * Real.log (n / ε))).le
    have c4 : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul hn0.ne' (by positivity)]
    generalize Real.log (1 + n / L) = M at *
    have hLM : 0 ≤ L * M := mul_nonneg hL.le (hy0.trans hyM)
    have c5 : Λ * y ≤ c * (k * L * M) := by
      rw [hΛdef]
      calc c * (k * L) * y ≤ c * (k * L) * M := mul_le_mul_of_nonneg_left hyM (by rw [← hΛdef]; exact hΛ0.le)
        _ = _ := by ring
    have c6 : L * M ≤ k * L * M := by rw [mul_assoc]; exact le_mul_of_one_le_left hLM hk1
    have c7 : 0 ≤ c * Real.log (1 / ε) := mul_nonneg (by linarith only [hcq.2]) hle
    have h : ((⌈1600 * Λ * y⌉₊ + ⌈800 * Λ * y⌉₊ + ⌈40 * Real.log (n / ε)⌉₊ : ℕ) : ℝ) ≤ N := by
      push_cast
      rw [c4] at c3 ⊢
      linarith only [c1, c2, c3, c5, c6, c7, hN, hlogn, hle]
    exact_mod_cast h
  -- the word touches every site
  have hN1 : 1 ≤ N := by
    refine le_trans ?_ hsum
    have : 1 ≤ ⌈40 * Real.log (n / ε)⌉₊ := Nat.ceil_pos.2 (by
      have : 1 < n / ε := by
        rw [one_lt_div hε]
        exact hε1.trans_lt (by exact_mod_cast (by omega : 1 < n))
      have := Real.log_pos this
      positivity)
    omega
  have htouch : ∀ x : Fin n, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x := by
    intro x
    obtain ⟨i, hi⟩ := StrongDesign.Grid.everyTouched_of hn l.get hN1 ((hasWindows_get_iff l N _).2 hl) x
    exact ⟨l.get i, List.get_mem _ _, hi⟩
  have hfin : procK t (Fin t → Reg n q) Y l (singlesP n) = hsN (chanList t 0 _ l Y) := by
    unfold procK
    rw [partCE_chanList_singlesP t _ htouch]
  -- the two start bounds
  have hpos := fun l => posSemidef_chanList t 0 (Fin t → Reg n q) l hY
  have hidx : ∀ l P, ValidP P →
      procK t (Fin t → Reg n q) Y l P ≤ Real.exp (Λ * (nBlocks P - 1)) * hsN (haarCE t 0 _ Y) := fun l P hP => by
    rw [hΛdef, hc, ← hLdef]
    exact procK_le_exp hq hk (by omega) ht hY l hP
  have htot : ∀ l P, ValidP P → procK t (Fin t → Reg n q) Y l P ≤ Real.exp β * hsN (haarCE t 0 _ Y) := by
    intro l P hP
    have h := hsN_partCE_le_pow _ (by omega : 1 ≤ q) ht hP (hpos l)
    rw [haarCE_chanList] at h
    refine h.trans_eq ?_
    rw [← Real.exp_log (pow_pos hq0 (2 * n * k)), Real.log_pow, hβdef]
    push_cast
    rfl
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h := htot l _ (validP_singlesP n)
    rw [hfin, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  · have hf := mergeLoss_le hq
    have h := ((mergeRecursionBound n q t (Fin t → Reg n q) Y hq).const_mul (inv_nonneg.2 h0.le)).le_of_windows
      (by linarith only [hf]) (by linarith only [mergeLoss_nonneg q]) (by omega) hΛ hβ hy hε hε1
      (fun l P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact hidx l P hP)
      (fun l P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact htot l P hP)
      (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _) (hasWindowsL_le hl hsum)
    rwa [inv_mul_le_iff₀ h0, hfin, mul_comm] at h

/-- **Weak relative-error `k`-designs on every architecture, explicit constant**: the proof of `RelKDesignSharp`. -/
theorem relKDesignSharp : RelKDesignSharp := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  refine (isRelativeDesign_circuitLaw_iff (by omega) S k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht => ?_)
  have hunit := one_le_three_mul_mergeCount hk (by omega : 1 ≤ n) hε hε1
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlog : 1 ≤ Real.log q / Real.log 2 := by
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log two_pos (by exact_mod_cast hq)
  rw [Real.logb] at hK
  obtain ⟨a, ha⟩ : ∃ a : ℕ,
    a = ⌈(2400 * (34 + 4 * (Real.log q / Real.log 2)) + 120) * mergeCount k n ε⌉₊ := ⟨_, rfl⟩
  have ha1 := Nat.le_ceil ((2400 * (34 + 4 * (Real.log q / Real.log 2)) + 120) * mergeCount k n ε)
  have hu0 : 0 ≤ mergeCount k n ε := by linarith only [hunit, hlogn]
  have haK : a + a ≤ K := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hlog]) hu0 :
      0 ≤ (2400 * (34 + 4 * (Real.log q / Real.log 2)) + 120) * mergeCount k n ε)).le
    have h2 := mul_le_mul_of_nonneg_right hlog hu0
    have : ((a + a : ℕ) : ℝ) ≤ K := by
      push_cast
      rw [ha]
      linarith only [h1, h2, hK, hunit, hlogn]
    exact_mod_cast this
  rw [← ha] at ha1
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split a a _ (hasWindowsL_le ((hasWindows_iff S K _).1 hS) haK)
  refine relDesignLe_of_hsN hl hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hsN_chanList_le_explicit hq hk hn hε hε1 h₁ ha1 ht hY
  · exact hsN_chanList_le_explicit hq hk hn hε hε1 (hasWindowsL_reverse (fun _ => isWindow_reverse) h₂) ha1 ht hY

end StrongKDesign

end
