import Misc.Designs.BlockEquilibration.WallCost.Gram

/-!
# Theorem 2(a), (b): `m*(S^rev) = m*(S)` and `m*(S^rev S) = m*(S S^rev) = 2 m*(S)`

Section 3 (and Step 1 of section 4) of the note `BlockEquilibration/note/wall_cost.md`. `m*` does not depend on
`q`, so we may fix one large `q` (`wc_exists_large_q`, `q = 100 · 2^n · 4^{|S|}`), where the Gram matrix `G` of the
centred characters is close to the identity (`WallCost/Gram.lean`).

* `wc_mstar_reverse_le : m*(S^rev) ≤ m*(S)`. Take `U` with `m*(S; U) = k = m*(S)` and a live `B` with
  `M_{S^rev}(B, U) ≥ β^k` (P2). In the adjoint identity `∑_V M_{S^rev}(V, U) G(V, B) = ∑_V M_S(V, B) G(U, V)`
  the left side is `≥ β^k (1 - O(1/q))`, and the right side is `≤ 2^{n+|S|+1} β^{m*(S^rev)}` (P1); so
  `m*(S^rev) ≥ k + 1` is impossible.
* `mstarReverse` (Theorem 2(a)).
* `wc_closed_wall`: some live `T` has a closed persistent wall `T → T` through `S^rev S` with at most `2 m*(S)`
  crossings (Theorem 3, Step 1). With `F = P_S v_T`, `m*(S^rev; T) = k`, and `U` live with `M_S(U, T) ≥ β^k`:
  `⟨F, v_U⟩ ≥ (4/5) β^k`, so `‖F‖² ≥ β^{2k}/2` by Cauchy–Schwarz; and `‖F‖² = ∑_W M_{S^rev S}(W, T) G(T, W)`,
  whose off-diagonal part is `O(β^{2k}/q)` since `m*(S^rev S) ≥ 2k`; so the diagonal entry
  `M_{S^rev S}(T, T)` is `≥ β^{2k}/3`, which by (P1) needs a closed wall of cost `≤ 2k`.
* `mstarDouble` (Theorem 2(b)).
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Finite sums and the choice of `q` -/

theorem wc_card_finset_fin (n : ℕ) : (Fintype.card (Finset (Fin n)) : ℝ) = 2 ^ n := by simp

/-- `|∑ f - f i₀| ≤ card · δ` if every other term has `|f i| ≤ δ`. -/
theorem wc_sum_split_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i0 : ι) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i, i ≠ i0 → |f i| ≤ δ) : |∑ i, f i - f i0| ≤ Fintype.card ι * δ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ δ fun i hi => h i (Finset.ne_of_mem_erase hi)).trans ?_
  rw [nsmul_eq_mul]
  have : ((univ.erase i0).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right this hδ

theorem wc_sum_le_card {ι : Type*} [Fintype ι] (f : ι → ℝ) {δ : ℝ} (h : ∀ i, f i ≤ δ) :
    ∑ i, f i ≤ Fintype.card ι * δ := by
  have := Finset.sum_le_card_nsmul (univ : Finset ι) f δ (fun i _ => h i)
  rwa [nsmul_eq_mul, Finset.card_univ] at this

/-- For `D ≥ 1` there is `q ≥ 4` with `(10/q) D ≤ 1/10` and `β D ≤ 1/100`. -/
theorem wc_exists_large_q {D : ℝ} (hD : 1 ≤ D) :
    ∃ q : ℝ, 4 ≤ q ∧ 10 * q⁻¹ * D ≤ 1 / 10 ∧ beta q * D ≤ 1 / 100 := by
  have hD0 : 0 < D := by linarith
  refine ⟨100 * D, by linarith, ?_, ?_⟩
  · have : 10 * (100 * D)⁻¹ * D = 1 / 10 := by field_simp; norm_num
    exact this.le
  · have hq : 1 < 100 * D := by linarith
    calc beta (100 * D) * D ≤ (100 * D)⁻¹ * D := mul_le_mul_of_nonneg_right (wc_beta_le_inv hq) hD0.le
      _ = 1 / 100 := by field_simp

private theorem one_le_two_pow (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)

private theorem epow_succ_eq (c : ℝ) (k : ℕ) : epow c ((k : ℕ∞) + 1) = c ^ k * c := by
  rw [← Nat.cast_succ, epow_coe, pow_succ]

/-! ## Theorem 2(a) -/

/-- `m*(S^rev) ≤ m*(S)`. -/
theorem wc_mstar_reverse_le (S : List (Gate n)) : mstar S.reverse ≤ mstar S := by
  obtain ⟨U, hU⟩ := exists_mstar_eq S
  cases hk : mstar S using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
  rw [hk] at hU
  by_contra hlt
  have h2 : (k : ℕ∞) + 1 ≤ mstar S.reverse := Order.add_one_le_of_lt (not_le.1 hlt)
  have hUl : IsLive U := by
    by_contra h; rw [mstarFrom_of_not_live h] at hU; exact ENat.top_ne_natCast k hU
  set A : ℝ := 2 ^ n * 2 ^ S.length with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_two_pow n) (one_le_two_pow _)
  obtain ⟨q, hq4, hε, hβ⟩ := wc_exists_large_q hA1
  have hq : 1 < q := by linarith
  have hβ0 := wc_beta_nonneg hq
  have hβ1 := wc_beta_le_one hq
  have hβpos := wc_beta_pos hq
  have hqi : 0 < q⁻¹ := by positivity
  obtain ⟨B, hBl, hB⟩ := wc_exists_M_ge hq S U (by rw [hU]; exact ENat.natCast_ne_top k)
  rw [hU, epow_coe] at hB
  have hid := wc_gram_adj hq S.reverse U B
  have hsplit := wc_sum_split_abs (fun V => schedCharMat q S.reverse V U * wcGram q V B) B
    (δ := 2 ^ S.reverse.length * epow (beta q) (mstarFrom S.reverse.reverse U) * (10 * q⁻¹))
    (mul_nonneg (mul_nonneg (by positivity) (epow_nonneg hβ0 _)) (by positivity))
    (fun V hV => wc_term_le_of_ne hq4 S.reverse U hV)
  rw [List.reverse_reverse, hU, epow_coe, List.length_reverse, wc_card_finset_fin] at hsplit
  have hε1 : 10 * q⁻¹ ≤ 1 / 10 := by nlinarith
  have hdiag : beta q ^ k * (1 - 10 * q⁻¹) ≤ schedCharMat q S.reverse B U * wcGram q B B :=
    mul_le_mul hB (wc_gram_self_ge hq4 hBl) (by linarith) (schedCharMat_nonneg hq _ _ _)
  have hL := (abs_le.1 hsplit).1
  have hR : ∑ V, schedCharMat q S.reverse.reverse V B * wcGram q U V ≤
      2 ^ n * (2 ^ S.length * (beta q ^ k * beta q) * (1 + 10 * q⁻¹)) := by
    rw [← wc_card_finset_fin]
    refine wc_sum_le_card _ fun V => ?_
    rw [List.reverse_reverse, wc_gram_comm q U V]
    refine (le_abs_self _).trans ((wc_term_le hq4 S B U V).trans ?_)
    have he : epow (beta q) (mstarFrom S.reverse B) ≤ beta q ^ k * beta q :=
      calc epow (beta q) (mstarFrom S.reverse B) ≤ epow (beta q) (mstar S.reverse) :=
            epow_anti hβ0 hβ1 (mstar_le _ _)
        _ ≤ epow (beta q) ((k : ℕ∞) + 1) := epow_anti hβ0 hβ1 h2
        _ = beta q ^ k * beta q := epow_succ_eq _ _
    gcongr
  rw [hid] at hL
  have hb : 0 < beta q ^ k := pow_pos hβpos k
  set b := beta q ^ k
  set ε := 10 * q⁻¹
  have key : b * (1 - ε) - A * (b * ε) ≤ A * (b * beta q * (1 + ε)) := by
    simp only [hA]; nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have h3 : A * (b * ε) ≤ b / 10 := by nlinarith
  have h4 : A * (b * beta q * (1 + ε)) ≤ b * (11 / 1000) := by
    have h5 : beta q * A * (1 + ε) ≤ 11 / 1000 := by nlinarith
    nlinarith
  nlinarith

/-- **Theorem 2(a)**: `m*(S^rev) = m*(S)`. -/
theorem mstarReverse : MstarReverse := by
  intro n S _
  refine le_antisymm (wc_mstar_reverse_le S) ?_
  simpa using wc_mstar_reverse_le S.reverse

theorem wc_mstar_reverse (S : List (Gate n)) : mstar S.reverse = mstar S :=
  le_antisymm (wc_mstar_reverse_le S) (by simpa using wc_mstar_reverse_le S.reverse)

/-! ## A closed wall of cost `2 m*(S)` through `S^rev S` -/

private theorem palin (S : List (Gate n)) : (S.reverse ++ S).reverse = S.reverse ++ S := by simp

private theorem closed_arith {a s b ε β x N g gT m Mg : ℝ}
    (hb : 0 < b) (hε0 : 0 ≤ ε) (ha : 1 ≤ a) (hs : 1 ≤ s)
    (hεD : ε * (a * (s * s)) ≤ 1 / 10) (hβD : β * (a * (s * s)) ≤ 1 / 100)
    (hdiag : b * (1 - ε) ≤ Mg) (hxl : -(a * (s * b * ε)) ≤ x - Mg)
    (hcs : x ^ 2 ≤ N * g) (hg : g ≤ 1 + ε) (hg0 : 1 - ε ≤ g)
    (hN : N - m * gT ≤ a * (s * s) * (b * b) * ε) (hgT : gT ≤ 1 + ε) (hm0 : 0 ≤ m)
    (hm : m ≤ s * s * (b * b * β)) : False := by
  have hss : 1 ≤ s * s := one_le_mul_of_one_le_of_one_le hs hs
  have hD1 : 1 ≤ a * (s * s) := one_le_mul_of_one_le_of_one_le ha hss
  have hε1 : ε ≤ 1 / 10 := by nlinarith only [hεD, hD1, hε0]
  have hAs : a * s ≤ a * (s * s) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hs) (by linarith)
  have hAε : a * s * ε ≤ 1 / 10 := by nlinarith only [hAs, hεD, hε0]
  have h1 : a * (s * b * ε) ≤ b / 10 := by nlinarith only [hAε, hb]
  have h2 : b * ε ≤ b / 10 := by nlinarith only [hε1, hb]
  have hx1 : 4 / 5 * b ≤ x := by linarith only [h1, h2, hdiag, hxl]
  have hx2 : 16 / 25 * (b * b) ≤ x ^ 2 := by nlinarith only [hx1, hb]
  have hPβ : s * s * β ≤ 1 / 100 := by nlinarith only [hβD, ha, hss]
  have hbb : 0 < b * b := mul_pos hb hb
  have hmb : m ≤ b * b / 100 := by nlinarith only [hm, hPβ, hbb]
  have hmg : m * gT ≤ m * (1 + ε) := mul_le_mul_of_nonneg_left hgT hm0
  have h3 : a * (s * s) * (b * b) * ε ≤ b * b / 10 := by nlinarith only [hεD, hbb]
  have h5 : m * ε ≤ b * b / 1000 := by nlinarith only [hmb, hε1, hε0, hm0]
  have hNb : N ≤ b * b * (111 / 1000) := by nlinarith only [hN, hmg, h3, hmb, h5]
  have hgpos : 0 ≤ g := by linarith only [hg0, hε1]
  have h4 : N * g ≤ b * b * (111 / 1000) * g := mul_le_mul_of_nonneg_right hNb hgpos
  have h6 : b * b * (111 / 1000) * g ≤ b * b * (111 / 1000) * (11 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith only [hg, hε1]) (by positivity)
  nlinarith only [hx2, hcs, h4, h6, hbb]

/-- Some live `T` has a closed persistent wall `T → T` through `S^rev S` with at most `2 m*(S)` crossings. -/
theorem wc_closed_wall (S : List (Gate n)) {k : ℕ} (hk : mstar S = k) :
    ∃ T, IsLive T ∧ wcCycFrom (S.reverse ++ S) T T ≤ ((2 * k : ℕ) : ℕ∞) := by
  have hrev : mstar S.reverse = k := by rw [wc_mstar_reverse S, hk]
  obtain ⟨T, hT⟩ := exists_mstar_eq S.reverse
  rw [hrev] at hT
  have hTl : IsLive T := by
    by_contra h; rw [mstarFrom_of_not_live h] at hT; exact ENat.top_ne_natCast k hT
  refine ⟨T, hTl, ?_⟩
  by_contra hlt
  have h2 : ((2 * k : ℕ) : ℕ∞) + 1 ≤ wcCycFrom (S.reverse ++ S) T T :=
    Order.add_one_le_of_lt (not_le.1 hlt)
  have ha := one_le_two_pow n
  have hs := one_le_two_pow S.length
  have hD1 : (1 : ℝ) ≤ 2 ^ n * (2 ^ S.length * 2 ^ S.length) :=
    one_le_mul_of_one_le_of_one_le ha (one_le_mul_of_one_le_of_one_le hs hs)
  obtain ⟨q, hq4, hε, hβ⟩ := wc_exists_large_q hD1
  have hq : 1 < q := by linarith
  have hβ0 := wc_beta_nonneg hq
  have hβ1 := wc_beta_le_one hq
  have hb : 0 < beta q ^ k := pow_pos (wc_beta_pos hq) k
  obtain ⟨U, hUl, hU⟩ := wc_exists_M_ge hq S.reverse T (by rw [hT]; exact ENat.natCast_ne_top k)
  rw [List.reverse_reverse, hT, epow_coe] at hU
  -- `⟨P_S v_T, v_U⟩ = ∑_V M_S(V, T) G(V, U)`, split at `V = U`
  have hx := wc_inner_sched_vChar hq S T U
  have hsplit := wc_sum_split_abs (fun V => schedCharMat q S V T * wcGram q V U) U
    (δ := 2 ^ S.length * epow (beta q) (mstarFrom S.reverse T) * (10 * q⁻¹))
    (mul_nonneg (mul_nonneg (by positivity) (epow_nonneg hβ0 _)) (by positivity))
    (fun V hV => wc_term_le_of_ne hq4 S T hV)
  rw [hT, epow_coe, wc_card_finset_fin, ← hx] at hsplit
  have hxl := (abs_le.1 hsplit).1
  have hdiag : beta q ^ k * (1 - 10 * q⁻¹) ≤ schedCharMat q S U T * wcGram q U U :=
    mul_le_mul hU (wc_gram_self_ge hq4 hUl) (by nlinarith) (schedCharMat_nonneg hq _ _ _)
  -- Cauchy–Schwarz
  have hcs := piInner_sq_le hq ((schedKernel q S).mulVec (wcVChar q T)) (wcVChar q U)
  have hg := (abs_le.1 (wc_gram_abs_le hq4 U U)).2
  have hg0 := wc_gram_self_ge hq4 hUl
  -- `‖P_S v_T‖² = ∑_W M_{S^rev S}(W, T) G(W, T)`, split at `W = T`
  have hN := wc_norm_sched_vChar hq S T
  have hN' : ∑ W, schedCharMat q (S.reverse ++ S) W T * wcGram q T W =
      ∑ W, schedCharMat q (S.reverse ++ S) W T * wcGram q W T :=
    Finset.sum_congr rfl fun W _ => by rw [wc_gram_comm]
  rw [hN'] at hN
  have hsplit2 := wc_sum_split_abs (fun W => schedCharMat q (S.reverse ++ S) W T * wcGram q W T) T
    (δ := 2 ^ (S.reverse ++ S).length * epow (beta q) (mstarFrom (S.reverse ++ S).reverse T) *
      (10 * q⁻¹))
    (mul_nonneg (mul_nonneg (by positivity) (epow_nonneg hβ0 _)) (by positivity))
    (fun W hW => wc_term_le_of_ne hq4 (S.reverse ++ S) T hW)
  have hlen : (2 : ℝ) ^ (S.reverse ++ S).length = 2 ^ S.length * 2 ^ S.length := by
    rw [List.length_append, List.length_reverse, pow_add]
  have hm2 : epow (beta q) (mstarFrom (S.reverse ++ S) T) ≤ beta q ^ k * beta q ^ k := by
    have hsa := mstarSuperadd n S.reverse S
    rw [hrev, hk] at hsa
    calc epow (beta q) (mstarFrom (S.reverse ++ S) T) ≤ epow (beta q) ((k : ℕ∞) + k) :=
          epow_anti hβ0 hβ1 (hsa.trans (mstar_le _ _))
      _ = beta q ^ k * beta q ^ k := by rw [epow_add, epow_coe]
  rw [palin, hlen, wc_card_finset_fin, ← hN] at hsplit2
  have hoff := mul_le_mul_of_nonneg_left hm2
    (by positivity : (0 : ℝ) ≤ 2 ^ n * (2 ^ S.length * 2 ^ S.length) * (10 * q⁻¹))
  have hNl : piInner q ((schedKernel q S).mulVec (wcVChar q T)) ((schedKernel q S).mulVec (wcVChar q T)) -
      schedCharMat q (S.reverse ++ S) T T * wcGram q T T ≤
      2 ^ n * (2 ^ S.length * 2 ^ S.length) * (beta q ^ k * beta q ^ k) * (10 * q⁻¹) := by
    have := (abs_le.1 hsplit2).2
    linarith only [this, hoff]
  -- the diagonal entry
  have hMd := wc_M_le_cycFrom hq (S.reverse ++ S) T hTl
  rw [palin, hlen] at hMd
  have hcyc : epow (beta q) (wcCycFrom (S.reverse ++ S) T T) ≤ beta q ^ k * beta q ^ k * beta q := by
    calc epow (beta q) (wcCycFrom (S.reverse ++ S) T T) ≤ epow (beta q) (((2 * k : ℕ) : ℕ∞) + 1) :=
          epow_anti hβ0 hβ1 h2
      _ = beta q ^ k * beta q ^ k * beta q := by rw [epow_succ_eq, two_mul, pow_add]
  have hm := hMd.trans (mul_le_mul_of_nonneg_left hcyc (by positivity))
  rw [← wc_l2sq_eq_piInner, wc_l2sq_eq_piInner] at hcs
  exact closed_arith hb (by positivity) ha hs (by linarith only [hε]) hβ hdiag hxl hcs hg hg0
    hNl (abs_le.1 (wc_gram_abs_le hq4 T T)).2 (schedCharMat_nonneg hq _ T T) hm

/-! ## Theorem 2(b) -/

theorem wc_mstar_double (S : List (Gate n)) : mstar (S.reverse ++ S) = 2 * mstar S := by
  apply le_antisymm
  · cases hk : mstar S using ENat.recTopCoe with
    | top => simp
    | coe k =>
      obtain ⟨T, -, hT⟩ := wc_closed_wall S hk
      calc mstar (S.reverse ++ S) ≤ mstarFrom (S.reverse ++ S) T := mstar_le _ _
        _ ≤ wcCycFrom (S.reverse ++ S) T T := wc_mstarFrom_le_cycFrom _ _ _
        _ ≤ ((2 * k : ℕ) : ℕ∞) := hT
        _ = 2 * (k : ℕ∞) := by push_cast; rfl
  · have := mstarSuperadd n S.reverse S
    rwa [wc_mstar_reverse S, ← two_mul] at this

/-- **Theorem 2(b)**: `m*(S^rev S) = m*(S S^rev) = 2 m*(S)`. -/
theorem mstarDouble : MstarDouble := by
  intro n S _
  refine ⟨wc_mstar_double S, ?_⟩
  have := wc_mstar_double S.reverse
  rwa [List.reverse_reverse, wc_mstar_reverse] at this

end BlockEquilibration
