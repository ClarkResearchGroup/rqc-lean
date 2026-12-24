import StrongKDesign.Cells.Ladder
import StrongKDesign.Middle.CellCoherence
import StrongKDesign.Middle.MiddleWin
import StrongKDesign.Middle.PathGapPos
import StrongKDesign.Middle.SweepQSector
import StrongKDesign.MiddleArbRoute
import StrongKDesign.Middle.OrdinaryRoute

/-!
# Strong `k`-designs from consecutive sweeps of any connected graph

Proofs of `MiddleSweep` and `SweepDesignK` (`StrongKDesign/SweepStatement.lean`). A block of `N` consecutive graph
sweeps is one window of the class `Tiled N (GraphSweep G g)`: the gates before the block belong to the seed, and the
gates after it do not increase the error. On a large system the ordinary sectors come from
`secLe_ordinary_arb_logR`, the `Q` sectors from `qsecLe_sweep`, and the pair-removal levels from `cohStep_cells`; on a
small system the bound for arbitrary sweeps `middleGSweep_explicitR` is used. The strong `k`-design follows from the
interval layout `arb_blocks_win`.

## Main results

* `tiled_reverse`, `tiled_split`, `exists_tiled_blocks`: tilings of a gate list;
* `middleSweep_large`: the middle theorem under `SweepLarge`;
* **`middleSweep`** : `MiddleSweep`;
* **`sweepDesignK`** : `SweepDesignK`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ} {Pw : List (Edge n) → Prop}

/-! ## Tilings -/

theorem tiled_iff {N : ℕ} {B : List (Edge n)} :
    Tiled N Pw B ↔ ∃ L : List (List (Edge n)), L.length = N ∧ (∀ b ∈ L, Pw b) ∧ B = L.flatten := by
  constructor
  · rintro ⟨Bw, hB, rfl⟩
    refine ⟨List.ofFn Bw, List.length_ofFn, fun b hb => ?_, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact hB i
  · rintro ⟨L, rfl, hL, rfl⟩
    exact ⟨L.get, fun i => hL _ (List.get_mem L i), by rw [List.ofFn_get]⟩

theorem tiled_reverse (hrev : ∀ B, Pw B → Pw B.reverse) {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B) :
    Tiled N Pw B.reverse := by
  obtain ⟨L, rfl, hL, rfl⟩ := tiled_iff.1 h
  refine tiled_iff.2 ⟨(L.map List.reverse).reverse, by simp, fun b hb => ?_, List.reverse_flatten⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
  exact hrev _ (hL c hc)

theorem Tiled.mono {Pw' : List (Edge n) → Prop} {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B)
    (hP : ∀ B, Pw B → Pw' B) : Tiled N Pw' B := by
  obtain ⟨Bw, hB, rfl⟩ := h
  exact ⟨Bw, fun i => hP _ (hB i), rfl⟩

/-- Tiles that are all equal to `B₀`. -/
theorem tiled_const_iff {N : ℕ} {B₀ B : List (Edge n)} :
    Tiled N (fun C => C = B₀) B ↔ B = (List.replicate N B₀).flatten := by
  rw [tiled_iff]
  constructor
  · rintro ⟨L, hl, hL, rfl⟩
    rw [List.eq_replicate_iff.2 ⟨hl, hL⟩]
  · rintro rfl
    exact ⟨_, List.length_replicate, fun b hb => List.eq_of_mem_replicate hb, rfl⟩

theorem tiled_split {a b : ℕ} {B : List (Edge n)} (h : Tiled (a + b) Pw B) :
    ∃ B₁ B₂, B = B₁ ++ B₂ ∧ Tiled a Pw B₁ ∧ Tiled b Pw B₂ := by
  obtain ⟨L, hl, hL, rfl⟩ := tiled_iff.1 h
  refine ⟨(L.take a).flatten, (L.drop a).flatten, by rw [← List.flatten_append, List.take_append_drop],
    tiled_iff.2 ⟨_, by rw [List.length_take]; omega, fun b hb => hL b (List.mem_of_mem_take hb), rfl⟩,
    tiled_iff.2 ⟨_, by rw [List.length_drop]; omega, fun b hb => hL b (List.mem_of_mem_drop hb), rfl⟩⟩

theorem hasWindowsL_append_right {l : List (Edge n)} {R : ℕ} (y : List (Edge n)) (h : HasWindowsL l R Pw) :
    HasWindowsL (l ++ y) R Pw := by
  induction R generalizing l with
  | zero => exact hasWindowsL_zero _ _
  | succ R ih =>
    obtain ⟨x, B, z, hB, hz, rfl⟩ := hasWindowsL_succ.1 h
    exact hasWindowsL_succ.2 ⟨x, B, z ++ y, hB, ih hz, by simp only [List.append_assoc]⟩

/-- `N` tiles are `N` windows. -/
theorem hasWindowsL_of_tiled {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B) : HasWindowsL B N Pw := by
  obtain ⟨Bw, hB, rfl⟩ := h
  exact ⟨fun _ => [], Bw, hB, by simp⟩

/-- A tiled block inside a list is one window of the class `Tiled N Pw`. -/
theorem hasWindowsL_one_tiled {N : ℕ} {l : List (Edge n)} :
    HasWindowsL l 1 (Tiled N Pw) ↔ ∃ x B y, Tiled N Pw B ∧ l = x ++ (B ++ y) := by
  refine hasWindowsL_succ.trans ⟨?_, ?_⟩
  · rintro ⟨x, B, y, hB, -, h⟩
    exact ⟨x, B, y, hB, h⟩
  · rintro ⟨x, B, y, hB, h⟩
    exact ⟨x, B, y, hB, hasWindowsL_zero _ _, h⟩

/-- The `k = 2` input for windows with gaps gives the one for consecutive windows. -/
theorem K2Windows.tiled {R₂ : ℝ → ℝ} (h : K2Windows n q Pw R₂) : K2Tiled n q Pw R₂ :=
  fun ε' h0 h1 R M S hS hR => h ε' h0 h1 R M S ((hasWindows_iff S R Pw).2 (hasWindowsL_of_tiled hS)) hR

/-- A middle bound for a class of windows holds for every subclass. -/
theorem MiddleWinAt.anti {Pw' : List (Edge n) → Prop} {N : ℕ} {η : ℝ} (h : MiddleWinAt n q k Pw θ N η)
    (hP : ∀ B, Pw' B → Pw B) : MiddleWinAt n q k Pw' θ N η :=
  fun a b W T hW hT => h a b W T hW (hasWindows_mono hT hP)

/-- A middle bound for windows with arbitrary gaps gives one for a tiled block. -/
theorem MiddleWinAt.tiled {N : ℕ} {η : ℝ} (h : MiddleWinAt n q k Pw θ N η) :
    MiddleWinAt n q k (Tiled N Pw) θ 1 η := by
  intro a b W T hW hT
  obtain ⟨x, B, y, hB, hl⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff T 1 _).1 hT)
  refine h a b W T hW ((hasWindows_iff T N Pw).2 ?_)
  rw [hl]
  exact hasWindowsL_prepend x (hasWindowsL_append_right y (hasWindowsL_of_tiled hB))

/-- A block of `⌈j/2⌉ s_L + ⌊j/2⌋ s_M` tiles is `B 0 ++ ⋯ ++ B (j − 1)` with `s_L` tiles in `B i` for even `i` and
`s_M` tiles for odd `i`. -/
theorem exists_tiled_blocks (sL sM : ℕ) :
    ∀ (j : ℕ) (l : List (Edge n)), Tiled ((j + 1) / 2 * sL + j / 2 * sM) Pw l →
      ∃ B : ℕ → List (Edge n), l = (List.ofFn fun i : Fin j => B i).flatten ∧
        ∀ i, i < j → Tiled (if i % 2 = 0 then sL else sM) Pw (B i) := by
  intro j
  induction j with
  | zero =>
    rintro l ⟨Bw, -, rfl⟩
    refine ⟨fun _ => [], ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    have h0 : (0 + 1) / 2 * sL + 0 / 2 * sM = 0 := by simp
    have h1 : (List.ofFn Bw).length = 0 := by rw [List.length_ofFn, h0]
    rw [List.eq_nil_of_length_eq_zero h1]
    simp
  | succ j ih =>
    intro l h
    rw [blockCount_succ] at h
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := tiled_split h
    obtain ⟨B, rfl, hB⟩ := ih l₁ h₁
    refine ⟨fun i => if i < j then B i else l₂, ?_, fun i hi => ?_⟩
    · rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    · by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        exact hB i hij
      · have : i = j := by omega
        subst this
        simp only [lt_self_iff_false, ↓reduceIte]
        exact h₂

theorem winList_eq (Bs : ℕ → List (Edge n)) (N : ℕ) :
    winList Bs N = (List.ofFn fun i : Fin N => Bs i).flatten := by
  induction N with
  | zero => simp [winList]
  | succ N ih =>
    rw [winList, ih, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp

theorem graphSweep_reverse {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : GraphSweep G g B) :
    GraphSweep G g B.reverse :=
  ⟨h.1.reverse, fun e he => h.2 e (List.mem_reverse.1 he)⟩

/-- Gates after a list do not increase its entropy distance. -/
theorem EntropyLe.append_right {p p' : ℕ} {l : List (Edge n)} (h : EntropyLe n q p p' l θ) (l' : List (Edge n)) :
    EntropyLe n q p p' (l ++ l') θ :=
  (entropyLe_append_iff l l' θ).2 fun α _ _ ρ hρ hpd =>
    (Drel_haarCE_chanList_le p p' α l' (posSemidef_chanList p p' α l hρ.1)
      (by rw [trace_chanList]; exact hρ.2)).trans (h α ρ hρ hpd)

/-! ## The middle theorem -/

theorem one_le_gsNord (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    1 ≤ gsNord n q k g Δ θ := by
  have ht := midTmin_pos (k := k) hθ
  have ht2 := midTmin_le_half (k := k) hθ hθ2
  have hlq := half_le_log_q hq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (2 : ℝ) ≤ (k : ℝ) * n := by nlinarith
  have hx : (2 : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) * Real.log q := by nlinarith
  have hlog : 0 < Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ ht]
    linarith
  have hc : 0 ≤ 66 * gsCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (by norm_num) (pfCpath_nonneg (by omega) hΔ)) arbPsweep_nonneg
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (mul_pos (by linarith) hlog)).ne'

/-- **The middle theorem on a large system.** `gsN` consecutive sweeps of a connected graph bring every sector within
`θ`, with seed accuracy `gsEta`. -/
theorem middleSweep_large (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hL : SweepLarge n q k g Δ θ) :
    MiddleWinAt n q k (Tiled (gsN n q k g Δ θ) (GraphSweep G g)) θ 1 (gsEta n q k g Δ θ) := by
  classical
  have hrev : ∀ B, Tiled (gsN n q k g Δ θ) (GraphSweep G g) B → Tiled (gsN n q k g Δ θ) (GraphSweep G g) B.reverse :=
    fun B hB => tiled_reverse (Pw := GraphSweep G g) (fun _ h => graphSweep_reverse h) hB
  refine middleWinAt_of_entropy hrev hθ.le fun l hl b W hW p p' hpk => ?_
  obtain ⟨x, B, y, ⟨Bw, hBw, rfl⟩, rfl⟩ := hasWindowsL_one_tiled.1 hl
  set N₀ := max (gsNord n q k g Δ θ) (gsNQ n q k g Δ θ) with hN₀
  have h1N₀ : 1 ≤ N₀ := (one_le_gsNord hq (by omega) hn hΔ hθ hθ2).trans (le_max_left _ _)
  have hN₀N : N₀ ≤ gsN n q k g Δ θ := Nat.le_add_right _ _
  -- the sweeps, continued by the last one
  let Bs : ℕ → List (Edge n) := fun t => Bw ⟨min t (gsN n q k g Δ θ - 1), by omega⟩
  have hBs : ∀ t, GraphSweep G g (Bs t) := fun t => hBw _
  let S : SweepSeq n g := ⟨Bs, fun _ => [], fun t => (hBs t).1.1⟩
  have hSl : ∀ s, S.list s = winList Bs s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [SweepSeq.list_succ, ih, winList]; simp only [S, List.append_nil]
  have hBB : (List.ofFn Bw).flatten = S.list (gsN n q k g Δ θ) := by
    rw [hSl, winList_eq]
    congr 2
    funext i
    simp only [Bs]
    congr 1
    exact Fin.ext (by have := i.2; simp only; omega)
  have hl' : List.ofFn W ++ (x ++ ((List.ofFn Bw).flatten ++ y)) =
      List.ofFn (cat W x.get) ++ S.list (gsN n q k g Δ θ) ++ y := by
    rw [hBB, show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get,
      List.ofFn_get]
    simp only [List.append_assoc]
  rw [hl']
  refine EntropyLe.append_right ?_ y
  have hW' : MErrLe (q := q) (cat W x.get) (gsEta n q k g Δ θ) := mErrLe_cat_right W x.get hW
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  have hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s →
      SecLe n q p p' (List.ofFn (cat W x.get) ++ S.list s) (midTmin k θ) := fun p p' hs hpk s hs' =>
    secLe_ordinary_arb_logR hq (by omega) hn hΔ hgap hs hpk (midTmin_pos hθ) _ S
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hs' : ((gsNord n q k g Δ θ : ℕ) : ℝ) ≤ s))
  by_cases hs : p = 0 ∨ p' = 0
  · exact (hord p p' hs hpk _ hN₀N).mono hT
  · refine entropyLe_mixed_of_cohStep (lvlAc_nonneg hΔ) hθ hθ2 _ S hord ?_ ?_ (by omega) (by omega) hpk le_rfl
    · intro r r' hrk s hs'
      rw [hSl]
      exact qsecLe_sweep hq hk hΔ hgap hθ hconn hrk hL.1 _ (mErrLe_mono hW' (min_le_left _ _)) hBs
        ((le_max_right _ _).trans hs') (h1N₀.trans hs')
    · intro r r' hrk s _
      exact cohStep_cells hq hn hθ hθ2 hΔ hgap hL.2 hrk _ (mErrLe_mono hW' (min_le_right _ _)) (S.list s)
        (S.isGSweep s)

/-- **The middle theorem for every `n ≥ 2`**, for a lower bound `Δ` on the path gap. -/
theorem middleSweep_explicit (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hg : 1 ≤ g) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    MiddleWinAt n q k (Tiled (gsNmid n q k g Δ θ) (GraphSweep G g)) θ 1 (gsEtaMid n q k g Δ θ) := by
  unfold gsNmid gsEtaMid
  by_cases hL : SweepLarge n q k g Δ θ
  · simp only [hL, ↓reduceIte]
    exact middleSweep_large hq hk hn hΔ hgap hθ hθ2 hconn hL
  · simp only [hL, ↓reduceIte]
    exact ((middleGSweep_explicitR (n := n) (g := g) hΔ hgap).middleWinAt hn hq hg hθ hθ2
      (fun _ hB => hB.1.1)).tiled

/-- **`MiddleSweep` holds.** -/
theorem middleSweep : MiddleSweep := fun _ q k _ _ _ hn hq hg hk hθ hθ2 hconn =>
  middleSweep_explicit hq hk hn hg (pathGap_pos hq (by omega)) (pathGapGe_pathGap q k) hθ hθ2 hconn

/-! ## The strong `k`-design -/

theorem gsEta_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) : 0 < gsEta n q k g Δ θ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ht := midTmin_pos (k := k) hθ
  have hP : (0 : ℝ) < ((k ^ 2 / 4 : ℕ) : ℝ) := by
    have : 1 ≤ k ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    exact_mod_cast this
  refine lt_min ?_ ?_
  · unfold gsEtaQ
    positivity
  · unfold etaLvl
    positivity

theorem gsEtaMid_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) : 0 < gsEtaMid n q k g Δ θ := by
  unfold gsEtaMid
  split_ifs
  · exact gsEta_pos hq hk hθ
  · have hlog := half_le_log_q hq
    have hl : 0 < Real.log q := by linarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold etaArb
    positivity

/-- The middle target `kTheta 136 ε k` is in `(0, 1/2]`. -/
theorem kTheta_mem {ε : ℝ} (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < kTheta 136 ε k ∧ kTheta 136 ε k ≤ 1 / 2 := by
  -- `hk` is not needed (for `k ≤ 3` the exponent is 1); kept because `kTheta` is used only for `k ≥ 3`.
  have _hk := hk
  unfold kTheta
  have hx1 : ε / 136 ≤ 1 / 136 := by linarith
  have hp : (ε / 136) ^ 2 ^ (k - 3) ≤ ε / 136 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  exact ⟨by positivity, by linarith⟩

/-- **`SweepDesignK` holds.** The interval layout: `k − 1` blocks of `⌈R₂⌉` sweeps, each a strong 2-design and a
seed, separated by `k − 2` blocks of `gsNmid` sweeps. -/
theorem sweepDesignK : SweepDesignK := by
  intro n q k g ε G Pw R₂ R M S hn hq hg hk hε0 hε1 hconn hPw hK2 hS hR
  have hk2 : 2 ≤ k := by omega
  have hθ := kTheta_mem hk hε0 hε1
  have hη : 0 < gsEtaMid n q k g (pathGap q k) (kTheta 136 ε k) := gsEtaMid_pos hq hk2 hn hθ.1
  obtain ⟨hT0, hT1⟩ := kEpsTwo_mem (κ := 136) (k := k) le_rfl hε0 hε1
  have hE0 := lt_min hT0 hη
  have hE1 := (min_le_left (kEpsTwo 136 ε k) (gsEtaMid n q k g (pathGap q k) (kTheta 136 ε k))).trans hT1
  unfold sweepR at hR
  set sL := ⌈R₂ (min (kEpsTwo 136 ε k) (gsEtaMid n q k g (pathGap q k) (kTheta 136 ε k)))⌉₊
  set sM := gsNmid n q k g (pathGap q k) (kTheta 136 ε k)
  obtain ⟨x, l, y, hl, hSl⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff S 1 _).1 hS)
  have hc : (2 * k - 3 + 1) / 2 * sL + (2 * k - 3) / 2 * sM = (k - 1) * sL + (k - 2) * sM := by
    rw [show (2 * k - 3 + 1) / 2 = k - 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega]
  rw [← Nat.add_sub_cancel' hR] at hl
  obtain ⟨l₁, l₂, rfl, h₁, -⟩ := tiled_split hl
  rw [← hc] at h₁
  obtain ⟨B, rfl, hB⟩ := exists_tiled_blocks sL sM (2 * k - 3) l₁ h₁
  refine arb_blocks_win B x (l₂ ++ y) S hk le_rfl hε0 hε1
    ((middleSweep n q k g _ G hn hq hg hk2 hθ.1 hθ.2 hconn).anti fun _ h => Tiled.mono h hPw) (fun i hi => ?_) (fun i hi => ?_) ?_
  · have hw := hB (2 * i) (by omega)
    simp only [show 2 * i % 2 = 0 by omega, ↓reduceIte] at hw
    have h2 := hK2 _ hE0 hE1 _ _ (B (2 * i)).get (by rwa [List.ofFn_get]) (Nat.le_ceil _)
    exact ⟨sErrLe_mono h2.1 (min_le_left _ _), mErrLe_mono h2.2 (min_le_right _ _)⟩
  · have hw := hB (2 * i + 1) (by omega)
    simp only [show (2 * i + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte] at hw
    exact (hasWindows_get_iff _ _ _).2 (hasWindowsL_one_tiled.2 ⟨[], _, [], hw, by simp⟩)
  · rw [hSl]; simp only [List.append_assoc]

end StrongKDesign

end
