import Architectures.Expander.BlockMiddle.Assembly
import Architectures.Expander.TileTree
import Architectures.CompleteGraph.Seed
import Architectures.CompleteGraph.PathCover
import StrongKDesign.Rows.Expander
import StrongKDesign.Middle.PathGapSanity

/-!
# Strong `k`-designs in single-logarithmic depth on expanders and on the complete graph: proofs

Proofs of `ExpanderKDesignLogGap` and `CompleteKDesignLogGap` (`StrongKDesign/ExpanderLogStatement.lean`). With
`θ = kTheta 136 ε k` and `v = elV n k θ`: the seed has `s₂ ≤ v` and `m ≤ v` (on expanders, `⌈expanderR₂⌉₊` copies of
one sweep of `G` in at most `2D − 1` matching layers; on `K_n`, `exists_completeSeed`), and `v ≤ ε₂` since
`θ² = 34 ε₂`. The middle is the block middle of a tile tree with tiles of `ℓ = elEll n q k θ` sites
(`exists_expanderTileTree`, `pathTileTree`) and `elSweeps` sweeps per block (`tileMiddle`), or a single block of all
sites if `n < ℓ` (`singleMiddle`). `ladder_layers` assembles `k − 1` seeds and `k − 2` middles.

## Main results

* `kTheta_facts`, `elV_pos`, `elV_le_one`, `inv_qpow_elEll_le`: the constants.
* `localApprox_elSweeps`: `elSweeps` sweeps of a block of at most `b` sites have local accuracy `θ/(4(k + 1)n)`.
* **`expanderKDesignLogGap : ExpanderKDesignLogGap`**, **`completeKDesignLogGap : CompleteKDesignLogGap`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Constants -/

/-- `θ = kTheta 136 ε k` is in `(0, 1/2]`, and `elV n k θ ≤ ε₂` (as `θ² = 34 ε₂`). -/
theorem kTheta_facts {ε : ℝ} {k : ℕ} (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < kTheta 136 ε k ∧ kTheta 136 ε k ≤ 1 / 2 ∧
      ∀ n : ℕ, 1 ≤ n → elV n k (kTheta 136 ε k) ≤ kEpsTwo 136 ε k := by
  have hx0 : 0 ≤ ε / 136 := by positivity
  have hx1 : ε / 136 ≤ 1 / 136 := by linarith
  have hyx : (ε / 136) ^ 2 ^ (k - 3) ≤ ε / 136 := pow_le_of_le_one hx0 (by linarith) (by positivity)
  have hy0 : 0 < (ε / 136) ^ 2 ^ (k - 3) := by positivity
  have hθ : kTheta 136 ε k = 68 * (ε / 136) ^ 2 ^ (k - 3) := by rw [kTheta]; ring
  have hE : kEpsTwo 136 ε k = 136 * ((ε / 136) ^ 2 ^ (k - 3)) ^ 2 := by
    rw [kEpsTwo, ← pow_mul, show k - 2 = (k - 3) + 1 by omega, pow_succ]
  refine ⟨by rw [hθ]; positivity, by rw [hθ]; linarith, fun n hn => ?_⟩
  rw [hθ, hE, elV]
  generalize (ε / 136) ^ 2 ^ (k - 3) = y at hy0 ⊢
  have hk0 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : 1 ≤ (k : ℝ) ^ 4 * n := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hP (sq_nonneg y)]

theorem elV_pos {n k : ℕ} {θ : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hθ : 0 < θ) : 0 < elV n k θ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [elV]; positivity

theorem elV_le_one {n k : ℕ} {θ : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    elV n k θ ≤ 1 := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk)
  rw [elV, div_le_one (by positivity)]
  nlinarith

/-- The tile scale: `q^{−ℓ} ≤ elV` for `ℓ = elEll n q k θ`. -/
theorem inv_qpow_elEll_le {n q k : ℕ} {θ : ℝ} (hq : 2 ≤ q) (hv : 0 < elV n k θ) :
    ((q : ℝ) ^ elEll n q k θ)⁻¹ ≤ elV n k θ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : ⌈Real.logb q (1 / elV n k θ)⌉₊ ≤ elEll n q k θ := le_max_right _ _
  have hx : Real.logb q (1 / elV n k θ) ≤ (elEll n q k θ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have h1 : 1 / elV n k θ ≤ (q : ℝ) ^ elEll n q k θ := by
    calc 1 / elV n k θ = (q : ℝ) ^ Real.logb q (1 / elV n k θ) :=
          (Real.rpow_logb (by linarith) hq1.ne' (by positivity)).symm
      _ ≤ (q : ℝ) ^ (elEll n q k θ : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le hx
      _ = _ := Real.rpow_natCast _ _
  rw [inv_le_comm₀ (by positivity) hv]
  simpa [one_div] using h1

/-- `elSweeps` sweeps of a block of at most `b` sites approximate its twirl to `θ / (4 (k + 1) n)`. -/
theorem localApprox_elSweeps {n q k g b : ℕ} {Δ θ : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hg : 1 ≤ g) (hθ : 0 < θ) (B : Finset (Fin n)) (hB : 2 ≤ B.card) (hBb : B.card ≤ b)
    (T : List (Edge n)) (hT : IsBlockSweep g B T) :
    LocalApprox q k B (List.replicate (elSweeps n q k b g Δ θ) T).flatten (θ / (4 * (k + 1) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (localApprox_sweeps hq hΔ hgap hg B hB T hT _).mono
    (localErr_le_of_sweeps (by omega) hΔ hg (by positivity) ?_)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hc : 0 < Real.log (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2)) :=
    Real.log_pos (by linarith [show 0 < Δ ^ 2 / (2 * (g : ℝ) ^ 2) by positivity])
  unfold elSweeps
  refine le_trans ?_ (Nat.le_ceil _)
  rw [one_div_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hbb : (B.card : ℝ) ≤ b := by exact_mod_cast hBb
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hbb (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hk0) hlq)]

theorem card_tile_le_block (C : TileTree n) (i : Fin C.t) : (C.tile i).card ≤ (C.block i).card := by
  unfold TileTree.block
  exact Finset.card_le_card Finset.subset_union_left

/-! ## Expanders -/

/-- **Theorem 1.1 on expanders, `k ≥ 3`, given the path gap and Win's criterion.** -/
theorem expanderKDesignLogGap : ExpanderKDesignLogGap := by
  intro hWin n q k D h ε G _ hn hq hk hD2 hh hε0 hε1 hΔ hconn hdeg hexp
  obtain ⟨hθ0, hθ2, hvE⟩ := kTheta_facts hk hε0 hε1
  have hv0 : 0 < elV n k (kTheta 136 ε k) := elV_pos (by omega) (by omega) hθ0
  have hv1 : elV n k (kTheta 136 ε k) ≤ 1 := elV_le_one (by omega) (by omega) hθ0 hθ2
  have hD : DegLe G D := hdeg
  have hexp' : EdgeExpansion G h := fun A h1 h2 => by
    have e : edgeBoundary G A = (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 := by
      ext p; simp [edgeBoundary, Finset.mem_product, and_assoc]
    rw [e]; exact hexp A h1 h2
  -- the seed
  obtain ⟨lay, hlay, hpw, hadj, hsw⟩ := expanderSweep_layers hD (by omega) hconn hexp'
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hw0 : 0 < h / (2 * (2 * (D : ℝ) - 1)) := div_pos hh (by linarith)
  have hw1 := wallExpansion_le_one hD (by omega) hexp' hn
  set R := ⌈expanderR₂ n q (h / (2 * (2 * (D : ℝ) - 1))) (elV n k (kTheta 136 ε k))⌉₊ with hRdef
  set S := (List.replicate R lay).flatten with hSdef
  have hSwin : HasWindows S.flatten.get R (ExpanderSweep n (2 * D - 2) (h / (2 * (2 * (D : ℝ) - 1)))) := by
    rw [hasWindows_get_iff]
    refine ⟨fun _ => [], fun _ => lay.flatten, fun _ => hsw, ?_⟩
    simp only [List.append_nil, List.ofFn_const, List.nil_append]
    rw [hSdef, flatten_flatten_replicate]
  obtain ⟨hS2, hSm⟩ := k2Windows_expander hn hq hw0 hw1 _ hv0 hv1 R _ S.flatten.get hSwin (Nat.le_ceil _)
  have hSmatch : ∀ L ∈ S, IsMatchingLayer G L := fun L hL => by
    obtain ⟨L', hL', hL⟩ := List.mem_flatten.1 hL
    rw [List.eq_of_mem_replicate hL'] at hL
    exact ⟨hadj L hL, hpw L hL⟩
  have hSlen : S.length ≤ (2 * D - 1) * R := by
    rw [hSdef, length_flatten_replicate, mul_comm]
    exact Nat.mul_le_mul_right _ hlay
  -- the middle
  have hℓ2 : 2 ≤ elEll n q k (kTheta 136 ε k) := le_max_left _ _
  have hg : 1 ≤ 2 * D - 2 := by omega
  have hδ : kTheta 136 ε k / (4 * (k + 1) * n) ≤ kTheta 136 ε k := by
    refine div_le_self hθ0.le ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  set s := elSweeps n q k ((expR D h + 1) * (D + 1) * elEll n q k (kTheta 136 ε k)) (2 * D - 2) (pathGap q k)
    (kTheta 136 ε k) with hsdef
  have hmid : ∃ M : List (List (Edge n)), M.length ≤ 2 * (s * (2 * D - 1)) ∧ (∀ L ∈ M, IsMatchingLayer G L) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawAvg (q := q) (cat W M.flatten.get)) k (kTheta 136 ε k)) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawInvAvg (q := q) (cat M.flatten.get W)) k (kTheta 136 ε k)) := by
    by_cases hℓn : elEll n q k (kTheta 136 ε k) ≤ n
    · obtain ⟨C, hCℓ, hCb, hCs⟩ := exists_expanderTileTree hWin hconn hD2 hD hh hexp' (by omega) hℓn
      choose lay' hlen' hpw' hadj' hsw' hsw'' using hCs
      have hB2 : ∀ i, 2 ≤ (C.block i).card := fun i => (hℓ2.trans (hCℓ i)).trans (card_tile_le_block C i)
      refine tileMiddle hq (by omega) hn hθ0 hθ2 G C _ hCℓ (inv_qpow_elEll_le hq hv0) (2 * D - 1) s
        (fun i => padLayers (2 * D - 1) (lay' i)) (fun i => length_padLayers (hlen' i)) ?_ ?_ ?_ ?_
      · intro i L hL
        rcases mem_padLayers hL with hL | rfl
        · exact ⟨hadj' i L hL, hpw' i L hL⟩
        · exact isMatchingLayer_nil G
      · intro i e he
        rw [flatten_padLayers] at he
        exact (hsw' i).1 e he
      · intro i
        rw [flatten_padLayers]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) hg hθ0 _ (hB2 i) (hCb i) _ (hsw' i)
      · intro i
        rw [flatten_padLayers]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) hg hθ0 _ (hB2 i) (hCb i) _ (hsw'' i)
    · have hcU : ConnIn G Finset.univ := fun x _ y _ =>
        (hconn.preconnected x y).mono fun a b hab => ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩
      obtain ⟨lay0, hlen0, hpw0, hadj0, hsw0, hsw0'⟩ := exists_blockSweep_layers hD2 hD hcU
      have hU2 : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
      have hUb : (Finset.univ : Finset (Fin n)).card ≤ (expR D h + 1) * (D + 1) * elEll n q k (kTheta 136 ε k) := by
        simp only [Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ (expR D h + 1) * (D + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      refine singleMiddle G hδ (2 * D - 1) s (padLayers (2 * D - 1) lay0) (length_padLayers hlen0) ?_ ?_ ?_
      · intro L hL
        rcases mem_padLayers hL with hL | rfl
        · exact ⟨hadj0 L hL, hpw0 L hL⟩
        · exact isMatchingLayer_nil G
      · rw [flatten_padLayers]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) hg hθ0 _ hU2 hUb _ hsw0
      · rw [flatten_padLayers]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) hg hθ0 _ hU2 hUb _ hsw0'
  obtain ⟨M, hMlen, hMmatch, hfwd, hinv⟩ := hmid
  obtain ⟨layers, h1, h2, h3⟩ := ladder_layers G hk hε0 hε1 S M hSmatch hMmatch
    (sErrLe_mono hS2 (hvE n (by omega))) (hfwd _ hSm) (hinv _ hSm) hSlen hMlen
  refine ⟨layers, h1, h2.trans (le_of_eq ?_), h3⟩
  unfold expDepth
  ring

/-! ## The complete graph -/

theorem isMatchingLayer_top {l : List (Edge n)} (h : l.Pairwise fun e f => ¬ Touches e f) :
    IsMatchingLayer ⊤ l :=
  ⟨fun e _ => (SimpleGraph.top_adj _ _).2 e.2, h⟩

theorem flatten_pathPair (n a b : ℕ) : [pathEven n a b, pathOdd n a b].flatten = pathSweep n a b := by
  simp [pathSweep]

theorem mem_pathPair {a b : ℕ} {L : List (Edge n)} (hL : L ∈ [pathEven n a b, pathOdd n a b]) :
    IsMatchingLayer ⊤ L := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact isMatchingLayer_top (pathEven_pairwise a b)
  · exact isMatchingLayer_top (pathOdd_pairwise a b)

/-- **Theorem 1.1 on the complete graph, `k ≥ 3`, given the path gap.** -/
theorem completeKDesignLogGap : CompleteKDesignLogGap := by
  intro n q k ε hn hq hk hε0 hε1 hΔ
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hθ0, hθ2, hvE⟩ := kTheta_facts hk hε0 hε1
  have hv0 : 0 < elV n k (kTheta 136 ε k) := elV_pos (by omega) (by omega) hθ0
  have hv1 : elV n k (kTheta 136 ε k) ≤ 1 := elV_le_one (by omega) (by omega) hθ0 hθ2
  obtain ⟨S, hSlen, hSpw, hS2, hSm⟩ := exists_completeSeed (q := q) hq hn hv0 hv1
  have hSmatch : ∀ L ∈ S, IsMatchingLayer ⊤ L := fun L hL => isMatchingLayer_top (hSpw L hL)
  have hSlen' : S.length ≤ knSeedDepth n q (elV n k (kTheta 136 ε k)) := hSlen
  have hℓ2 : 2 ≤ elEll n q k (kTheta 136 ε k) := le_max_left _ _
  have hδ : kTheta 136 ε k / (4 * (k + 1) * n) ≤ kTheta 136 ε k := by
    refine div_le_self hθ0.le ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  set s := elSweeps n q k (3 * elEll n q k (kTheta 136 ε k)) 2 (pathGap q k) (kTheta 136 ε k) with hsdef
  have hmid : ∃ M : List (List (Edge n)), M.length ≤ 2 * (s * 2) ∧ (∀ L ∈ M, IsMatchingLayer ⊤ L) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawAvg (q := q) (cat W M.flatten.get)) k (kTheta 136 ε k)) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawInvAvg (q := q) (cat M.flatten.get W)) k (kTheta 136 ε k)) := by
    by_cases hℓn : elEll n q k (kTheta 136 ε k) ≤ n
    · have hiv := fun i => pathTileTree_block_interval (n := n) hℓ2 i
      choose a b hb hblk hab3 hab2 using hiv
      have hcard : ∀ i, 2 ≤ (ivl n (a i) (b i)).card ∧ (ivl n (a i) (b i)).card ≤ 3 * elEll n q k (kTheta 136 ε k) :=
        fun i => by rw [card_ivl (hb i)]; exact ⟨hab2 i hn, hab3 i⟩
      refine tileMiddle hq (by omega) hn hθ0 hθ2 ⊤ (pathTileTree n (elEll n q k (kTheta 136 ε k))) _
        (pathTileTree_tile_card_ge (by omega) hℓn) (inv_qpow_elEll_le hq hv0) 2 s
        (fun i => [pathEven n (a i) (b i), pathOdd n (a i) (b i)]) (fun i => rfl) ?_ ?_ ?_ ?_
      · intro i L hL
        exact mem_pathPair hL
      · intro i e he
        rw [flatten_pathPair] at he
        rw [hblk i]
        exact (pathSweep_isBlockSweep (hb i)).1 e he
      · intro i
        rw [flatten_pathPair, hblk i]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ (hcard i).1
          (hcard i).2 _ (pathSweep_isBlockSweep (hb i))
      · intro i
        rw [flatten_pathPair, hblk i]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ (hcard i).1
          (hcard i).2 _ (pathSweep_reverse_isBlockSweep (hb i))
    · have hu : (Finset.univ : Finset (Fin n)) = ivl n 0 n := by
        ext x; simp [mem_ivl]
      have hcard : 2 ≤ (ivl n 0 n).card ∧ (ivl n 0 n).card ≤ 3 * elEll n q k (kTheta 136 ε k) := by
        rw [card_ivl le_rfl]; omega
      refine singleMiddle ⊤ hδ 2 s [pathEven n 0 n, pathOdd n 0 n] rfl (fun L hL => mem_pathPair hL) ?_ ?_
      · rw [flatten_pathPair, hu]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ hcard.1 hcard.2 _
          (pathSweep_isBlockSweep le_rfl)
      · rw [flatten_pathPair, hu]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ hcard.1 hcard.2 _
          (pathSweep_reverse_isBlockSweep le_rfl)
  obtain ⟨M, hMlen, hMmatch, hfwd, hinv⟩ := hmid
  obtain ⟨layers, h1, h2, h3⟩ := ladder_layers ⊤ hk hε0 hε1 S M hSmatch hMmatch
    (sErrLe_mono hS2 (hvE n (by omega))) (hfwd _ hSm) (hinv _ hSm) hSlen' hMlen
  refine ⟨layers, h1, h2.trans (le_of_eq ?_), h3⟩
  unfold knDepth
  ring

end StrongKDesign
