import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.TwoCopies.SupportCoupling.Criterion
import Misc.Designs.Sharpenings.GridSpeed.Particle
import Misc.Designs.Sharpenings.GridSpeed.Statement

/-!
# Strong 2-designs from brickwork on the grid at the speed of one particle

Proof of `GridSpeedTwoDesign`. The grid is cut into boxes whose sides are at least `w = 2 h + 2` and less than `2 w`,
with `h` of order `log (2n/ε)`. The chain from one site has a particle in a given box after depth about `D L / v`
(`miss_le_sum_farProb`), and `R` of order `(4 h)^D log (2n/ε)` further periods remove the rest (`siteLag_le_of_tiles`).

## Main results

* `connects_tile`, `card_tile_le`: the boxes.
* `siteLag_brick_le`: the bound of the support coupling with free parameters.
* `gridSpeedTwoDesign`.
-/

open Finset Real

noncomputable section

namespace StrongDesign.GridSpeed

open Coins GridDBrick BrickworkSpeed

variable {n q L D : ℕ}

/-! ## Boxes -/

/-- The index of the interval of `X`: the intervals `[k w, (k + 1) w)`, the last one extended to `L`. -/
def tl (w L X : ℕ) : ℕ := min (X / w) (L / w - 1)

theorem tl_mono (w L : ℕ) {X Y : ℕ} (h : X ≤ Y) : tl w L X ≤ tl w L Y :=
  min_le_min_right _ (Nat.div_le_div_right h)

theorem tl_range {w X : ℕ} (hw : 0 < w) (hX : X < L) : tl w L X * w ≤ X ∧ X < tl w L X * w + 2 * w := by
  have a1 := Nat.div_mul_le_self X w
  have a2 := Nat.lt_div_mul_add (a := X) hw
  have b2 := Nat.lt_div_mul_add (a := L) hw
  unfold tl
  rcases le_total (X / w) (L / w - 1) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]
    have h1 := Nat.mul_le_mul_right w h
    have h2 := Nat.mul_le_mul_right w (show L / w ≤ L / w - 1 + 1 by omega)
    rw [add_mul, one_mul] at h2
    omega

theorem tl_add_one_mul_le {w : ℕ} (hw : 0 < w) (hL : w ≤ L) (X : ℕ) : (tl w L X + 1) * w ≤ L := by
  have h1 : 1 ≤ L / w := (Nat.one_le_div_iff hw).2 hL
  have h2 : tl w L X ≤ L / w - 1 := min_le_right _ _
  exact (Nat.mul_le_mul_right w (by omega : tl w L X + 1 ≤ L / w)).trans (Nat.div_mul_le_self L w)

theorem tl_eq {w k Y : ℕ} (hw : 0 < w) (hk : (k + 1) * w ≤ L) (h1 : k * w ≤ Y) (h2 : Y < k * w + w) :
    tl w L Y = k := by
  have h3 : Y / w = k := Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
  have h4 : k + 1 ≤ L / w := (Nat.le_div_iff_mul_le hw).2 hk
  unfold tl
  rw [h3]
  exact min_eq_left (by omega)

/-- The box of a site. -/
def tile (w : ℕ) (x : Fin (L ^ D)) : Fin D → ℕ := fun i => tl w L (dig x i)

theorem dig_injective : Function.Injective (dig : Fin (L ^ D) → Fin D → ℕ) := fun x y h =>
  finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext (by rw [← dig_eq, ← dig_eq, h]))

theorem card_tile_le {w : ℕ} (hw : 0 < w) (x : Fin (L ^ D)) :
    (univ.filter fun y : Fin (L ^ D) => tile w y = tile w x).card ≤ (2 * w) ^ D := by
  calc _ ≤ (Fintype.piFinset fun i => Ico (tile w x i * w) (tile w x i * w + 2 * w)).card := by
        refine card_le_card_of_injOn dig (fun y hy => ?_) dig_injective.injOn
        have hy' := (mem_filter.1 (mem_coe.1 hy)).2
        refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
        have h := tl_range hw (dig_lt y i)
        rw [← hy', mem_Ico]
        exact h
    _ = (2 * w) ^ D := by simp [Fintype.card_piFinset]

/-- A window of the grid connects every box: change the coordinates one after the other. -/
theorem connects_tile {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) (w : ℕ) : Connects (tile w) B := by
  classical
  intro V x hx y hy hxy
  set E := finFunctionFinEquiv (m := L) (n := D) with hE
  set X := E.symm x with hX
  set Y := E.symm y with hY
  set g : Finset (Fin D) → Fin D → Fin L := fun s j => if j ∈ s then Y j else X j with hg
  have hdig : ∀ (f : Fin D → Fin L) j, dig (E f) j = f j := fun f j => by
    rw [dig_eq, ← hE, Equiv.symm_apply_apply]
  have htl : ∀ j, tl w L (Y j) = tl w L (X j) := fun j => by
    have := congrFun hxy j
    unfold tile at this
    rwa [dig_eq, dig_eq] at this
  obtain ⟨s, i, hi, h1, h2⟩ : ∃ s i, i ∉ s ∧ E (g s) ∈ V ∧ E (g (insert i s)) ∉ V := by
    by_contra h
    push Not at h
    have hall : ∀ s, E (g s) ∈ V := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa [hg, hX] using hx
      | insert i s hi ih => exact h s i hi ih
    exact hy (by simpa [hg, hY] using hall univ)
  let p : ℕ → Prop := fun k => ∃ hk : k < L, E (Function.update (g s) i ⟨k, hk⟩) ∈ V
  have hp : ∀ (k : ℕ) (hk : k < L), p k ↔ E (Function.update (g s) i ⟨k, hk⟩) ∈ V :=
    fun k hk => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hk, h⟩⟩
  have pX : p (X i) := by
    refine (hp _ (X i).2).2 ?_
    rwa [show (⟨(X i).1, (X i).2⟩ : Fin L) = g s i by simp [hg, hi], Function.update_eq_self]
  have pY : ¬ p (Y i) := by
    rw [hp _ (Y i).2]
    have : Function.update (g s) i (⟨(Y i).1, (Y i).2⟩ : Fin L) = g (insert i s) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hg]
      · simp [hg, hj]
    rwa [this]
  obtain ⟨k, hk, hkt, hkt', hpk⟩ : ∃ k, k + 1 < L ∧ tl w L k = tl w L (X i) ∧ tl w L (k + 1) = tl w L (X i) ∧
      ¬ (p k ↔ p (k + 1)) := by
    have hXi := (X i).2
    have hYi := (Y i).2
    have hti := htl i
    rcases le_total (X i).1 (Y i).1 with hle | hle
    · obtain ⟨k, k1, k2, k3⟩ := Grid.exists_change p hle fun h => pY (h.1 pX)
      have a1 := tl_mono w L k1
      have a2 := tl_mono w L (show k ≤ k + 1 by omega)
      have a3 := tl_mono w L (show k + 1 ≤ (Y i).1 by omega)
      exact ⟨k, by omega, by omega, by omega, k3⟩
    · obtain ⟨k, k1, k2, k3⟩ := Grid.exists_change p hle fun h => pY (h.2 pX)
      have a1 := tl_mono w L k1
      have a2 := tl_mono w L (show k ≤ k + 1 by omega)
      have a3 := tl_mono w L (show k + 1 ≤ (X i).1 by omega)
      exact ⟨k, by omega, by omega, by omega, k3⟩
  rw [hp k (by omega), hp (k + 1) hk] at hpk
  set z := E (Function.update (g s) i ⟨k, by omega⟩) with hz
  set z' := E (Function.update (g s) i ⟨k + 1, hk⟩) with hz'
  have htile : ∀ (v : Fin L), tl w L v = tl w L (X i) → tile w (E (Function.update (g s) i v)) = tile w x := by
    intro v hv
    funext j
    unfold tile
    rw [hdig, dig_eq x j]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hv
    · rw [Function.update_of_ne hj]
      simp only [hg]
      split_ifs
      · exact htl j
      · rfl
  have hadj : gridDAdj L D z z' := by
    rw [GridD.gridDAdj_iff, hz, hz', ← hE, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨i, fun j hj => by simp [Function.update_of_ne hj], Or.inl (by simp)⟩
  have tz : tile w z = tile w x := htile _ hkt
  have tz' : tile w z' = tile w x := htile _ hkt'
  obtain ⟨e, he, hes⟩ := hB.2 z z' hadj
  refine ⟨e, he, ?_⟩
  unfold edgeSym at hes
  unfold IsConflict
  rcases Sym2.eq_iff.1 hes with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
    exact ⟨by tauto, tz, tz'⟩
  · rw [a, b]
    exact ⟨by tauto, tz', tz⟩

/-! ## The support coupling of the brickwork -/

theorem isGridDWindow_layers {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {G : ℕ → List (Edge (L ^ D))}
    (hG : ∀ t, IsBrick (σ t) (G t)) (j : ℕ) :
    IsGridDWindow L D ((List.range' (2 * D * j) (2 * D)).flatMap G) := by
  have h := isGridDWindow_period (L := L) hσ j
  have hmem : ∀ e, e ∈ (List.range' (2 * D * j) (2 * D)).flatMap G ↔ e ∈ period L D σ j := fun e => by
    simp only [period, List.mem_flatMap, (hG _).2]
  exact ⟨fun e he => h.1 e ((hmem e).1 he), fun x y hxy => by
    obtain ⟨e, he, hs⟩ := h.2 x y hxy
    exact ⟨e, (hmem e).2 he, hs⟩⟩

/-- The support coupling of `R + K` periods of brickwork, with a weight `z` and boxes of side at least `2 h + 2`. -/
theorem siteLag_brick_le (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {G : ℕ → List (Edge (L ^ D))} (hG : ∀ t, IsBrick (σ t) (G t)) {R K T h : ℕ} (hT : 2 * D * R + 2 * D * K ≤ T)
    {z : ℝ} (hz : 1 ≤ z) (hzq : z ≤ (q : ℝ) ^ 2) (u : Fin (L ^ D)) :
    siteLag q ((List.range T).flatMap G) u ≤ ((L ^ D : ℕ) : ℝ) *
      (D * (wallRate q z ^ (2 * K) * z ^ L + 7 / 2 ^ (h + 1)) +
        ((L ^ D : ℕ) : ℝ) * exp (-(1 / (16 * (((2 * (2 * h + 2)) ^ D : ℕ) : ℝ)))) ^ R) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hρ0 := wallRate_nonneg q hz0.le
  have hw : 0 < 2 * h + 2 := by omega
  have h0 : (List.range T).flatMap G = (List.range' (2 * D * 0) (T - 2 * D * 0)).flatMap G := by
    rw [mul_zero, Nat.sub_zero, ← List.range_eq_range']
  rw [h0]
  refine siteLag_le_of_tiles hq (τ := tile (2 * h + 2)) (card_tile_le hw)
    (B := fun j => (List.range' (2 * D * j) (2 * D)).flatMap G)
    (F := fun j => (List.range' (2 * D * j) (T - 2 * D * j)).flatMap G) (fun j hj => ?_)
    (fun j _ => connects_tile (isGridDWindow_layers hσ hG j) _) (by positivity) (fun j hj x hx => ?_)
  · have h1 := Nat.mul_le_mul_left (2 * D) (show j + 1 ≤ R from hj)
    have h2 : 2 * D * (j + 1) = 2 * D * j + 2 * D := by ring
    rw [← List.flatMap_append, h2]
    conv_lhs => rw [show T - 2 * D * j = 2 * D + (T - (2 * D * j + 2 * D)) by omega]
    rw [← List.range'_append, one_mul]
  · have hL : 2 * h + 2 ≤ L := by
      by_contra hc
      obtain ⟨y, hy⟩ := hx
      refine hy (funext fun i => ?_)
      simp [tile, tl, Nat.div_eq_of_lt (show L < 2 * h + 2 by omega)]
    set t := tile (2 * h + 2) x with ht
    have hbox : ∀ i, (t i + 1) * (2 * h + 2) ≤ L := fun i => tl_add_one_mul_le hw hL _
    have hc : ∀ i, t i * (2 * h + 2) + h + 1 < L := fun i => by
      have := hbox i
      rw [add_mul, one_mul] at this
      omega
    choose P hP using fun i => exists_next hσ (2 * D * j + (T - 2 * D * j)) i
    have hone : ∀ p : Fin 2, 1 - (1 - p) = p := by decide
    refine (miss_le_sum_farProb (h := h) (by omega) hσ hG hc (fun y hy => ?_) (2 * D * j) (T - 2 * D * j) u
      (fun i => 1 - P i) fun i => by rw [hone]; exact hP i).trans ?_
    · refine mem_filter.2 ⟨mem_univ y, funext fun i => ?_⟩
      obtain ⟨y1, y2⟩ := hy i
      exact tl_eq hw (hbox i) (by omega) (by omega)
    · have h1 := Nat.mul_le_mul_left (2 * D) hj
      calc _ ≤ ∑ _i : Fin D, (wallRate q z ^ (2 * K) * z ^ L + 7 / 2 ^ (h + 1)) := by
            refine sum_le_sum fun i _ => (farProb_le hq hz _ _).trans (add_le_add_left ?_ _)
            refine mul_le_mul (pow_le_pow_of_le_one hρ0 (wallRate_le_one hz hzq) ?_)
              (pow_le_pow_right₀ hz (gap_le _ (hc i) (dig_lt u i))) (by positivity) (by positivity)
            exact two_mul_le_cnt hσ i _ (by omega)
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The reversed circuit -/

theorem reverse_flatMap_range {α : Type*} (M : ℕ → List α) (T : ℕ) :
    ((List.range T).flatMap M).reverse = (List.range T).flatMap fun t => (M (T - 1 - t)).reverse := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.reverse_append, ih, ← List.range_succ,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    refine congrArg₂ (· ++ ·) rfl (congrArg (fun f => (List.range T).flatMap f) (funext fun t => ?_))
    change (M (T - 1 - t)).reverse = (M (T + 1 - 1 - (t + 1))).reverse
    rw [show T + 1 - 1 - (t + 1) = T - 1 - t by omega]

/-- The reversed order of the layers, continued periodically. -/
theorem isBrickOrder_rev {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) :
    IsBrickOrder D fun t => σ (s + (2 * D - 1) * t) := by
  refine ⟨fun t => ?_, fun a => ?_⟩
  · dsimp only
    rw [show s + (2 * D - 1) * (t + 2 * D) = s + (2 * D - 1) * t + 2 * D * (2 * D - 1) by ring, order_periodic hσ]
  · obtain ⟨k, hk, hka⟩ := exists_layer hσ s a
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact ⟨0, by omega, by simpa using hka⟩
    · refine ⟨2 * D - k, by omega, ?_⟩
      dsimp only
      obtain ⟨m, hm⟩ : ∃ m, 2 * D = k + 1 + m := ⟨2 * D - k - 1, by omega⟩
      have : s + (2 * D - 1) * (2 * D - k) = s + k + 2 * D * m := by
        rw [hm, show k + 1 + m - 1 = k + m by omega, show k + 1 + m - k = m + 1 by omega]
        ring
      rw [this, order_periodic hσ, hka]

theorem isBrick_reverse {a : Fin D × Fin 2} {G : List (Edge (L ^ D))} (h : IsBrick a G) : IsBrick a G.reverse :=
  ⟨List.pairwise_reverse.2 (h.1.imp fun h => gateDisjoint_symm h), fun e => List.mem_reverse.trans (h.2 e)⟩

/-- The circuit in either direction of time is brickwork with some order of the layers and of the gates in them. -/
theorem lastSched_brickwork (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (Q : Query) (T : ℕ) :
    ∃ (σ' : ℕ → Fin D × Fin 2) (G : ℕ → List (Edge (L ^ D))), IsBrickOrder D σ' ∧ (∀ t, IsBrick (σ' t) (G t)) ∧
      lastSched Q (brickwork L D T σ) = (List.range T).flatMap G := by
  have hbr : ∀ a, IsBrick a (brickLayer L D a.1 a.2) := fun a => ⟨brickLayer_pairwise _ _, fun _ => Iff.rfl⟩
  have hrev : ∃ (σ' : ℕ → Fin D × Fin 2) (G : ℕ → List (Edge (L ^ D))), IsBrickOrder D σ' ∧
      (∀ t, IsBrick (σ' t) (G t)) ∧ (brickwork L D T σ).reverse = (List.range T).flatMap G := by
    refine ⟨_, _, isBrickOrder_rev hσ (T - 1), fun t => isBrick_reverse (hbr _), ?_⟩
    unfold brickwork
    rw [reverse_flatMap_range]
    refine List.flatMap_congr fun t ht => ?_
    have htT := List.mem_range.1 ht
    have : T - 1 + (2 * D - 1) * t = T - 1 - t + 2 * D * t := by
      obtain ⟨m, hm⟩ : ∃ m, 2 * D = m + 1 := ⟨2 * D - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, add_mul, one_mul]
      omega
    rw [this, order_periodic hσ]
  have hfwd : ∃ (σ' : ℕ → Fin D × Fin 2) (G : ℕ → List (Edge (L ^ D))), IsBrickOrder D σ' ∧
      (∀ t, IsBrick (σ' t) (G t)) ∧ brickwork L D T σ = (List.range T).flatMap G :=
    ⟨σ, _, hσ, fun t => hbr _, rfl⟩
  cases Q
  · exact hrev
  · exact hfwd
  · exact hfwd
  · exact hrev

/-! ## The depth -/

/-- A weight for which `m ≥ (L + √(2 L l / v) + 2 l / v) / v` layers bring the walk to its target. -/
theorem exists_speed (hq : 2 ≤ q) {m : ℕ} (hL : 1 ≤ L) {l : ℝ} (hl : 0 ≤ l)
    (hm : ((L : ℝ) + √(2 * L * l / wallSpeed q) + 2 * l / wallSpeed q) / wallSpeed q ≤ m) :
    ∃ z : ℝ, 1 ≤ z ∧ z ≤ (q : ℝ) ^ 2 ∧ wallRate q z ^ m * z ^ L ≤ exp (-l) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  set v := wallSpeed q with hv
  have hv0 : 0 < v := by
    rw [hv]; unfold wallSpeed
    exact div_pos (by linarith only [hq2]) (by positivity)
  have hv1 : v ≤ 1 := by
    rw [hv]; unfold wallSpeed
    rw [div_le_one (by positivity)]
    linarith only
  have hLm : (L : ℝ) ≤ v * m := by
    have := (div_le_iff₀ hv0).1 hm
    have h1 : 0 ≤ 2 * l / v := by positivity
    linarith only [this, h1, sqrt_nonneg (2 * L * l / v)]
  have hmpos : (0 : ℝ) < m := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [hL']) hLm) hv0.le
  set s := v - L / m with hs
  have hsv : s ≤ v := by
    have : (0 : ℝ) ≤ L / m := by positivity
    linarith only [hs, this]
  have hs0 : 0 ≤ s := by
    have : (L : ℝ) / m ≤ v := by rw [div_le_iff₀ hmpos]; exact hLm
    linarith only [hs, this]
  refine ⟨exp s, one_le_exp hs0, ((exp_le_exp.2 (hsv.trans hv1)).trans exp_one_lt_three.le).trans
    (by linarith only [hq2]), ?_⟩
  have hr := pow_le_pow_left₀ (wallRate_nonneg q (exp_pos s).le) (wallRate_exp_le (by omega) hs0 hsv) m
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  refine exp_le_exp.2 ?_
  have hsq := depth_square (d := L) (m := m) hv0 (by positivity : (0 : ℝ) ≤ L) le_rfl hl hm
  have hexp : m * (-(v * s) + s ^ 2 / 2) + L * s = -((v * m - L) ^ 2 / (2 * m)) := by
    rw [hs]
    have := hmpos.ne'
    field_simp
    ring
  rw [← hv, hexp, neg_le_neg_iff, le_div_iff₀ (by linarith only [hmpos])]
  linarith only [hsq]

theorem three_fifths_le_wallSpeed (hq : 2 ≤ q) : 3 / 5 ≤ wallSpeed q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold wallSpeed
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [hq']

/-- The depth of `GridSpeedTwoDesign` makes the support coupling smaller than `ε / 2`. -/
theorem siteLag_brick_le_half (hq : 2 ≤ q) (hD : 1 ≤ D) (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {G : ℕ → List (Edge (L ^ D))} (hG : ∀ t, IsBrick (σ t) (G t))
    {T : ℕ} {Λ : ℝ} (hΛ : Λ = log (2 * (L : ℝ) ^ D / ε)) (hΛ1 : 1.386 ≤ Λ)
    (hT : D * (L / wallSpeed q + 5 * √(L * Λ) + 3 * (24 * Λ) ^ (D + 1)) ≤ T) (u : Fin (L ^ D)) :
    siteLag q ((List.range T).flatMap G) u ≤ ε / 2 := by
  have hv := three_fifths_le_wallSpeed hq
  set v := wallSpeed q with hvdef
  have hv0 : 0 < v := by linarith only [hv]
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set N : ℝ := (L : ℝ) ^ D with hN
  have hN0 : 0 < N := by positivity
  have hDN : 2 * (D : ℝ) ≤ N := by
    have h1 : 2 * D ≤ 2 ^ D := by
      clear * - hD
      induction D, hD using Nat.le_induction with
      | base => norm_num
      | succ D hD ih => rw [pow_succ]; omega
    have h2 : (2 : ℝ) ^ D ≤ N := pow_le_pow_left₀ two_pos.le hL' D
    exact (show 2 * (D : ℝ) ≤ 2 ^ D by exact_mod_cast h1).trans h2
  have hexpΛ : exp (-(2 * Λ)) = ε ^ 2 / (4 * N ^ 2) := by
    rw [show -(2 * Λ) = -Λ + -Λ by ring, exp_add, exp_neg, hΛ, exp_log (by positivity)]
    field_simp
    ring
  -- the boxes
  obtain ⟨h, hh⟩ : ∃ h, ⌈5 * Λ⌉₊ = h + 1 :=
    ⟨⌈5 * Λ⌉₊ - 1, by have := Nat.ceil_pos.2 (show 0 < 5 * Λ by linarith only [hΛ1]); omega⟩
  have hh1 : 5 * Λ ≤ (h : ℝ) + 1 := by
    have := Nat.le_ceil (5 * Λ)
    rw [hh] at this
    exact_mod_cast this
  have hh2 : (h : ℝ) + 1 ≤ 6 * Λ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * Λ by linarith only [hΛ1])).le
    rw [hh] at this
    push_cast at this
    linarith only [this, hΛ1]
  have hbox : (7 : ℝ) / 2 ^ (h + 1) ≤ exp (-(2 * Λ)) := by
    have l2 := log_two_gt_d9
    have e1 : (2 : ℝ) ^ (h + 1) = exp ((h + 1 : ℕ) * log 2) := by rw [exp_nat_mul, exp_log two_pos]
    have e2 : (7 : ℝ) ≤ exp 2 := by
      have h1 := exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith only [h1]
    rw [e1, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (exp_pos _), one_mul]
    refine (mul_le_mul_of_nonneg_right e2 (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    have h2 := mul_le_mul hh1 l2.le (by norm_num) (by positivity)
    norm_num at h2
    linarith only [h2, hΛ1]
  set b : ℕ := (2 * (2 * h + 2)) ^ D with hb
  have hb0 : (0 : ℝ) < b := by rw [hb]; positivity
  set B : ℝ := (24 * Λ) ^ D with hB
  have hbB : (b : ℝ) ≤ B := by
    rw [hb, hB]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hh2]) D
  have hB1 : 33 ≤ B := by
    have h1 : (33 : ℝ) ≤ 24 * Λ := by linarith only [hΛ1]
    exact h1.trans (le_self_pow₀ (by linarith only [h1]) (by omega))
  -- the number of periods
  set R := ⌈32 * b * Λ⌉₊ with hR
  have hR1 : 32 * b * Λ ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 32 * B * Λ + 1 := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 32 * b * Λ by positivity)).le
    have h2 := mul_le_mul_of_nonneg_right hbB (show 0 ≤ Λ by linarith only [hΛ1])
    rw [← hR] at h1
    linarith only [h1, h2]
  have hBΛ : 33 * Λ ≤ B * Λ := mul_le_mul_of_nonneg_right hB1 (by linarith only [hΛ1])
  have hpoly : 2 * (R : ℝ) + 2 + 12 * Λ ≤ 3 * (24 * Λ) ^ (D + 1) := by
    rw [pow_succ, ← hB]
    linarith only [hR2, hBΛ, hΛ1]
  have hT' : (D : ℝ) * (2 * R + 2 + (L / v + 5 * √(L * Λ) + 12 * Λ)) ≤ T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hD'])) hT
    linarith only [hpoly]
  have hDR : 2 * D * R ≤ T := by
    have h1 : (D : ℝ) * (2 * R) ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hD'])) hT'
      have : 0 ≤ L / v + 5 * √(L * Λ) + 12 * Λ := by positivity
      linarith only [this]
    have h2 : ((2 * D * R : ℕ) : ℝ) ≤ T := by push_cast; linarith only [h1]
    exact_mod_cast h2
  set K := (T - 2 * D * R) / (2 * D) with hK
  have hK1 : 2 * D * K ≤ T - 2 * D * R := Nat.mul_div_le _ _
  have hK2 : T - 2 * D * R < 2 * D * (K + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hK3 : L / v + 5 * √(L * Λ) + 12 * Λ ≤ ((2 * K : ℕ) : ℝ) := by
    have h1 : (T : ℝ) < D * (2 * R + 2 + (2 * K : ℕ)) := by
      have h2 : T < 2 * D * R + 2 * D * (K + 1) := by omega
      have h3 : (T : ℝ) < ((2 * D * R + 2 * D * (K + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3 ⊢
      linarith only [h3]
    have h4 := lt_of_mul_lt_mul_left (hT'.trans_lt h1) (by linarith only [hD'])
    linarith only [h4]
  have hm : ((L : ℝ) + √(2 * L * (2 * Λ) / v) + 2 * (2 * Λ) / v) / v ≤ ((2 * K : ℕ) : ℝ) := by
    refine le_trans ?_ hK3
    have hvi : 1 / v ≤ 5 / 3 := by rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith only [hv]
    have hvi0 : 0 < 1 / v := by positivity
    have hs : √(2 * L * (2 * Λ) / v) ≤ 3 * √(L * Λ) := by
      rw [show (3 : ℝ) * √(L * Λ) = √(9 * (L * Λ)) by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_mul (sq_nonneg (3 : ℝ)), sqrt_sq (by norm_num)]]
      refine sqrt_le_sqrt ?_
      have h1 : 0 ≤ L * Λ := by positivity
      have h2 := mul_le_mul_of_nonneg_left hvi h1
      rw [show 2 * L * (2 * Λ) / v = 4 * (L * Λ * (1 / v)) by ring]
      linarith only [h1, h2]
    have h3 := mul_le_mul hs hvi hvi0.le (by positivity)
    have h4 := mul_le_mul hvi hvi hvi0.le (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * Λ by linarith only [hΛ1])
    rw [show ((L : ℝ) + √(2 * L * (2 * Λ) / v) + 2 * (2 * Λ) / v) / v =
      L / v + √(2 * L * (2 * Λ) / v) * (1 / v) + 4 * Λ * (1 / v * (1 / v)) by ring]
    linarith only [h3, h5, hΛ1]
  obtain ⟨z, hz, hzq, hzm⟩ := exists_speed hq (by omega : 1 ≤ L) (show 0 ≤ 2 * Λ by linarith only [hΛ1]) hm
  -- the two terms
  refine (siteLag_brick_le (h := h) hq hσ hG (show 2 * D * R + 2 * D * K ≤ T by omega) hz hzq u).trans ?_
  have hpow : exp (-(1 / (16 * (b : ℝ)))) ^ R ≤ exp (-(2 * Λ)) := by
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
    linarith only [hR1]
  rw [Nat.cast_pow, ← hN]
  have h1 : (D : ℝ) * (wallRate q z ^ (2 * K) * z ^ L + 7 / 2 ^ (h + 1)) ≤ N * exp (-(2 * Λ)) := by
    have h2 := add_le_add hzm hbox
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ D by linarith only [hD'])
    have h4 := mul_le_mul_of_nonneg_right hDN (exp_pos (-(2 * Λ))).le
    linarith only [h3, h4]
  have h5 := mul_le_mul_of_nonneg_left hpow hN0.le
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h5) hN0.le).trans ?_
  rw [hexpΛ, show N * (N * (ε ^ 2 / (4 * N ^ 2)) + N * (ε ^ 2 / (4 * N ^ 2))) = ε ^ 2 / 2 by field_simp; ring]
  nlinarith only [hε, hε1]

end GridSpeed

open GridSpeed BrickworkSpeed GridDBrick

/-- **Brickwork on the `D`-dimensional grid**: depth `D L / v + O(√(L log (n/ε))) + O(log (n/ε)^(D+1))`. -/
theorem gridSpeedTwoDesign : GridSpeedTwoDesign := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  have hn' : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set Λ := log (2 * (L : ℝ) ^ D / ε) with hΛ
  have hΛ1 : 1.386 ≤ Λ := by
    have l2 := log_two_gt_d9
    have h4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have h1 : log 4 ≤ Λ := by
      refine log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hε]
      linarith only [hn', hε1]
    norm_num at l2 ⊢
    linarith only [l2, h4, h1]
  have hW := hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB) (hasWindows_brickwork hσ hS)
  have hR : 9 * Λ ≤ ((T / (2 * D) : ℕ) : ℝ) := by
    have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
    have h2 : (T : ℝ) < D * (2 * (((T / (2 * D) : ℕ) : ℝ) + 1)) := by
      have : (T : ℝ) < ((2 * D * (T / (2 * D) + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢
      linarith only [this]
    have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) (by linarith only [hD'])
    have h4 : 24 * Λ ≤ (24 * Λ) ^ (D + 1) := le_self_pow₀ (by linarith only [hΛ1]) (by omega)
    have h5 : 0 ≤ L / wallSpeed q := div_nonneg (Nat.cast_nonneg L)
      (le_trans (by norm_num) (three_fifths_le_wallSpeed hq))
    linarith only [h3, h4, h5, sqrt_nonneg (L * Λ), hΛ1]
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε).2 ?_
  refine StrongKDesign.sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (FixedSchedule.advantage_same_le_of_windows hq hn S hW Q₁ Q₂ hQ x).trans ?_
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hth : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ exp (-(1 / 9)) := by
      refine le_trans ?_ (show (8 : ℝ) / 9 ≤ _ by linarith only [add_one_le_exp (-(1 / 9 : ℝ))])
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hq']
    have h1 := pow_le_pow_left₀ (by positivity) hth (T / (2 * D))
    have h2 : exp (-(1 / 9)) ^ (T / (2 * D)) ≤ ε / (2 * (L : ℝ) ^ D) := by
      rw [← exp_nat_mul]
      refine (exp_le_exp.2 (show _ ≤ -Λ by linarith only [hR])).trans_eq ?_
      rw [exp_neg, hΛ, exp_log (by positivity), inv_div]
    rw [Nat.cast_pow]
    refine (mul_le_mul (show (L : ℝ) ^ D - 1 ≤ (L : ℝ) ^ D by linarith only) (h1.trans h2) (by positivity)
      (by positivity)).trans ?_
    rw [show (L : ℝ) ^ D * (ε / (2 * (L : ℝ) ^ D)) = ε / 2 by field_simp]
    linarith only [hε]
  · have hadv : advantage S Q₁ Q₂ x = advantage (List.ofFn S).get Q₁ Q₂ x :=
      (Boundary.apply_get_ofFn S fun _ R => advantage R Q₁ Q₂ x).symm
    have hpos : 1 ≤ T / (2 * D) := by
      have : (1 : ℝ) ≤ ((T / (2 * D) : ℕ) : ℝ) := by linarith only [hR, hΛ1]
      exact_mod_cast this
    have hT1 : EveryTouched (List.ofFn S).get :=
      (Boundary.apply_get_ofFn S fun _ R => EveryTouched R).symm ▸ Grid.everyTouched_of hn S hpos hW
    rw [hadv]
    refine (advantage_opposite_le_of_touched hq (by omega) hT1 hQ (d := ε / 2) (fun u => ?_) x).trans_eq
      (by ring)
    obtain ⟨σ', G, hσ', hG, h⟩ := lastSched_brickwork (L := L) hD hσ Q₂ T
    rw [hS, h]
    exact siteLag_brick_le_half hq hD hL hε hε1 hσ' hG hΛ hΛ1 hT u

end StrongDesign

end
