import Designs.Graphs.GridDBrick
import Misc.Designs.Sharpenings.BrickworkSpeed
import Misc.Designs.Sharpenings.GridSpeed.Tiles

/-!
# One particle of the support chain on the grid

The support chain from one site `u` contains a particle that walks to a given target: when a gate leaves both of its
sites occupied, follow the one that is closer. A layer of direction `i` changes only the coordinate `i`, and the
distance of this coordinate to the target, counted in gates, is a walk with steps `-1` (probability `q²/(q² + 1)`) and
`+1`, reflected at `0`.

## Main results

* `suppEx_touch`, `suppEx_untouched`: one layer, for a decreasing function of the occupied set.
* `farProb q h m d`: the probability that the walk from `d` is farther than `h` after `m` steps; `farProb_le`: at most
  `ρ_z^m z^d + 7/2^(h+1)`, `ρ_z = wallRate q z`.
* `miss_le_sum_farProb`: the chain from `u` misses a box with probability at most the sum over the directions of
  `farProb`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSpeed

open Coins Graphical GridDBrick

/-! ## One layer -/

section Layer

variable {n q : ℕ}

theorem mem_gateS_of_ne {e : Edge n} (mk : Mark) {T : Finset (Fin n)} {x : Fin n} (hx : x ∈ T) (h1 : x ≠ e.1.1)
    (h2 : x ≠ e.1.2) : x ∈ gateS e mk T := (mem_setPair_of_ne _ _ _ _ h1 h2).2 hx

/-- A particle that no gate touches stays. -/
theorem suppEx_untouched (hq : 1 ≤ q) {x : Fin n} (G : List (Edge n)) (hG : ∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2)
    {f : Finset (Fin n) → ℝ} (hf : Antitone f) : suppEx q G (fun φ => f (φ {x})) ≤ f {x} := by
  induction G generalizing f with
  | nil => rw [suppEx_nil]; exact le_rfl
  | cons e G ih =>
    rw [suppEx_cons]
    have hx := hG e List.mem_cons_self
    have h : ∀ mk, suppEx q G (fun φ => f ((gateS e mk ∘ φ) {x})) ≤ f {x} := fun mk =>
      (ih (fun e he => hG e (List.mem_cons_of_mem _ he)) (hf.comp_monotone (gateS_mono e mk))).trans
        (hf (singleton_subset_iff.2 (mem_gateS_of_ne mk (mem_singleton_self x) hx.1 hx.2)))
    refine (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h mk) (wt_nonneg hq mk)).trans_eq ?_
    rw [← sum_mul, sum_wt, one_mul]

/-- A particle on a gate `e` of a layer: both sites of `e` are occupied afterwards with probability `coefA`, and each of
them alone with probability `coefB`. -/
theorem suppEx_touch (hq : 1 ≤ q) {x : Fin n} {e : Edge n} (hx : x = e.1.1 ∨ x = e.1.2) (G : List (Edge n))
    (hG : G.Pairwise GateDisjoint) (he : e ∈ G) {f : Finset (Fin n) → ℝ} (hf : Antitone f) :
    suppEx q G (fun φ => f (φ {x})) ≤ coefA q * f {e.1.1, e.1.2} + coefB q * f {e.1.1} + coefB q * f {e.1.2} := by
  induction G generalizing f with
  | nil => exact absurd he List.not_mem_nil
  | cons g G ih =>
    rw [suppEx_cons]
    obtain ⟨hg, hG'⟩ := List.pairwise_cons.1 hG
    rcases List.mem_cons.1 he with rfl | he'
    · have h : ∀ mk, suppEx q G (fun φ => f ((gateS e mk ∘ φ) {x})) ≤ f (gateS e mk {x}) := fun mk =>
        suppEx_untouched hq G (fun g' hg' => by
          have := hg g' hg'
          unfold GateDisjoint at this
          rcases hx with rfl | rfl
          · exact ⟨this.1, this.2.1⟩
          · exact ⟨this.2.2.1, this.2.2.2⟩) (hf.comp_monotone (gateS_mono e mk))
      refine (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h mk) (wt_nonneg hq mk)).trans ?_
      have hb : ((bits e {x}).1 || (bits e {x}).2) = true := by
        rcases hx with rfl | rfl <;> simp [bits]
      have h0 : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ gateS e 0 {x} := by
        intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact (mem_setPair_fst _ _ _ _).2 (by simpa [suppOut] using hb)
        · rw [mem_singleton.1 hy]
          exact (mem_setPair_snd _ _ _ _).2 (by simpa [suppOut] using hb)
      have h1 : ({e.1.1} : Finset (Fin n)) ⊆ gateS e 1 {x} :=
        singleton_subset_iff.2 ((mem_setPair_fst _ _ _ _).2 (by simpa [suppOut] using hb))
      have h2 : ({e.1.2} : Finset (Fin n)) ⊆ gateS e 2 {x} :=
        singleton_subset_iff.2 ((mem_setPair_snd _ _ _ _).2 (by simpa [suppOut] using hb))
      rw [Fin.sum_univ_three]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf h0) (coefA_nonneg hq))
        (mul_le_mul_of_nonneg_left (hf h1) (coefB_nonneg q))) (mul_le_mul_of_nonneg_left (hf h2) (coefB_nonneg q))
    · have hd := hg e he'
      unfold GateDisjoint at hd
      have m1 : ∀ mk (T : Finset (Fin n)), e.1.1 ∈ T → e.1.1 ∈ gateS g mk T := fun mk T h =>
        mem_gateS_of_ne mk h hd.1.symm hd.2.2.1.symm
      have m2 : ∀ mk (T : Finset (Fin n)), e.1.2 ∈ T → e.1.2 ∈ gateS g mk T := fun mk T h =>
        mem_gateS_of_ne mk h hd.2.1.symm hd.2.2.2.symm
      have h : ∀ mk, suppEx q G (fun φ => f ((gateS g mk ∘ φ) {x})) ≤
          coefA q * f {e.1.1, e.1.2} + coefB q * f {e.1.1} + coefB q * f {e.1.2} := fun mk => by
        refine (ih hG' he' (hf.comp_monotone (gateS_mono g mk))).trans (add_le_add (add_le_add ?_ ?_) ?_)
        · refine mul_le_mul_of_nonneg_left (hf ?_) (coefA_nonneg hq)
          exact insert_subset (m1 mk _ (by simp)) (singleton_subset_iff.2 (m2 mk _ (by simp)))
        · exact mul_le_mul_of_nonneg_left (hf (singleton_subset_iff.2 (m1 mk _ (by simp)))) (coefB_nonneg q)
        · exact mul_le_mul_of_nonneg_left (hf (singleton_subset_iff.2 (m2 mk _ (by simp)))) (coefB_nonneg q)
      refine (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h mk) (wt_nonneg hq mk)).trans_eq ?_
      rw [← sum_mul, sum_wt, one_mul]

theorem miss_append (S G : List (Edge n)) (T V : Finset (Fin n)) :
    miss q (S ++ G) T V = suppEx q G fun φ => miss q S (φ T) V := by
  unfold miss
  rw [suppEx_append]
  rfl

theorem miss_antitone (hq : 1 ≤ q) (S : List (Edge n)) (V : Finset (Fin n)) : Antitone fun T => miss q S T V := by
  classical
  intro T T' h
  refine suppEx_mono_nested hq S fun φ hφ _ => ?_
  by_cases h1 : Meets (φ T) V
  · obtain ⟨x, hx, hx'⟩ := h1
    rw [ite_eq_left ⟨x, hφ h hx, hx'⟩]
    split_ifs <;> norm_num
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

end Layer

/-! ## The reflected walk -/

/-- The probability that the walk on `ℕ` with steps `-1` (probability `coefP q`) and `+1`, reflected at `0`, is at a
distance larger than `h` after `m` steps from `d`. -/
def farProb (q h : ℕ) : ℕ → ℕ → ℝ
  | 0, d => if d ≤ h then 0 else 1
  | m + 1, 0 => farProb q h m 1
  | m + 1, d + 1 => coefP q * farProb q h m d + (1 - coefP q) * farProb q h m (d + 2)

variable {q h : ℕ}

theorem farProb_le_add_two (m d : ℕ) : farProb q h m d ≤ farProb q h m (d + 2) := by
  induction m generalizing d with
  | zero =>
    unfold farProb
    split_ifs with h1 h2 <;> first | (norm_num; done) | omega
  | succ m ih =>
    cases d with
    | zero =>
      have h1 := mul_le_mul_of_nonneg_left (ih 1) (one_sub_coefP_nonneg q)
      simp only [farProb]
      linarith only [h1]
    | succ d =>
      simp only [farProb]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih d) (coefP_nonneg q))
        (mul_le_mul_of_nonneg_left (ih (d + 2)) (one_sub_coefP_nonneg q))

/-- One step towards the target is at least as good as one step of the walk. -/
theorem farProb_le_succ (m d : ℕ) : farProb q h m d ≤ farProb q h (m + 1) (d + 1) := by
  have h1 := mul_le_mul_of_nonneg_left (farProb_le_add_two (q := q) (h := h) m d) (one_sub_coefP_nonneg q)
  simp only [farProb]
  linarith only [h1]

theorem farProb_le_two (hq : 2 ≤ q) (m d : ℕ) :
    farProb q h m d ≤ ((4 / 5) ^ m * 2 ^ d + 6 * (1 - (4 / 5) ^ m)) / 2 ^ (h + 1) := by
  have hA : (0 : ℝ) < 2 ^ (h + 1) := by positivity
  induction m generalizing d with
  | zero =>
    unfold farProb
    split_ifs with h1
    · positivity
    · rw [le_div_iff₀ hA]
      have : (2 : ℝ) ^ (h + 1) ≤ 2 ^ d := pow_le_pow_right₀ one_le_two (by omega)
      linarith only [this]
  | succ m ih =>
    have hr : (0 : ℝ) < (4 / 5) ^ m := by positivity
    cases d with
    | zero =>
      simp only [farProb]
      refine (ih 1).trans (div_le_div_of_nonneg_right ?_ hA.le)
      rw [pow_succ (4 / 5 : ℝ) m]
      linarith only [hr]
    | succ d =>
      simp only [farProb]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih d) (coefP_nonneg q))
        (mul_le_mul_of_nonneg_left (ih (d + 2)) (one_sub_coefP_nonneg q))).trans ?_
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      refine div_le_div_of_nonneg_right ?_ hA.le
      have h1 := mul_nonneg (mul_nonneg hr.le (show (0 : ℝ) ≤ 2 ^ d by positivity))
        (sub_nonneg.2 (four_fifths_le_coefP hq))
      rw [pow_succ (4 / 5 : ℝ) m, pow_succ (2 : ℝ) d, pow_add (2 : ℝ) d 2]
      linarith only [h1, hr]

/-- The walk reaches the target, or it is near the target because it has been there. -/
theorem farProb_le (hq : 2 ≤ q) {z : ℝ} (hz : 1 ≤ z) (m d : ℕ) :
    farProb q h m d ≤ wallRate q z ^ m * z ^ d + 7 / 2 ^ (h + 1) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hρ := BrickworkSpeed.wallRate_nonneg q hz0.le
  have hA : (0 : ℝ) < 7 / 2 ^ (h + 1) := by positivity
  induction m generalizing d with
  | zero =>
    have h1 : (1 : ℝ) ≤ z ^ d := one_le_pow₀ hz
    unfold farProb
    split_ifs <;> linarith only [h1, hA]
  | succ m ih =>
    cases d with
    | zero =>
      refine (farProb_le_two hq (m + 1) 0).trans ?_
      have h1 : (0 : ℝ) ≤ wallRate q z ^ (m + 1) * z ^ 0 := by positivity
      have h2 : ((4 / 5 : ℝ) ^ (m + 1) * 2 ^ 0 + 6 * (1 - (4 / 5) ^ (m + 1))) / 2 ^ (h + 1) ≤ 7 / 2 ^ (h + 1) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h3 : (0 : ℝ) < (4 / 5) ^ (m + 1) := by positivity
        linarith only [h3]
      linarith only [h1, h2]
    | succ d =>
      simp only [farProb]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih d) (coefP_nonneg q))
        (mul_le_mul_of_nonneg_left (ih (d + 2)) (one_sub_coefP_nonneg q))).trans (le_of_eq ?_)
      rw [pow_succ (wallRate q z), ← BrickworkSpeed.coefP_rate q hz0.ne', pow_succ z d, pow_add z d 2]
      field_simp
      ring

/-! ## Coordinates and layers -/

variable {L D : ℕ}

/-- The coordinate `i` of a site. -/
def dig (x : Fin (L ^ D)) (i : Fin D) : ℕ := x.1 / L ^ i.1 % L

theorem dig_eq (x : Fin (L ^ D)) (i : Fin D) : dig x i = (finFunctionFinEquiv.symm x i : ℕ) :=
  (finFunctionFinEquiv_symm_apply_val x i).symm

theorem dig_lt (x : Fin (L ^ D)) (i : Fin D) : dig x i < L := by
  rw [dig_eq]; exact (finFunctionFinEquiv.symm x i).2

theorem dig_brickGate {i : Fin D} {x : Fin (L ^ D)} (h : x.1 / L ^ i.1 % L + 1 < L) :
    dig (brickGate L D i x h).1.2 i = dig x i + 1 ∧ ∀ j, j ≠ i → dig (brickGate L D i x h).1.2 j = dig x j := by
  have h1 := symm_brickGate_snd i x h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [dig_eq, h1, Function.update_self]; rfl
  · rw [dig_eq, h1, Function.update_of_ne hj, ← dig_eq]

/-- `G` has the gates of the brickwork layer of type `a`, in any order. -/
def IsBrick (a : Fin D × Fin 2) (G : List (Edge (L ^ D))) : Prop :=
  G.Pairwise GateDisjoint ∧ ∀ e, e ∈ G ↔ e ∈ brickLayer L D a.1 a.2

/-- A site is on a gate of the layer, or it is an idle site at the end of its line. -/
theorem gate_or_idle {i : Fin D} {p : Fin 2} {G : List (Edge (L ^ D))} (hG : IsBrick (i, p) G) (x : Fin (L ^ D)) :
    (∃ e ∈ G, (x = e.1.1 ∨ x = e.1.2) ∧ dig e.1.1 i % 2 = p.1 ∧ dig e.1.2 i = dig e.1.1 i + 1 ∧
      ∀ j, j ≠ i → dig e.1.1 j = dig x j ∧ dig e.1.2 j = dig x j) ∨
    ((∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2) ∧ (dig x i = 0 ∧ p.1 = 1 ∨ dig x i + 1 = L ∧ dig x i % 2 = p.1)) := by
  have hp := p.2
  have hlt := dig_lt x i
  have idle : (∀ e ∈ G, ∃ y : Fin (L ^ D), dig y i % 2 = p.1 ∧ dig y i + 1 < L ∧ e.1.1 = y ∧
      dig e.1.2 i = dig y i + 1) := by
    intro e he
    obtain ⟨y, hy, hy2, rfl⟩ := mem_brickLayer ((hG.2 e).1 he)
    exact ⟨y, hy2, hy, rfl, (dig_brickGate hy).1⟩
  by_cases h1 : dig x i % 2 = p.1
  · by_cases h2 : dig x i + 1 < L
    · obtain ⟨d1, d2⟩ := dig_brickGate h2
      exact Or.inl ⟨brickGate L D i x h2, (hG.2 _).2 (brickGate_mem h1 h2), Or.inl rfl, h1, d1,
        fun j hj => ⟨rfl, d2 j hj⟩⟩
    · refine Or.inr ⟨fun e he => ?_, Or.inr ⟨by omega, h1⟩⟩
      obtain ⟨y, y1, y2, y3, y4⟩ := idle e he
      exact ⟨fun h => h2 (by rw [h, y3]; exact y2), fun h => by rw [h, y4] at h1; omega⟩
  · by_cases h2 : dig x i = 0
    · refine Or.inr ⟨fun e he => ?_, Or.inl ⟨h2, by omega⟩⟩
      obtain ⟨y, y1, y2, y3, y4⟩ := idle e he
      exact ⟨fun h => h1 (by rw [h, y3]; exact y1), fun h => by rw [h, y4] at h2; omega⟩
    · set y : Fin (L ^ D) := finFunctionFinEquiv
        (Function.update (finFunctionFinEquiv.symm x) i ⟨dig x i - 1, by omega⟩) with hy
      have y1 : dig y i = dig x i - 1 := by rw [dig_eq, hy, Equiv.symm_apply_apply, Function.update_self]
      have y2 : ∀ j, j ≠ i → dig y j = dig x j := fun j hj => by
        rw [dig_eq, hy, Equiv.symm_apply_apply, Function.update_of_ne hj, ← dig_eq]
      have y3 : dig y i + 1 < L := by omega
      obtain ⟨d1, d2⟩ := dig_brickGate y3
      have hx : x = (brickGate L D i y y3).1.2 := by
        refine finFunctionFinEquiv.symm.injective (funext fun j => Fin.ext ?_)
        rw [← dig_eq, ← dig_eq]
        by_cases hj : j = i
        · subst hj; omega
        · rw [d2 j hj, y2 j hj]
      exact Or.inl ⟨brickGate L D i y y3, (hG.2 _).2 (brickGate_mem (by change dig y i % 2 = p.1; omega) y3), Or.inr hx,
        by change dig y i % 2 = p.1; omega, d1, fun j hj => ⟨y2 j hj, (d2 j hj).trans (y2 j hj)⟩⟩

/-! ## The order of the layers -/

/-- From time `s` on, the first layer of direction `i` has parity `p`. -/
def Next (σ : ℕ → Fin D × Fin 2) (s : ℕ) (i : Fin D) (p : Fin 2) : Prop :=
  ∃ k, σ (s + k) = (i, p) ∧ ∀ k' < k, (σ (s + k')).1 ≠ i

theorem next_unique {σ : ℕ → Fin D × Fin 2} {s : ℕ} {i : Fin D} {p p' : Fin 2} (h : Next σ s i p)
    (h' : Next σ s i p') : p = p' := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨k', h1', h2'⟩ := h'
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd (by rw [h1]) (h2' k hk)
  · rw [h1] at h1'
    exact (Prod.ext_iff.1 h1').2
  · exact absurd (by rw [h1']) (h2 k' hk)

/-- Every type occurs in every window of `2 D` layers. -/
theorem exists_layer {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) (a : Fin D × Fin 2) :
    ∃ k < 2 * D, σ (s + k) = a := by
  obtain ⟨t, ht, rfl⟩ := hσ.2 a
  have h1 : s % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
  have h2 := Nat.div_add_mod s (2 * D)
  by_cases hc : s % (2 * D) ≤ t
  · refine ⟨t - s % (2 * D), by omega, ?_⟩
    rw [show s + (t - s % (2 * D)) = t + 2 * D * (s / (2 * D)) by omega, order_periodic hσ]
  · refine ⟨t + 2 * D - s % (2 * D), by omega, ?_⟩
    rw [show s + (t + 2 * D - s % (2 * D)) = t + 2 * D * (s / (2 * D) + 1) by rw [mul_add]; omega, order_periodic hσ]

/-- No type occurs twice in a window of `2 D` layers. -/
theorem layer_injOn {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) :
    Set.InjOn (fun k => σ (s + k)) (range (2 * D)) := by
  refine injOn_of_card_image_eq ?_
  have : (range (2 * D)).image (fun k => σ (s + k)) = univ := by
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨k, hk, h⟩ := exists_layer hσ s a
    exact mem_image.2 ⟨k, mem_range.2 hk, h⟩
  rw [this, card_univ, card_range, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem exists_next {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) (i : Fin D) :
    ∃ p, Next σ s i p := by
  classical
  obtain ⟨k, -, hk⟩ := exists_layer hσ s (i, 0)
  have hex : ∃ k, (σ (s + k)).1 = i := ⟨k, by rw [hk]⟩
  exact ⟨(σ (s + Nat.find hex)).2, Nat.find hex, Prod.ext (Nat.find_spec hex) rfl, fun k' hk' => Nat.find_min hex hk'⟩

/-- The layers of one direction alternate. -/
theorem next_after {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s : ℕ} {i : Fin D} {p p' : Fin 2}
    (h : σ s = (i, p)) (h' : Next σ (s + 1) i p') : p' = 1 - p := by
  have h2 : ∀ a b : Fin 2, a ≠ b → a = 1 - b := by decide
  refine h2 _ _ ?_
  rintro rfl
  obtain ⟨k, hk1, hk2⟩ := h'
  obtain ⟨t, ht, htσ⟩ := exists_layer hσ s (i, 1 - p')
  have hp : ∀ r : Fin 2, 1 - r ≠ r := by decide
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [add_zero, h] at htσ
    exact hp p' (Prod.ext_iff.1 htσ).2.symm
  have hkt : k ≤ t - 1 := by
    by_contra hc
    refine hk2 (t - 1) (by omega) ?_
    rw [show s + 1 + (t - 1) = s + t by omega, htσ]
  have := layer_injOn hσ s (mem_coe.2 (mem_range.2 (show 0 < 2 * D by omega)))
    (mem_coe.2 (mem_range.2 (show k + 1 < 2 * D by omega))) (by
      change σ (s + 0) = σ (s + (k + 1))
      rw [add_zero, h, ← hk1]
      congr 1
      omega)
  omega

theorem next_of_ne {σ : ℕ → Fin D × Fin 2} {s : ℕ} {i : Fin D} {p : Fin 2} (h : (σ s).1 ≠ i)
    (h' : Next σ (s + 1) i p) : Next σ s i p := by
  obtain ⟨k, hk1, hk2⟩ := h'
  refine ⟨k + 1, by rw [← hk1]; congr 1; omega, fun k' hk' => ?_⟩
  cases k' with
  | zero => exact h
  | succ k' =>
    rw [show s + (k' + 1) = s + 1 + k' by omega]
    exact hk2 k' (by omega)

/-- The number of layers of direction `i` among `m` layers from time `a` on. -/
def cnt (σ : ℕ → Fin D × Fin 2) (a m : ℕ) (i : Fin D) : ℕ := Nat.count (fun t => (σ (a + t)).1 = i) m

theorem two_mul_le_cnt {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (i : Fin D) {K m : ℕ} (a : ℕ)
    (h : 2 * D * K ≤ m) : 2 * K ≤ cnt σ a m i := by
  refine le_trans ?_ (Nat.count_monotone _ h)
  clear h
  induction K with
  | zero => exact Nat.zero_le _
  | succ K ih =>
    rw [mul_add, mul_one, mul_add, mul_one, Nat.count_add]
    refine add_le_add ih ?_
    obtain ⟨k0, h0, e0⟩ := exists_layer hσ (a + 2 * D * K) (i, 0)
    obtain ⟨k1, h1, e1⟩ := exists_layer hσ (a + 2 * D * K) (i, 1)
    have hne : k0 ≠ k1 := by
      rintro rfl
      rw [e0] at e1
      exact absurd (Prod.ext_iff.1 e1).2 (show (0 : Fin 2) ≠ 1 by decide)
    rw [Nat.count_eq_card_filter_range]
    refine (card_pair hne).ge.trans (card_le_card fun k hk => ?_)
    rw [mem_filter, mem_range, ← add_assoc]
    rcases mem_insert.1 hk with rfl | hk
    · exact ⟨h0, by rw [e0]⟩
    · rw [mem_singleton.1 hk]
      exact ⟨h1, by rw [e1]⟩

/-! ## The particle -/

/-- The distance, counted in gates, of the coordinate `X` to the target `(c, c + 1)`, if the next layer of this
direction has parity `p`: the distance of `c` to the left end of the bond that this layer has at `X`. -/
def gap (c : ℕ) (p : Fin 2) (X : ℕ) : ℕ := ((if X % 2 = p.1 then (X : ℤ) else X - 1) - c).natAbs

theorem gap_le {c X L : ℕ} (p : Fin 2) (hc : c + 1 < L) (hX : X < L) : gap c p X ≤ L := by
  unfold gap
  split_ifs <;> omega

theorem gap_near {c h X : ℕ} {p : Fin 2} (hg : gap c p X ≤ h) : c ≤ X + h ∧ X ≤ c + h + 1 := by
  unfold gap at hg
  split_ifs at hg <;> omega

/-- **The particle.** `Q` contains the box of the sites with coordinates within `h` of the bonds `(c i, c i + 1)`. The
support chain of `m` layers from `x` misses `Q` with probability at most the sum over the directions of the probability
that the walk of this coordinate is farther than `h`. `P i` is the parity of the next layer of direction `i`; the layers
act in the order of decreasing time. -/
theorem miss_le_sum_farProb (hq : 1 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {G : ℕ → List (Edge (L ^ D))} (hG : ∀ t, IsBrick (σ t) (G t)) {c : Fin D → ℕ} (hc : ∀ i, c i + 1 < L)
    {Q : Finset (Fin (L ^ D))} (hQ : ∀ x, (∀ i, c i ≤ dig x i + h ∧ dig x i ≤ c i + h + 1) → x ∈ Q) (a m : ℕ)
    (x : Fin (L ^ D)) (P : Fin D → Fin 2) (hP : ∀ i, Next σ (a + m) i (1 - P i)) :
    miss q ((List.range' a m).flatMap G) {x} Q ≤ ∑ i, farProb q h (cnt σ a m i) (gap (c i) (P i) (dig x i)) := by
  classical
  induction m generalizing x P with
  | zero =>
    have hnn : ∀ i ∈ (univ : Finset (Fin D)), 0 ≤ farProb q h (cnt σ a 0 i) (gap (c i) (P i) (dig x i)) := fun i _ => by
      simp only [cnt, Nat.count_zero, farProb]
      split_ifs <;> norm_num
    unfold miss
    rw [List.range'_zero, List.flatMap_nil, suppEx_nil, id]
    split_ifs with h1
    · exact sum_nonneg hnn
    · have h2 : ∃ i, ¬ gap (c i) (P i) (dig x i) ≤ h := by
        by_contra h3
        push Not at h3
        exact h1 ⟨x, mem_singleton_self x, hQ x fun i => gap_near (h3 i)⟩
      obtain ⟨i, hi⟩ := h2
      refine le_trans (le_of_eq ?_) (single_le_sum hnn (mem_univ i))
      simp only [cnt, Nat.count_zero, farProb, ite_eq_right hi]
  | succ m ih =>
    rw [List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton, miss_append]
    have hG' := hG (a + m)
    rcases hip : σ (a + m) with ⟨i, p⟩
    rw [hip] at hG'
    have hPi : P i = p := by
      have h1 := next_after hσ hip (hP i)
      have h2 : ∀ a b : Fin 2, 1 - a = 1 - b → a = b := by decide
      exact h2 _ _ h1
    have hP' : ∀ j, Next σ (a + m) j (1 - Function.update P i (1 - p) j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, show (1 - (1 - p) : Fin 2) = p from (by decide : ∀ r : Fin 2, 1 - (1 - r) = r) p]
        exact ⟨0, hip, fun k' hk' => absurd hk' (Nat.not_lt_zero k')⟩
      · rw [Function.update_of_ne hj]
        exact next_of_ne (by rw [hip]; exact Ne.symm hj) (hP j)
    set E := ∑ j ∈ univ.erase i, farProb q h (cnt σ a m j) (gap (c j) (P j) (dig x j)) with hE
    have hcnt : ∀ j, cnt σ a (m + 1) j = cnt σ a m j + if i = j then 1 else 0 := fun j => by
      unfold cnt
      rw [Nat.count_succ, hip]
    have hrhs : ∑ j, farProb q h (cnt σ a (m + 1) j) (gap (c j) (P j) (dig x j)) =
        farProb q h (cnt σ a m i + 1) (gap (c i) p (dig x i)) + E := by
      rw [← add_sum_erase univ _ (mem_univ i), hcnt i, ite_eq_left rfl, hPi]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [hcnt j, ite_eq_right (ne_of_mem_erase hj).symm, add_zero]
    set f := fun T => miss q ((List.range' a m).flatMap G) T Q with hf
    have hfa : Antitone f := miss_antitone hq _ Q
    have hy : ∀ y, (∀ j, j ≠ i → dig y j = dig x j) →
        f {y} ≤ farProb q h (cnt σ a m i) (gap (c i) (1 - p) (dig y i)) + E := by
      intro y hyx
      refine (ih y _ hP').trans_eq ?_
      rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj), hyx j (ne_of_mem_erase hj)]
    rw [hrhs]
    have hp2 : ((1 - p : Fin 2) : ℕ) = 1 - p.1 := (by decide : ∀ r : Fin 2, ((1 - r : Fin 2) : ℕ) = 1 - r.1) p
    have hplt := p.2
    have hci := hc i
    rcases gate_or_idle hG' x with ⟨e, he, hxe, e1, e2, e3⟩ | ⟨hno, hidle⟩
    · refine (suppEx_touch hq hxe _ hG'.1 he hfa).trans ?_
      have f1 := hy e.1.1 fun j hj => (e3 j hj).1
      have f2 := hy e.1.2 fun j hj => (e3 j hj).2
      have f3 : f {e.1.1, e.1.2} ≤ f {e.1.1} := hfa (by simp)
      have f4 : f {e.1.1, e.1.2} ≤ f {e.1.2} := hfa (by simp)
      have hA := coefA_nonneg hq
      have hB := coefB_nonneg q
      have hAB := coefA_add_two_coefB q
      set Y := dig e.1.1 i with hY
      have hX : gap (c i) p (dig x i) = ((Y : ℤ) - c i).natAbs := by
        unfold gap
        rcases hxe with h1 | h1
        · rw [h1, ← hY, ite_eq_left e1]
        · rw [h1, e2, ite_eq_right (by omega)]
          congr 1
          push_cast
          ring
      have g1 : gap (c i) (1 - p) Y = ((Y : ℤ) - 1 - c i).natAbs := by
        unfold gap
        rw [ite_eq_right (by omega)]
      have g2 : gap (c i) (1 - p) (dig e.1.2 i) = ((Y : ℤ) + 1 - c i).natAbs := by
        unfold gap
        rw [e2, ite_eq_left (by omega)]
        push_cast
        rfl
      rw [g1] at f1
      rw [g2] at f2
      rw [hX]
      have combine : ∀ {u v s t : ℝ}, u ≤ s + E → v ≤ t + E → f {e.1.1, e.1.2} ≤ u →
          coefA q * f {e.1.1, e.1.2} + coefB q * u + coefB q * v ≤ coefP q * s + (1 - coefP q) * t + E := by
        intro u v s t hu hv hw
        rw [one_sub_coefP, coefP_eq]
        have a1 := mul_le_mul_of_nonneg_left (hw.trans hu) hA
        have a2 := mul_le_mul_of_nonneg_left hu hB
        have a3 := mul_le_mul_of_nonneg_left hv hB
        have a4 : E = (coefA q + coefB q + coefB q) * E := by rw [hAB, one_mul]
        linarith only [a1, a2, a3, a4]
      rcases lt_trichotomy (Y : ℤ) (c i) with hlt | heq | hgt
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, ((Y : ℤ) - c i).natAbs = d + 1 := ⟨((Y : ℤ) - c i).natAbs - 1, by omega⟩
        rw [hd]
        rw [show ((Y : ℤ) - 1 - c i).natAbs = d + 2 by omega] at f1
        rw [show ((Y : ℤ) + 1 - c i).natAbs = d by omega] at f2
        have := combine f2 f1 f4
        simp only [farProb]
        linarith only [this]
      · rw [show ((Y : ℤ) - c i).natAbs = 0 by omega]
        rw [show ((Y : ℤ) - 1 - c i).natAbs = 1 by omega] at f1
        rw [show ((Y : ℤ) + 1 - c i).natAbs = 1 by omega] at f2
        have := combine f1 f2 f3
        simp only [farProb]
        linarith only [this]
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, ((Y : ℤ) - c i).natAbs = d + 1 := ⟨((Y : ℤ) - c i).natAbs - 1, by omega⟩
        rw [hd]
        rw [show ((Y : ℤ) - 1 - c i).natAbs = d by omega] at f1
        rw [show ((Y : ℤ) + 1 - c i).natAbs = d + 2 by omega] at f2
        have := combine f1 f2 f3
        simp only [farProb]
        linarith only [this]
    · refine (suppEx_untouched hq _ hno hfa).trans ((hy x fun _ _ => rfl).trans (add_le_add_left ?_ E))
      have : gap (c i) p (dig x i) = gap (c i) (1 - p) (dig x i) + 1 := by
        unfold gap
        rcases hidle with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, ite_eq_right (by omega), ite_eq_left (by omega)]
          omega
        · rw [ite_eq_left h2, ite_eq_right (by omega)]
          omega
      rw [this]
      exact farProb_le_succ _ _

end StrongDesign.GridSpeed

end
