import Designs.TwoCopies.Criteria.SameKernel
import Designs.TwoCopies.FlipRatio.OneGate
import Results.Strong.Relative

/-!
# Pair flips under the layers of one-dimensional brickwork

`brickCol q n s T τ` is the probability of reaching the label `τ` as a function of the starting label, for `T` layers of
brickwork on the open chain. One more layer is one more round of weighted means (`brickCol_succ`).
`BrickFlip q n s T τ w` says that flipping any adjacent pair of signs lowers this function at most by the factor `w`, and
that it does not change under the flip of a pair on which the last layer acted.

* `brickFlip_one`: after one layer the bound holds with `w = 0`;
* `brickFlip_succ`: one more layer replaces `w` by `flipGain (eta q) w ^ 2`. A pair on which the layer does not act was
  acted on by the layer before, so its bound was `1`, and it shares a site with at most two pairs of the layer;
* `brickFlip_compare`: two labels of equal parity are connected by at most `n - 1` flips of adjacent pairs, so the
  function changes at most by the factor `w ^ (n - 1)` between them.
-/

open Finset

noncomputable section

namespace BlockEquilibration

open StrongDesign (toGate toGateList toGateList_get)
open StrongKDesign (pathEdge chainLayer chainBrickwork)

variable {n : ℕ} {q : ℝ}

/-- The gate on the sites `i` and `i + 1` of the chain. -/
def pathGate (n : ℕ) (i : Fin (n - 1)) : Gate n := toGate (pathEdge n i)

theorem pathGate_fst (i : Fin (n - 1)) : (pathGate n i).fst.1 = i.1 := rfl

theorem pathGate_snd (i : Fin (n - 1)) : (pathGate n i).snd.1 = i.1 + 1 := rfl

/-! ## One layer -/

/-- The gates on the pairs of `I`, one after the other; the last pair of the list comes first. -/
def applyGates (q : ℝ) (I : List (Fin (n - 1))) (f : Config n → ℝ) : Config n → ℝ :=
  I.foldr (fun i g => (gateKernel q (pathGate n i)).mulVec g) f

theorem applyGates_cons (i : Fin (n - 1)) (I : List (Fin (n - 1))) (f : Config n → ℝ) :
    applyGates q (i :: I) f = (gateKernel q (pathGate n i)).mulVec (applyGates q I f) := rfl

theorem applyGates_nonneg (hq : 1 < q) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (I : List (Fin (n - 1))) :
    ∀ x, 0 ≤ applyGates q I f x := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact mulVec_gate_nonneg hq _ ih

/-- The pairs of the parity of the layer: the bound is `1` once the gate has acted, and does not change before. -/
theorem flipLe_applyGates_same (hq : 1 < q) {f : Config n → ℝ} {w : ℝ} {p : ℕ}
    (h : ∀ i, FlipLe f (pathGate n i) w) (I : List (Fin (n - 1))) (hI : ∀ j ∈ I, j.1 % 2 = p)
    (i : Fin (n - 1)) (hi : i.1 % 2 = p) : FlipLe (applyGates q I f) (pathGate n i) (if i ∈ I then 1 else w) := by
  induction I with
  | nil => simpa [applyGates] using h i
  | cons j I ih =>
    have hj := hI j (by simp)
    rw [applyGates_cons]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left (by simp)]
      exact flipLe_gate_self q _ _
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have e : i ∈ j :: I ↔ i ∈ I := by simp [hij]
      rw [if_congr e rfl rfl]
      refine flipLe_gate_of_disjoint hq ?_ ?_ (ih fun j' hj' => hI j' (by simp [hj']))
      · rw [Fin.ext_iff, Fin.ext_iff, pathGate_fst, pathGate_fst, pathGate_snd]
        omega
      · rw [Fin.ext_iff, Fin.ext_iff, pathGate_snd, pathGate_fst, pathGate_snd]
        omega

open Classical in
/-- The pairs of the other parity: each of the two neighbouring gates costs one factor `flipGain (eta q) w`. -/
theorem flipLe_applyGates_other (hq : 1 < q) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) {w : ℝ} (h0 : 0 ≤ w)
    (h1 : w ≤ 1) {p : ℕ} (h : ∀ i, FlipLe f (pathGate n i) w) (I : List (Fin (n - 1)))
    (hI : ∀ j ∈ I, j.1 % 2 = p) (i : Fin (n - 1)) (hi : i.1 % 2 ≠ p) (hfi : FlipLe f (pathGate n i) 1) :
    FlipLe (applyGates q I f) (pathGate n i)
      ((if ∃ j ∈ I, j.1 + 1 = i.1 then flipGain (eta q) w else 1) *
        (if ∃ j ∈ I, j.1 = i.1 + 1 then flipGain (eta q) w else 1)) := by
  have hg := flipGain_nonneg (eta_le_one hq) h0 h1
  induction I with
  | nil => simpa [applyGates] using hfi
  | cons j I ih =>
    have hj := hI j (by simp)
    have hI' : ∀ j' ∈ I, j'.1 % 2 = p := fun j' hj' => hI j' (by simp [hj'])
    have ih := ih hI'
    have hgj := flipLe_applyGates_same hq h I hI' j hj
    have hw0 : 0 ≤ (if j ∈ I then 1 else w) := by split_ifs <;> linarith
    have hw1 : (if j ∈ I then 1 else w) ≤ 1 := by split_ifs <;> linarith
    have hpos : 0 ≤ (if ∃ j ∈ I, j.1 + 1 = i.1 then flipGain (eta q) w else 1) *
        (if ∃ j ∈ I, j.1 = i.1 + 1 then flipGain (eta q) w else 1) := by
      refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
    have e1 : (∃ j' ∈ j :: I, j'.1 + 1 = i.1) ↔ (j.1 + 1 = i.1 ∨ ∃ j' ∈ I, j'.1 + 1 = i.1) := by simp
    have e2 : (∃ j' ∈ j :: I, j'.1 = i.1 + 1) ↔ (j.1 = i.1 + 1 ∨ ∃ j' ∈ I, j'.1 = i.1 + 1) := by simp
    rw [applyGates_cons, if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    have hnn := applyGates_nonneg hq hf I
    by_cases ha : j.1 + 1 = i.1
    · have hb : ¬ j.1 = i.1 + 1 := by omega
      have hs := flipLe_gate_of_share hq hnn (e := pathGate n j) (e' := pathGate n i) (Or.inr (by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, pathGate_fst, pathGate_fst, pathGate_snd,
          pathGate_snd]
        omega)) hw0 hw1 hpos hgj ih
      have hA : j ∉ I → ¬ ∃ j' ∈ I, j'.1 + 1 = i.1 := by
        rintro hjI ⟨j', h1, h2⟩
        exact hjI ((Fin.ext (by omega) : j' = j) ▸ h1)
      convert hs using 1
      by_cases hjI : j ∈ I
      · have hA' : ∃ j' ∈ I, j'.1 + 1 = i.1 := ⟨j, hjI, ha⟩
        simp only [ha, hb, hjI, hA', true_or, false_or, ite_true, flipGain_one, mul_one]
      · simp only [ha, hb, hjI, hA hjI, true_or, false_or, ite_true, ite_false, one_mul]
        ring
    · by_cases hb : j.1 = i.1 + 1
      · have hs := flipLe_gate_of_share hq hnn (e := pathGate n j) (e' := pathGate n i) (Or.inl (by
          rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, pathGate_fst, pathGate_fst, pathGate_snd,
            pathGate_snd]
          omega)) hw0 hw1 hpos hgj ih
        have hB : j ∉ I → ¬ ∃ j' ∈ I, j'.1 = i.1 + 1 := by
          rintro hjI ⟨j', h1, h2⟩
          exact hjI ((Fin.ext (by omega) : j' = j) ▸ h1)
        have ha' : ¬ i.1 + 1 + 1 = i.1 := by omega
        convert hs using 1
        by_cases hjI : j ∈ I
        · have hB' : ∃ j' ∈ I, j'.1 = i.1 + 1 := ⟨j, hjI, hb⟩
          simp only [ha', hb, hjI, hB', true_or, false_or, ite_true, flipGain_one, mul_one]
        · simp only [ha', hb, hjI, hB hjI, true_or, false_or, ite_true, ite_false, mul_one]
      · simp only [ha, hb, false_or]
        have hij : ¬ j.1 = i.1 := fun h => hi (h ▸ hj)
        refine flipLe_gate_of_disjoint hq ?_ ?_ ih
        · rw [Fin.ext_iff, Fin.ext_iff, pathGate_fst, pathGate_fst, pathGate_snd]
          exact fun h => h.elim hij hb
        · rw [Fin.ext_iff, Fin.ext_iff, pathGate_snd, pathGate_fst, pathGate_snd]
          exact fun h => h.elim ha fun h => hij (Nat.succ.inj h)

/-! ## Brickwork -/

/-- The probability of reaching `τ` in `T` layers of brickwork, as a function of the starting label. -/
def brickCol (q : ℝ) (n s T : ℕ) (τ : Config n) : Config n → ℝ := fun σ =>
  schedKernel q (toGateList (chainBrickwork n s T).get) σ τ

theorem schedKernel_map_append (I : List (Fin (n - 1))) (S : List (Gate n)) (τ : Config n) :
    (fun σ => schedKernel q (I.map (pathGate n) ++ S) σ τ) = applyGates q I fun σ => schedKernel q S σ τ := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [applyGates_cons, ← ih]
    funext σ
    simp only [List.map_cons, List.cons_append, schedKernel, List.prod_cons, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]

/-- The pairs of the layer of parity `r`, the last one first. -/
def layerIdx (n r : ℕ) : List (Fin (n - 1)) := ((List.finRange (n - 1)).filter fun i => i.1 % 2 = r).reverse

theorem mem_layerIdx {r : ℕ} {i : Fin (n - 1)} : i ∈ layerIdx n r ↔ i.1 % 2 = r := by
  simp [layerIdx]

theorem toGateList_chainBrickwork_succ (n s T : ℕ) :
    toGateList (chainBrickwork n s (T + 1)).get =
      (layerIdx n ((s + T) % 2)).map (pathGate n) ++ toGateList (chainBrickwork n s T).get := by
  have h : chainBrickwork n s (T + 1) = chainBrickwork n s T ++ chainLayer n ((s + T) % 2) := by
    unfold chainBrickwork
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  rw [toGateList_get, toGateList_get, h, List.map_append, List.reverse_append, chainLayer, layerIdx, List.map_map,
    List.map_reverse]
  rfl

theorem brickCol_succ (s T : ℕ) (τ : Config n) :
    brickCol q n s (T + 1) τ = applyGates q (layerIdx n ((s + T) % 2)) (brickCol q n s T τ) := by
  unfold brickCol
  rw [toGateList_chainBrickwork_succ, schedKernel_map_append]

theorem brickCol_nonneg (hq : 1 < q) (s T : ℕ) (τ : Config n) : ∀ x, 0 ≤ brickCol q n s T τ x := by
  induction T with
  | zero =>
    intro x
    have : toGateList (chainBrickwork n s 0).get = [] := by rw [toGateList_get]; simp [chainBrickwork]
    rw [brickCol, this, schedKernel, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ T ih =>
    rw [brickCol_succ]
    exact applyGates_nonneg hq ih _

/-- After `T` layers the flip of a pair lowers the function at most by `w`, and by nothing if the last layer acted on the
pair. -/
def BrickFlip (q : ℝ) (n s T : ℕ) (τ : Config n) (w : ℝ) : Prop :=
  (∀ i : Fin (n - 1), i.1 % 2 ≠ (s + T) % 2 → FlipLe (brickCol q n s T τ) (pathGate n i) 1) ∧
    ∀ i, FlipLe (brickCol q n s T τ) (pathGate n i) w

theorem flipLe_active (hq : 1 < q) (s T : ℕ) (τ : Config n) (i : Fin (n - 1)) (hi : i.1 % 2 ≠ (s + (T + 1)) % 2) :
    FlipLe (brickCol q n s (T + 1) τ) (pathGate n i) 1 := by
  have hi' : i.1 % 2 = (s + T) % 2 := by omega
  have h := flipLe_applyGates_same hq (w := 0) (f := brickCol q n s T τ)
    (fun i x => by rw [zero_mul]; exact brickCol_nonneg hq s T τ x) (layerIdx n ((s + T) % 2))
    (fun j hj => mem_layerIdx.1 hj) i hi'
  rwa [ite_eq_left (mem_layerIdx.2 hi'), ← brickCol_succ] at h

theorem brickFlip_one (hq : 1 < q) (s : ℕ) (τ : Config n) : BrickFlip q n s 1 τ 0 :=
  ⟨flipLe_active hq s 0 τ, fun i x => by rw [zero_mul]; exact brickCol_nonneg hq s 1 τ x⟩

theorem brickFlip_succ (hq : 1 < q) {s T : ℕ} {τ : Config n} {w w' : ℝ} (h : BrickFlip q n s T τ w) (h0 : 0 ≤ w)
    (h1 : w ≤ 1) (hw' : w' ≤ flipGain (eta q) w ^ 2) : BrickFlip q n s (T + 1) τ w' := by
  classical
  have hg0 := flipGain_nonneg (eta_le_one hq) h0 h1
  have hg1 := flipGain_le_one (eta_nonneg hq) h0 h1
  have hnn := brickCol_nonneg hq s (T + 1) τ
  refine ⟨flipLe_active hq s T τ, fun i => ?_⟩
  by_cases hi : i.1 % 2 = (s + T) % 2
  · refine (flipLe_active hq s T τ i (by omega)).mono hnn (hw'.trans ?_)
    exact pow_le_one₀ hg0 hg1
  · have h2 := flipLe_applyGates_other hq (brickCol_nonneg hq s T τ) h0 h1 h.2 (layerIdx n ((s + T) % 2))
      (fun j hj => mem_layerIdx.1 hj) i hi (h.1 i hi)
    rw [← brickCol_succ] at h2
    refine h2.mono hnn (hw'.trans ?_)
    rw [sq]
    refine mul_le_mul ?_ ?_ hg0 ?_ <;> split_ifs <;> linarith

/-! ## From one flip to all labels -/

theorem parity_gate_flip (e : Gate n) (x : Config n) : parity (e.flip x) = parity x := by
  have h : ∀ y : Config n, parity y = charF univ y := fun _ => rfl
  rw [h, h, charF_split univ (e.flip x) e.ne, charF_split univ x e.ne, charF_flip_rest, flip_fst, flip_snd, spin_not,
    spin_not]
  simp

theorem spin_ne_zero (b : Bool) : spin b ≠ 0 := by cases b <;> norm_num [spin]

/-- Two labels of equal parity that agree on all sites but the last are equal. -/
theorem eq_of_parity_eq {x y : Config n} (h : parity x = parity y) (hxy : ∀ i : Fin n, i.1 < n - 1 → x i = y i) :
    x = y := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have hc : ∀ i : Fin m, x i.castSucc = y i.castSucc := fun i => hxy _ (by simp)
    unfold parity at h
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Finset.prod_congr rfl fun i _ => by rw [hc i]] at h
    have h2 := mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => spin_ne_zero _) h
    funext i
    refine Fin.lastCases ?_ hc i
    revert h2
    cases x (Fin.last m) <;> cases y (Fin.last m) <;> norm_num [spin]

/-- `k` flips make the first `k` sites agree. -/
theorem exists_flips {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (h : ∀ i, FlipLe f (pathGate n i) w) (x y : Config n) (k : ℕ) (hk : k ≤ n - 1) :
    ∃ z, (∀ i : Fin n, i.1 < k → z i = y i) ∧ parity z = parity x ∧ w ^ k * f x ≤ f z := by
  induction k with
  | zero => exact ⟨x, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz, hp, hle⟩ := ih (by omega)
    have hk' : k < n - 1 := hk
    set e := pathGate n ⟨k, hk'⟩ with he
    have hpow : w ^ (k + 1) * f x ≤ w * f z := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hle h0
    by_cases hzk : z e.fst = y e.fst
    · refine ⟨z, fun i hi => ?_, hp, hpow.trans (mul_le_of_le_one_left (hf z) h1)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact hz i hi
      · rwa [show i = e.fst from Fin.ext hi]
    · refine ⟨e.flip z, fun i hi => ?_, (parity_gate_flip e z).trans hp, hpow.trans ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · have h1 : i ≠ e.fst := fun h => by
            have := congrArg Fin.val h
            rw [he, pathGate_fst] at this
            exact hi.ne this
          have h2 : i ≠ e.snd := fun h => by
            have := congrArg Fin.val h
            rw [he, pathGate_snd] at this
            simp only at this
            omega
          simpa [Gate.flip, h1, h2] using hz i hi
        · rw [show i = e.fst from Fin.ext hi, flip_fst]
          revert hzk
          cases z e.fst <;> cases y e.fst <;> simp
      · have := h ⟨k, hk'⟩ (e.flip z)
        rwa [← he, flip_flip] at this

theorem brickFlip_compare (hq : 1 < q) {s T : ℕ} {τ : Config n} {w : ℝ} (h : BrickFlip q n s T τ w) (h0 : 0 ≤ w)
    (h1 : w ≤ 1) {x y : Config n} (hxy : parity x = parity y) :
    w ^ (n - 1) * brickCol q n s T τ x ≤ brickCol q n s T τ y := by
  obtain ⟨z, hz, hp, hle⟩ := exists_flips (brickCol_nonneg hq s T τ) h0 h1 h.2 x y (n - 1) le_rfl
  rwa [eq_of_parity_eq (hp.trans hxy) hz] at hle

end BlockEquilibration

end
