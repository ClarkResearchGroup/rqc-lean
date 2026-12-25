import Misc.Designs.BlockEquilibration.WallCost.Basic

/-!
# Lemma 5.3: the wall cost of hypercube layers

`hypercubeMstar : HypercubeMstar`: for `d ≥ 2`, `L` hypercube layers in cyclic order of directions have
`m* ≥ 2L + 2 - 2d` (note `wall_cost.md`, Lemma 5.3).

Proof, as in the note. A hypercube layer in direction `k` is a perfect matching of the pairs `{x, x ⊕ 2^k}`.
* `layer_ge`: for a matching `M`, a wall from `A` through `M ++ W` costs at least the number of crossed gates
  of `M` plus `m*(W; B)` for a set `B` that agrees with `A` off the crossed pairs and is closed under `M`.
* `dvd_card`: if `A` is closed under the translations `x ↦ x ⊕ 2^j` (`j ∈ J`), the number of cut `k`-edges is a
  multiple of `2^|J|`.
* `main_bound`: potential argument by induction on the number of remaining layers: if `A` is live and closed under
  the directions of the last `r` layers, then the remaining `m` layers cost at least `2m + 2r - 2(d-1)`.
  A zero-cost layer keeps `A` and raises `r`; a costly layer costs `≥ 2^r ≥ 2r` and leaves `r = 1`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-! ## Layers that are matchings -/

namespace HcWall

variable {n : ℕ}

/-- The gate `e` is disjoint from `f`. -/
private def GDisj (e f : Gate n) : Prop :=
  e.fst ≠ f.fst ∧ e.fst ≠ f.snd ∧ e.snd ≠ f.fst ∧ e.snd ≠ f.snd

/-- Number of gates of `M` crossed by `A`. -/
private def cutN (M : List (Gate n)) (A : Finset (Fin n)) : ℕ :=
  (M.filter fun e => decide (IsCross A e)).length

/-- Every gate of `M` has both endpoints on the same side of `B`. -/
private def Cls (M : List (Gate n)) (B : Finset (Fin n)) : Prop :=
  ∀ e ∈ M, (e.fst ∈ B ↔ e.snd ∈ B)

/-- `B` agrees with `A` outside the endpoints of gates of `M` crossed by `A`. -/
private def Res (M : List (Gate n)) (A B : Finset (Fin n)) : Prop :=
  ∀ x, (∃ e ∈ M, IsCross A e ∧ (x = e.fst ∨ x = e.snd)) ∨ (x ∈ A ↔ x ∈ B)

/-- `A'` is a resolution of the gate `e` at `A`: unchanged off the endpoints of `e`, `e` uncrossed. -/
private def StepOK (e : Gate n) (A A' : Finset (Fin n)) : Prop :=
  (∀ x, x ≠ e.fst → x ≠ e.snd → (x ∈ A ↔ x ∈ A')) ∧ (e.fst ∈ A' ↔ e.snd ∈ A') ∧
    (¬ IsCross A e → ∀ x, x ∈ A ↔ x ∈ A')

private theorem stepOK_self {e : Gate n} {A : Finset (Fin n)} (h : ¬ IsCross A e) : StepOK e A A := by
  exact ⟨fun _ _ _ => Iff.rfl, not_not.1 h, fun _ _ => Iff.rfl⟩

private theorem stepOK_union {e : Gate n} {A : Finset (Fin n)} (hc : IsCross A e) :
    StepOK e A (A ∪ {e.fst, e.snd}) :=
  ⟨fun x h1 h2 => by simp [h1, h2], by simp, fun h => absurd hc h⟩

private theorem stepOK_sdiff {e : Gate n} {A : Finset (Fin n)} (hc : IsCross A e) :
    StepOK e A (A \ {e.fst, e.snd}) :=
  ⟨fun x h1 h2 => by simp [h1, h2], by simp, fun h => absurd hc h⟩

private theorem cross_congr {e f : Gate n} {A A' : Finset (Fin n)} (hd : GDisj e f) (h : StepOK e A A') :
    IsCross A' f ↔ IsCross A f := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  unfold IsCross
  rw [(h.1 f.fst h1.symm h3.symm).symm, (h.1 f.snd h2.symm h4.symm).symm]

private theorem step_combine {e : Gate n} {M : List (Gate n)} {A A' B : Finset (Fin n)}
    (hd : ∀ f ∈ M, GDisj e f) (hA' : StepOK e A A') (hB1 : Cls M B) (hB2 : Res M A' B) :
    Cls (e :: M) B ∧ Res (e :: M) A B := by
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have h1 := hB2 f.fst
      have h2 := hB2 f.snd
      have n1 : ¬ ∃ g ∈ M, IsCross A' g ∧ (f.fst = g.fst ∨ f.fst = g.snd) := by
        rintro ⟨g, hg, -, h | h⟩
        · exact (hd g hg).1 h
        · exact (hd g hg).2.1 h
      have n2 : ¬ ∃ g ∈ M, IsCross A' g ∧ (f.snd = g.fst ∨ f.snd = g.snd) := by
        rintro ⟨g, hg, -, h | h⟩
        · exact (hd g hg).2.2.1 h
        · exact (hd g hg).2.2.2 h
      simp only [n1, false_or] at h1
      simp only [n2, false_or] at h2
      rw [← h1, ← h2]; exact hA'.2.1
    · exact hB1 f hf
  · intro x
    rcases hB2 x with ⟨f, hf, hc, hx⟩ | hx
    · exact Or.inl ⟨f, List.mem_cons_of_mem _ hf, (cross_congr (hd f hf) hA').1 hc, hx⟩
    · by_cases hc : IsCross A e
      · by_cases h1 : x = e.fst
        · exact Or.inl ⟨e, List.mem_cons_self .., hc, Or.inl h1⟩
        · by_cases h2 : x = e.snd
          · exact Or.inl ⟨e, List.mem_cons_self .., hc, Or.inr h2⟩
          · exact Or.inr ((hA'.1 x h1 h2).trans hx)
      · exact Or.inr ((hA'.2.2 hc x).trans hx)

private theorem exists_stepOK (e : Gate n) (A : Finset (Fin n)) : ∃ A', StepOK e A A' := by
  by_cases hc : IsCross A e
  · exact ⟨_, stepOK_union hc⟩
  · exact ⟨A, stepOK_self hc⟩

private theorem exists_res (M : List (Gate n)) (hM : IsMatching M) (A : Finset (Fin n)) :
    ∃ B, Cls M B ∧ Res M A B := by
  induction M generalizing A with
  | nil => exact ⟨A, by simp [Cls], fun x => Or.inr Iff.rfl⟩
  | cons e M ih =>
    rw [IsMatching, List.pairwise_cons] at hM
    obtain ⟨A', hA'⟩ := exists_stepOK e A
    obtain ⟨B, hB1, hB2⟩ := ih hM.2 A'
    exact ⟨B, step_combine (fun f hf => hM.1 f hf) hA' hB1 hB2⟩

private theorem cutN_congr {e : Gate n} {M : List (Gate n)} {A A' : Finset (Fin n)}
    (hd : ∀ f ∈ M, GDisj e f) (hA' : StepOK e A A') : cutN M A' = cutN M A := by
  unfold cutN
  congr 1
  apply List.filter_congr
  intro f hf
  simp only [decide_eq_decide]
  exact cross_congr (hd f hf) hA'

/-- A wall from `A` through `M ++ W` pays the crossed gates of `M` and then continues from a resolution `B`. -/
private theorem layer_ge (M : List (Gate n)) (hM : IsMatching M) (W : List (Gate n)) (A : Finset (Fin n)) :
    ∃ B, Cls M B ∧ Res M A B ∧ (cutN M A : ℕ∞) + mstarFrom W B ≤ mstarFrom (M ++ W) A := by
  induction M generalizing A with
  | nil =>
    refine ⟨A, by simp [Cls], fun x => Or.inr Iff.rfl, ?_⟩
    simp [cutN]
  | cons e M ih =>
    rw [IsMatching, List.pairwise_cons] at hM
    have hd : ∀ f ∈ M, GDisj e f := fun f hf => hM.1 f hf
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · obtain ⟨A', hA', hmin⟩ : ∃ A', StepOK e A A' ∧
            min (mstarFrom (M ++ W) (A ∪ {e.fst, e.snd})) (mstarFrom (M ++ W) (A \ {e.fst, e.snd})) =
              mstarFrom (M ++ W) A' := by
          rcases min_choice (mstarFrom (M ++ W) (A ∪ {e.fst, e.snd}))
              (mstarFrom (M ++ W) (A \ {e.fst, e.snd})) with h | h
          · exact ⟨_, stepOK_union hc, h⟩
          · exact ⟨_, stepOK_sdiff hc, h⟩
        obtain ⟨B, hB1, hB2, hB3⟩ := ih hM.2 A'
        obtain ⟨h1, h2⟩ := step_combine hd hA' hB1 hB2
        refine ⟨B, h1, h2, ?_⟩
        have hcut : cutN (e :: M) A = cutN M A' + 1 := by
          rw [cutN_congr hd hA']
          unfold cutN
          rw [List.filter_cons_of_pos (by simpa using hc)]
          rfl
        rw [List.cons_append, mstarFrom_cons_cross hA hc, hmin, hcut]
        calc ((cutN M A' + 1 : ℕ) : ℕ∞) + mstarFrom W B = 1 + ((cutN M A' : ℕ∞) + mstarFrom W B) := by
              push_cast; ring
          _ ≤ _ := by gcongr
      · have hA' : StepOK e A A := stepOK_self hc
        obtain ⟨B, hB1, hB2, hB3⟩ := ih hM.2 A
        obtain ⟨h1, h2⟩ := step_combine hd hA' hB1 hB2
        refine ⟨B, h1, h2, ?_⟩
        have hcut : cutN (e :: M) A = cutN M A := by
          unfold cutN
          rw [List.filter_cons_of_neg (by simpa using hc)]
        rw [List.cons_append, mstarFrom_cons_not_cross hA hc, hcut]
        exact hB3
    · obtain ⟨B, hB1, hB2⟩ := exists_res (e :: M) (by rw [IsMatching, List.pairwise_cons]; exact hM) A
      refine ⟨B, hB1, hB2, ?_⟩
      rw [List.cons_append, mstarFrom_of_not_live hA]
      exact le_top

/-! ## Bit manipulation -/

section Bits

variable {d : ℕ}

private theorem add_pow_eq_or (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ||| 2 ^ i := by
  have hr : x % 2 ^ (i + 1) < 2 ^ i := by
    rw [Nat.mod_pow_succ]
    have h0 : x / 2 ^ i % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
      rcases this with h1 | h1
      · exact h1
      · simp [h1] at h
    rw [h0]; simpa using Nat.mod_lt x (Nat.two_pow_pos i)
  have hr' : x % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx : x = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| x % 2 ^ (i + 1) := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr']
    exact (Nat.div_add_mod x (2 ^ (i + 1))).symm
  have hlt : x % 2 ^ (i + 1) + 2 ^ i < 2 ^ (i + 1) := by
    have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    generalize x % 2 ^ (i + 1) = r at hr ⊢
    omega
  have hsum : x + 2 ^ i = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| (x % 2 ^ (i + 1) ||| 2 ^ i) := by
    rw [Nat.or_two_pow_eq_add_of_lt hr, ← Nat.two_pow_add_eq_or_of_lt hlt]
    have := Nat.div_add_mod x (2 ^ (i + 1))
    omega
  rw [hsum]
  conv_rhs => rw [hx]
  rw [Nat.or_assoc]

private theorem add_pow_eq_xor (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ^^^ 2 ^ i := by
  rw [add_pow_eq_or x i h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hj : i = j
  · subst hj; simp [h]
  · simp [hj]

/-- Flip bit `i`. -/
private def flp (d i : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if h : x.val ^^^ 2 ^ i < 2 ^ d then ⟨x.val ^^^ 2 ^ i, h⟩ else x

private theorem flp_val {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : (flp d i x).val = x.val ^^^ 2 ^ i := by
  have : x.val ^^^ 2 ^ i < 2 ^ d := Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by norm_num) hi)
  simp [flp, this]

private theorem testBit_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) (j : ℕ) :
    (flp d i x).val.testBit j = if j = i then !x.val.testBit i else x.val.testBit j := by
  rw [flp_val hi, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j = i
  · subst hj; simp
  · have : ¬ (i = j) := fun h => hj h.symm
    simp [hj, this]

private theorem fin_ext_bits {x y : Fin (2 ^ d)} (h : ∀ j, x.val.testBit j = y.val.testBit j) : x = y :=
  Fin.ext (Nat.eq_of_testBit_eq h)

private theorem flp_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : flp d i (flp d i x) = x :=
  fin_ext_bits fun j => by
    simp only [testBit_flp hi]
    by_cases hj : j = i <;> simp [hj]

private theorem flp_bit_self {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) :
    (flp d i x).val.testBit i = !x.val.testBit i := by
  simp [testBit_flp hi]

private theorem flp_bit_ne {i j : ℕ} (hi : i < d) (x : Fin (2 ^ d)) (hj : j ≠ i) :
    (flp d i x).val.testBit j = x.val.testBit j := by
  simp [testBit_flp hi, hj]

private theorem flp_ne {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : x ≠ flp d i x := by
  intro h
  have := flp_bit_self hi x
  rw [← h] at this
  cases hb : x.val.testBit i <;> simp [hb] at this

private theorem flp_comm {i j : ℕ} (hi : i < d) (hj : j < d) (x : Fin (2 ^ d)) :
    flp d i (flp d j x) = flp d j (flp d i x) :=
  fin_ext_bits fun b => by
    simp only [testBit_flp hi, testBit_flp hj]
    by_cases hij : i = j
    · subst hij; rfl
    have hji : j ≠ i := Ne.symm hij
    by_cases h1 : b = i
    · subst h1; simp [hij]
    · by_cases h2 : b = j <;> simp [h1, h2, hji]

/-- Flipping a set bit decreases the number. -/
private theorem flp_lt {j : ℕ} (hj : j < d) (x : Fin (2 ^ d)) (hb : x.val.testBit j = true) :
    (flp d j x).val < x.val := by
  have h1 : (flp d j x).val.testBit j = false := by simp [flp_bit_self hj, hb]
  have h2 := add_pow_eq_xor _ _ h1
  rw [← flp_val hj, flp_flp hj] at h2
  have : 0 < 2 ^ j := Nat.two_pow_pos j
  omega

private theorem lt_of_testBit {j : ℕ} (x : Fin (2 ^ d)) (hb : x.val.testBit j = true) : j < d := by
  by_contra h
  have : x.val < 2 ^ j := lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h))
  rw [Nat.testBit_eq_false_of_lt this] at hb
  exact absurd hb (by simp)

/-- A set closed under every translation `x ↦ x ⊕ 2^j`, `j < d`, is empty or everything. -/
private theorem not_live_of_closed {A : Finset (Fin (2 ^ d))} (hA : ∀ j < d, ∀ x, flp d j x ∈ A ↔ x ∈ A) :
    ¬ IsLive A := by
  have key : ∀ m, ∀ x : Fin (2 ^ d), x.val = m → (x ∈ A ↔ (⟨0, by positivity⟩ : Fin (2 ^ d)) ∈ A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      by_cases h0 : x.val = 0
      · have : x = ⟨0, by positivity⟩ := Fin.ext h0
        rw [this]
      · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h0
        have hjd := lt_of_testBit x hj
        rw [← hA j hjd x]
        exact ih _ (hx ▸ flp_lt hjd x hj) _ rfl
  rintro ⟨⟨a, ha⟩, hne⟩
  apply hne
  ext y
  simp only [mem_univ, iff_true]
  exact ((key _ y rfl).trans (key _ a rfl).symm).2 ha

end Bits

/-! ## The hypercube layer -/

section Layer

variable {d : ℕ}

private theorem gate_ext {m : ℕ} {e e' : Gate m} (h1 : e.fst = e'.fst) (h2 : e.snd = e'.snd) : e = e' := by
  cases e; cases e'; simp_all

private theorem hcLayer_mem {i : ℕ} (hi : i < d) (e : Gate (2 ^ d)) :
    e ∈ hcLayer d i ↔ e.fst.val.testBit i = false ∧ e.snd = flp d i e.fst := by
  simp only [hcLayer, hi, ↓reduceDIte]
  rw [List.mem_filterMap]
  obtain ⟨a, b, hab⟩ := e
  constructor
  · rintro ⟨x, -, hx⟩
    split at hx
    · rename_i h
      have hx' := Option.some.inj hx
      have e1 : x = a := congrArg Gate.fst hx'
      have h2 : x.val ^^^ 2 ^ i = b.val := congrArg (fun e => e.snd.val) hx'
      subst e1
      refine ⟨by simpa using h, Fin.ext ?_⟩
      show b.val = (flp d i x).val
      rw [flp_val hi]; exact h2.symm
    · exact absurd hx (by simp)
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    refine ⟨a, List.mem_finRange _, ?_⟩
    simp only [h1, ↓reduceIte]
    simp only [Option.some.injEq]
    refine gate_ext rfl ?_
    simp only
    rw [h2]
    apply Fin.ext
    rw [flp_val hi]

private theorem hcLayer_matching {i : ℕ} (hi : i < d) : IsMatching (hcLayer d i) := by
  have hnd : (hcLayer d i).Pairwise (· ≠ ·) := by
    simp only [hcLayer, hi, ↓reduceDIte]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro x x' b hb hb'
    split at hb
    · split at hb'
      · have e1 := Option.some.inj hb
        have e2 := Option.some.inj hb'
        have h3 := congrArg Gate.fst (e1.trans e2.symm)
        exact h3
      · exact absurd hb' (by simp)
    · exact absurd hb (by simp)
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro e e' he he' hne
  obtain ⟨b1, p1⟩ := (hcLayer_mem hi e).1 he
  obtain ⟨b2, p2⟩ := (hcLayer_mem hi e').1 he'
  have haa : e.fst ≠ e'.fst := by
    intro hh
    exact hne (gate_ext hh (by rw [p1, p2, hh]))
  have hb1 : e.snd.val.testBit i = true := by
    rw [p1, flp_bit_self hi, b1]; rfl
  have hb2 : e'.snd.val.testBit i = true := by
    rw [p2, flp_bit_self hi, b2]; rfl
  refine ⟨haa, ?_, ?_, ?_⟩
  · intro hh; rw [hh] at b1; rw [b1] at hb2; exact absurd hb2 (by simp)
  · intro hh; rw [← hh] at b2; rw [b2] at hb1; exact absurd hb1 (by simp)
  · intro hh
    apply haa
    rw [p1, p2] at hh
    have h3 := congrArg (flp d i) hh
    rwa [flp_flp hi, flp_flp hi] at h3

/-- `A` is invariant under `x ↦ x ⊕ 2^k`. -/
private def Cl (d k : ℕ) (A : Finset (Fin (2 ^ d))) : Prop := ∀ x, flp d k x ∈ A ↔ x ∈ A

private theorem cls_iff {i : ℕ} (hi : i < d) (B : Finset (Fin (2 ^ d))) : Cls (hcLayer d i) B ↔ Cl d i B := by
  constructor
  · intro h x
    by_cases hb : x.val.testBit i = false
    · have := h ⟨x, flp d i x, flp_ne hi x⟩ ((hcLayer_mem hi _).2 ⟨hb, rfl⟩)
      exact this.symm
    · have hb' : x.val.testBit i = true := by simpa using hb
      have hy : (flp d i x).val.testBit i = false := by simp [flp_bit_self hi, hb']
      have := h ⟨flp d i x, flp d i (flp d i x), flp_ne hi _⟩ ((hcLayer_mem hi _).2 ⟨hy, rfl⟩)
      simpa [flp_flp hi] using this
  · intro h e he
    rw [((hcLayer_mem hi e).1 he).2]
    exact (h e.fst).symm

private theorem not_cross_of_cutN {M : List (Gate n)} {A : Finset (Fin n)} (h : cutN M A = 0) :
    ∀ e ∈ M, ¬ IsCross A e := by
  unfold cutN at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  intro e he hc
  exact absurd (by simpa using hc) (h e he)

private theorem res_eq {M : List (Gate n)} {A B : Finset (Fin n)} (h : Res M A B) (hz : cutN M A = 0) :
    B = A := by
  ext x
  rcases h x with ⟨e, he, hc, -⟩ | hx
  · exact absurd hc (not_cross_of_cutN hz e he)
  · exact hx.symm

private theorem cutN_hcLayer {i : ℕ} (hi : i < d) (A : Finset (Fin (2 ^ d))) :
    cutN (hcLayer d i) A =
      (univ.filter fun x : Fin (2 ^ d) => x.val.testBit i = false ∧ ¬ (x ∈ A ↔ flp d i x ∈ A)).card := by
  unfold cutN
  have hm := hcLayer_matching hi
  have hnd : ((hcLayer d i).filter fun e => decide (IsCross A e)).map Gate.fst |>.Nodup := by
    have h1 := List.Pairwise.sublist (List.filter_sublist (p := fun e => decide (IsCross A e))) hm
    rw [List.Nodup, List.pairwise_map]
    exact h1.imp fun h => h.1
  rw [← List.length_map (f := Gate.fst), ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨e, ⟨he, hc⟩, rfl⟩
    obtain ⟨b, p⟩ := (hcLayer_mem hi e).1 he
    refine ⟨b, ?_⟩
    unfold IsCross at hc
    rwa [p] at hc
  · rintro ⟨b, hc⟩
    refine ⟨⟨x, flp d i x, flp_ne hi x⟩, ⟨(hcLayer_mem hi _).2 ⟨b, rfl⟩, hc⟩, rfl⟩

end Layer

/-! ## Divisibility of the number of cut edges -/

section Dvd

variable {d : ℕ}

private theorem dvd_card (J : Finset ℕ) (hJ : ∀ j ∈ J, j < d) (S : Finset (Fin (2 ^ d)))
    (hS : ∀ j ∈ J, ∀ x ∈ S, flp d j x ∈ S) : 2 ^ J.card ∣ S.card := by
  induction J using Finset.induction_on generalizing S with
  | empty => simp
  | insert j J hj ih =>
    have hjd : j < d := hJ j (mem_insert_self _ _)
    set S0 := S.filter fun x => x.val.testBit j = false with hS0
    have hsplit : S0.card + (S.filter fun x => ¬ x.val.testBit j = false).card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun x => x.val.testBit j = false)
    have hS1 : (S.filter fun x => ¬ x.val.testBit j = false).card = S0.card := by
      symm
      refine Finset.card_bij (fun x _ => flp d j x) ?_ ?_ ?_
      · intro x hx
        rw [hS0, mem_filter] at hx
        rw [mem_filter]
        exact ⟨hS j (mem_insert_self _ _) x hx.1, by simp [flp_bit_self hjd, hx.2]⟩
      · intro x _ y _ h
        simpa [flp_flp hjd] using congrArg (flp d j) h
      · intro y hy
        rw [mem_filter] at hy
        have hyb : y.val.testBit j = true := by simpa using hy.2
        refine ⟨flp d j y, ?_, flp_flp hjd y⟩
        rw [hS0, mem_filter]
        exact ⟨hS j (mem_insert_self _ _) y hy.1, by simp [flp_bit_self hjd, hyb]⟩
    have h0 : 2 ^ J.card ∣ S0.card := by
      apply ih (fun i hi => hJ i (mem_insert_of_mem hi))
      intro i hi x hx
      rw [hS0, mem_filter] at hx ⊢
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      exact ⟨hS i (mem_insert_of_mem hi) x hx.1, by
        rw [flp_bit_ne (hJ i (mem_insert_of_mem hi)) x hij]; exact hx.2⟩
    have hc : S.card = S0.card * 2 := by omega
    rw [card_insert_of_notMem hj, pow_succ, hc]
    exact mul_dvd_mul_right h0 2

end Dvd

/-! ## The induction over layers -/

section Main

variable {d : ℕ}

/-- The direction of layer `l`. -/
private def hcDir (d k₀ : ℕ) (up : Bool) (l : ℕ) : ℕ :=
  if up then (k₀ + l) % d else (k₀ + (d - 1) * l) % d

/-- The layers `l, …, l + m - 1` of the schedule with directions `dir`. -/
private def schedFrom (d : ℕ) (dir : ℕ → ℕ) (l m : ℕ) : List (Gate (2 ^ d)) :=
  ((List.range m).map fun i => hcLayer d (dir (l + i))).flatten

private theorem schedFrom_succ (dir : ℕ → ℕ) (l m : ℕ) :
    schedFrom d dir l (m + 1) = hcLayer d (dir l) ++ schedFrom d dir (l + 1) m := by
  simp only [schedFrom, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map,
    Function.comp_def, Nat.add_zero]
  congr 3
  funext i
  congr 2
  omega

private theorem hcDir_lt (hd : 0 < d) (k₀ : ℕ) (up : Bool) (l : ℕ) : hcDir d k₀ up l < d := by
  unfold hcDir
  split <;> exact Nat.mod_lt _ hd

private theorem hcDir_inj (hd : 0 < d) (k₀ : ℕ) (up : Bool) (a b : ℕ) (h : hcDir d k₀ up a = hcDir d k₀ up b) :
    a % d = b % d := by
  unfold hcDir at h
  split at h
  · exact Nat.ModEq.add_left_cancel' k₀ h
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h1 : (k₀ + e * a) ≡ (k₀ + e * b) [MOD e + 1] := by simpa [Nat.ModEq] using h
    have h2 : e * a ≡ e * b [MOD e + 1] := Nat.ModEq.add_left_cancel' k₀ h1
    have h3 : a + e * a ≡ 0 [MOD e + 1] := by
      rw [Nat.modEq_zero_iff_dvd]; exact ⟨a, by ring⟩
    have h4 : b + e * b ≡ 0 [MOD e + 1] := by
      rw [Nat.modEq_zero_iff_dvd]; exact ⟨b, by ring⟩
    have h5 : a + e * a ≡ b + e * a [MOD e + 1] :=
      h3.trans (h4.symm.trans (Nat.ModEq.add_left b h2.symm))
    exact Nat.ModEq.add_right_cancel' _ h5

private theorem two_mul_le_two_pow (r : ℕ) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

variable (dir : ℕ → ℕ) (hlt : ∀ l, dir l < d) (hinj : ∀ a b, dir a = dir b → a % d = b % d)
include hinj

private theorem dir_ne {a b : ℕ} (hab : a < b) (hbd : b - a < d) : dir a ≠ dir b := by
  intro h
  have h1 := Nat.sub_mod_eq_zero_of_mod_eq (hinj b a h.symm)
  have h2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) hbd
  omega

private theorem card_dirs {l r : ℕ} (hrl : r ≤ l) (hrd : r ≤ d) :
    ((Ico (l - r) l).image dir).card = r := by
  rw [card_image_of_injOn, Nat.card_Ico]
  · omega
  · intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact dir_ne dir hinj h (by omega) hab
    · exact dir_ne dir hinj h (by omega) hab.symm

include hlt

private theorem r_lt {l r : ℕ} {A : Finset (Fin (2 ^ d))} (hA : IsLive A) (hrl : r ≤ l)
    (hst : ∀ a, l ≤ a + r → a < l → Cl d (dir a) A) : r < d := by
  by_contra hrd
  have hrd : d ≤ r := not_lt.1 hrd
  have hcard := card_dirs dir hinj (l := l) (r := d) (by omega) le_rfl
  have hsub : (Ico (l - d) l).image dir ⊆ range d := by
    intro j hj
    obtain ⟨a, -, rfl⟩ := mem_image.1 hj
    exact mem_range.2 (hlt a)
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard, card_range])
  apply not_live_of_closed (A := A) _ hA
  intro j hj x
  have hjm : j ∈ (Ico (l - d) l).image dir := by rw [heq]; exact mem_range.2 hj
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hjm
  rw [mem_Ico] at ha
  exact hst a (by omega) ha.2 x

private theorem cut_dvd {l r : ℕ} {A : Finset (Fin (2 ^ d))} (hrl : r ≤ l) (hrd : r < d)
    (hst : ∀ a, l ≤ a + r → a < l → Cl d (dir a) A) :
    2 ^ r ∣ cutN (hcLayer d (dir l)) A := by
  rw [cutN_hcLayer (hlt l), ← card_dirs dir hinj hrl hrd.le]
  apply dvd_card
  · intro j hj
    obtain ⟨a, -, rfl⟩ := mem_image.1 hj
    exact hlt a
  · intro j hj x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
    rw [mem_Ico] at ha
    have hcl := hst a (by omega) ha.2
    have hk : dir l ≠ dir a := (dir_ne dir hinj ha.2 (by omega)).symm
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [flp_bit_ne (hlt a) x hk]; exact hx.2.1
    · rw [← flp_comm (hlt a) (hlt l), hcl, hcl]
      exact hx.2.2

/-- The potential bound: `m` further layers cost at least `2m + 2r - 2(d-1)` from a live set closed under the
directions of the last `r` layers. -/
private theorem main_bound (hd : 0 < d) :
    ∀ (m l r : ℕ) (A : Finset (Fin (2 ^ d))), r ≤ l → IsLive A →
      (∀ a, l ≤ a + r → a < l → Cl d (dir a) A) →
      ((2 * m + 2 * r - 2 * (d - 1) : ℕ) : ℕ∞) ≤ mstarFrom (schedFrom d dir l m) A := by
  intro m
  induction m with
  | zero =>
    intro l r A hrl hA hst
    have := r_lt dir hlt hinj hA hrl hst
    have h0 : 2 * 0 + 2 * r - 2 * (d - 1) = 0 := by omega
    rw [h0]
    simp [schedFrom, hA]
  | succ m ih =>
    intro l r A hrl hA hst
    have hrd := r_lt dir hlt hinj hA hrl hst
    rw [schedFrom_succ]
    obtain ⟨B, hB1, hB2, hB3⟩ :=
      layer_ge (hcLayer d (dir l)) (hcLayer_matching (hlt l)) (schedFrom d dir (l + 1) m) A
    have hBcl : Cl d (dir l) B := (cls_iff (hlt l) B).1 hB1
    by_cases hc : cutN (hcLayer d (dir l)) A = 0
    · have hBA := res_eq hB2 hc
      subst hBA
      have key := ih (l + 1) (r + 1) B (by omega) hA (by
        intro a h1 h2
        by_cases hal : a = l
        · subst hal; exact hBcl
        · exact hst a (by omega) (by omega))
      rw [hc] at hB3
      have e : 2 * (m + 1) + 2 * r - 2 * (d - 1) = 2 * m + 2 * (r + 1) - 2 * (d - 1) := by omega
      rw [e]
      exact key.trans (by simpa using hB3)
    · have hdvd := cut_dvd dir hlt hinj hrl hrd hst
      have hge : 2 ^ r ≤ cutN (hcLayer d (dir l)) A := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hdvd
      have h2r := two_mul_le_two_pow r
      by_cases hBl : IsLive B
      · have key := ih (l + 1) 1 B (by omega) hBl (by
          intro a h1 h2
          have : a = l := by omega
          subst this; exact hBcl)
        calc ((2 * (m + 1) + 2 * r - 2 * (d - 1) : ℕ) : ℕ∞)
            ≤ ((cutN (hcLayer d (dir l)) A + (2 * m + 2 * 1 - 2 * (d - 1)) : ℕ) : ℕ∞) := by
              exact_mod_cast (by omega)
          _ = (cutN (hcLayer d (dir l)) A : ℕ∞) + ((2 * m + 2 * 1 - 2 * (d - 1) : ℕ) : ℕ∞) := by
              push_cast; rfl
          _ ≤ (cutN (hcLayer d (dir l)) A : ℕ∞) + mstarFrom (schedFrom d dir (l + 1) m) B := by gcongr
          _ ≤ _ := hB3
      · rw [mstarFrom_of_not_live hBl, add_top] at hB3
        exact le_trans le_top hB3

end Main

end HcWall

open HcWall in
/-- **Lemma 5.3**: `L` hypercube layers in cyclic order of directions, `d ≥ 2`: `m* ≥ 2L - 2d + 2`. -/
theorem hypercubeMstar : HypercubeMstar := by
  intro d k₀ up L hd
  have hd0 : 0 < d := by omega
  refine le_mstar fun A => ?_
  by_cases hA : IsLive A
  · have key := main_bound (hcDir d k₀ up) (hcDir_lt hd0 k₀ up) (hcDir_inj hd0 k₀ up) hd0 L 0 0 A le_rfl hA
      (by intro a h1 h2; omega)
    have e : hcSched d k₀ up L = schedFrom d (hcDir d k₀ up) 0 L := by
      simp [hcSched, schedFrom, hcDir]
    rw [e]
    have e2 : 2 * L + 2 - 2 * d = 2 * L + 2 * 0 - 2 * (d - 1) := by omega
    rw [e2]
    exact key
  · rw [mstarFrom_of_not_live hA]; exact le_top

end BlockEquilibration
