import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.TwoCopies.Criteria.CriteriaProof
import Results.LowerBounds.Geometry

/-!
# One sweep of the star, repeated: a strong 2-design needs order `n` sweeps

The statement `StarSweepsLower` is in `Results/LowerBounds/Geometry.lean`.

A strong design with error `ε` bounds every two-query advantage by `ε`, so by the influence
criterion (`influenceLower`) every site influences every other one by at least `1 − 1/q² − ε`. The
influence of `v` on `u` is the probability that the voter model started at `{u}` contains `v` at the
end. Here `u` is the centre and `v` is the last leaf of the sweep.

Number the leaves `1, …, n − 1` in the order of the sweep, and let the top of a set of sites be the
largest number of a leaf in it. In one sweep the leaves above the top can only join one after the
other: at each of them the centre is active, and the gate makes both sites inactive with probability
`1/(q² + 1)`. After that nothing happens above the top until the next sweep. So the expected top
grows by at most `p/(1 − p) = q²` per sweep, where `p = q²/(q² + 1)`. After `R` sweeps it is at most
`q² R`, and the last leaf is active with probability at most `q² R/(n − 1)`.

## Main results

* `StarSweeps.ex_sweep_le`: one sweep raises the expected top by at most `q²`.
* `StarSweeps.ex_repeat_le`: `R` sweeps raise it by at most `q² R`.
* **`starSweepsLower : StarSweepsLower`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

namespace StarSweeps

variable {n q : ℕ} {c : Fin n} {pos : Fin n → ℕ}

/-! ## The numbering of the leaves -/

/-- The gates of the list join the centre `c` to the leaves with the numbers `i + 1, i + 2, …`, in
this order. -/
def Placed (c : Fin n) (pos : Fin n → ℕ) : ℕ → List (Edge n) → Prop
  | _, [] => True
  | i, e :: L => (∃ v, pos v = i + 1 ∧ ((e.1.1 = c ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = c))) ∧
      Placed c pos (i + 1) L

theorem placed_nil (i : ℕ) : Placed c pos i [] := True.intro

theorem placed_cons {i : ℕ} {e : Edge n} {L : List (Edge n)} : Placed c pos i (e :: L) ↔
    (∃ v, pos v = i + 1 ∧ ((e.1.1 = c ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = c))) ∧
      Placed c pos (i + 1) L :=
  Iff.rfl

theorem placed_of_index : ∀ (L : List (Edge n)) (i : ℕ),
    (∀ (j : ℕ) (hj : j < L.length), ∃ v, pos v = i + j + 1 ∧
      (((L[j]'hj).1.1 = c ∧ (L[j]'hj).1.2 = v) ∨ ((L[j]'hj).1.1 = v ∧ (L[j]'hj).1.2 = c))) →
    Placed c pos i L
  | [], i, _ => placed_nil i
  | e :: L, i, h => by
    refine placed_cons.2 ⟨?_, placed_of_index L (i + 1) fun j hj => ?_⟩
    · obtain ⟨v, hv, he⟩ := h 0 (Nat.succ_pos _)
      exact ⟨v, hv, he⟩
    · obtain ⟨v, hv, he⟩ := h (j + 1) (Nat.succ_lt_succ hj)
      exact ⟨v, by omega, he⟩

/-! ## The voter model during one sweep -/

theorem mem_step_or {D : Finset (Fin n)} {e : Edge n} {β : Bool} {x : Fin n}
    (h : x ∈ Coins.step D e β) :
    x ∈ D ∨ x = e.1.1 ∨ x = e.1.2 := by
  by_cases h1 : x = e.1.1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : x = e.1.2
  · exact Or.inr (Or.inr h2)
  exact Or.inl ((Coins.mem_step_iff β (Or.inr ⟨h1, h2⟩)).1 h)

/-- If the centre is inactive and no leaf above `i` is active, the gates at the leaves above `i` do
nothing. -/
theorem ex_dead (q : ℕ) (F : Finset (Fin n) → ℝ) :
    ∀ (L : List (Edge n)) (i : ℕ) (D : Finset (Fin n)),
      Placed c pos i L → c ∉ D → D.sup pos ≤ i → Coins.ex q L D F = F D
  | [], _, _, _, _, _ => rfl
  | e :: L, i, D, hL, hc, hi => by
    obtain ⟨⟨v, hv, he⟩, hL'⟩ := placed_cons.1 hL
    have hvD : v ∉ D := fun h => by
      have h1 : pos v ≤ D.sup pos := Finset.le_sup (f := pos) h
      omega
    have hcon : ¬ IsConflict D e := by
      unfold IsConflict
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        tauto
      · rw [h1, h2]
        tauto
    have ih : Coins.ex q L D F = F D := ex_dead q F L (i + 1) D hL' hc (hi.trans (Nat.le_succ i))
    rw [Coins.ex_cons, Coins.step_of_not_conflict hcon, Coins.step_of_not_conflict hcon, ih]
    ring

/-- The mean of one gate at a leaf above the top, with the bound `i + 1 + q²` if both sites join and
`i` if both leave. -/
theorem coefP_mean (q : ℕ) (i : ℝ) :
    coefP q * (i + 1 + (q : ℝ) ^ 2) + (1 - coefP q) * i = i + (q : ℝ) ^ 2 := by
  have h0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hp : coefP q * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := by
    unfold coefP
    exact div_mul_cancel₀ _ h0
  linear_combination hp

/-- **One sweep.** The gates at the leaves above `i` raise the expected top by at most `q²`; a top
below `i` counts as `i`. -/
theorem ex_sweep_le (q : ℕ) (hc0 : pos c = 0) : ∀ (L : List (Edge n)) (i : ℕ) (D : Finset (Fin n)),
    Placed c pos i L →
      Coins.ex q L D (fun V => ((V.sup pos : ℕ) : ℝ)) ≤ ((max (D.sup pos) i : ℕ) : ℝ) + (q : ℝ) ^ 2
  | [], i, D, _ => by
    have h1 : ((D.sup pos : ℕ) : ℝ) ≤ ((max (D.sup pos) i : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
    exact h1.trans (le_add_of_nonneg_right h2)
  | e :: L, i, D, hL => by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
    have hp0 := Coins.coefP_nonneg q
    have hp1 := Coins.one_sub_coefP_nonneg q
    obtain ⟨⟨v, hv, he⟩, hL'⟩ := placed_cons.1 hL
    have hmem : ∀ (β : Bool) (x : Fin n), x ∈ Coins.step D e β → x ∈ D ∨ x = c ∨ x = v := by
      intro β x hx
      have h := mem_step_or hx
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h
        exact h
      · rw [h1, h2] at h
        exact h.imp_right Or.symm
    have htop : ∀ β : Bool, (Coins.step D e β).sup pos ≤ max (D.sup pos) (i + 1) := by
      intro β
      refine Finset.sup_le fun x hx => ?_
      rcases hmem β x hx with h | h | h
      · exact (Finset.le_sup (f := pos) h).trans (le_max_left _ _)
      · rw [h, hc0]
        exact Nat.zero_le _
      · rw [h, hv]
        exact le_max_right _ _
    have ih : ∀ β : Bool, Coins.ex q L (Coins.step D e β) (fun V => ((V.sup pos : ℕ) : ℝ)) ≤
        ((max ((Coins.step D e β).sup pos) (i + 1) : ℕ) : ℝ) + (q : ℝ) ^ 2 :=
      fun β => ex_sweep_le q hc0 L (i + 1) (Coins.step D e β) hL'
    by_cases hdead : c ∉ D ∧ D.sup pos ≤ i
    · have h1 : ((D.sup pos : ℕ) : ℝ) ≤ ((max (D.sup pos) i : ℕ) : ℝ) :=
        Nat.cast_le.2 (le_max_left _ _)
      have h2 := ex_dead q (fun V => ((V.sup pos : ℕ) : ℝ)) (e :: L) i D hL hdead.1 hdead.2
      exact (le_of_eq h2).trans (h1.trans (le_add_of_nonneg_right hq0))
    by_cases hbig : i + 1 ≤ D.sup pos
    · -- the top is a leaf at or above this gate, and it does not rise
      have h1 : ∀ β : Bool, ((max ((Coins.step D e β).sup pos) (i + 1) : ℕ) : ℝ) ≤
          ((max (D.sup pos) i : ℕ) : ℝ) := fun β =>
        Nat.cast_le.2 (max_le
          ((htop β).trans (max_le (le_max_left _ _) (hbig.trans (le_max_left _ _))))
          (hbig.trans (le_max_left _ _)))
      have a1 := mul_le_mul_of_nonneg_left ((ih true).trans (add_le_add (h1 true) le_rfl)) hp0
      have a2 := mul_le_mul_of_nonneg_left ((ih false).trans (add_le_add (h1 false) le_rfl)) hp1
      rw [Coins.ex_cons]
      refine (add_le_add a1 a2).trans (le_of_eq ?_)
      ring
    · -- the centre is active and this leaf is above the top
      have hle : D.sup pos ≤ i := by omega
      have hcD : c ∈ D := by
        by_contra h
        exact hdead ⟨h, hle⟩
      have hvD : v ∉ D := fun h => by
        have h1 : pos v ≤ D.sup pos := Finset.le_sup (f := pos) h
        omega
      have hcon : IsConflict D e := by
        unfold IsConflict
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact Or.inl ⟨hcD, hvD⟩
        · rw [h1, h2]
          exact Or.inr ⟨hvD, hcD⟩
      have hsub : ∀ x ∈ Coins.step D e false, x ∈ D := by
        intro x hx
        rw [Coins.step_false hcon] at hx
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hcF : c ∉ Coins.step D e false := by
        rw [Coins.step_false hcon]
        rcases he with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [h1]
          exact fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
        · rw [h2]
          exact Finset.notMem_erase _ _
      have hFtop : (Coins.step D e false).sup pos ≤ i :=
        Finset.sup_le fun x hx => (Finset.le_sup (f := pos) (hsub x hx)).trans hle
      have a2 : Coins.ex q L (Coins.step D e false) (fun V => ((V.sup pos : ℕ) : ℝ)) ≤ (i : ℝ) := by
        have h2 := ex_dead q (fun V => ((V.sup pos : ℕ) : ℝ)) L (i + 1) (Coins.step D e false) hL'
          hcF (hFtop.trans (Nat.le_succ i))
        have h3 : (((Coins.step D e false).sup pos : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.2 hFtop
        exact (le_of_eq h2).trans h3
      have a1 : Coins.ex q L (Coins.step D e true) (fun V => ((V.sup pos : ℕ) : ℝ)) ≤
          (i : ℝ) + 1 + (q : ℝ) ^ 2 := by
        have h1 : max ((Coins.step D e true).sup pos) (i + 1) ≤ i + 1 :=
          max_le ((htop true).trans (max_le (hle.trans (Nat.le_succ i)) le_rfl)) le_rfl
        have h2 : ((max ((Coins.step D e true).sup pos) (i + 1) : ℕ) : ℝ) ≤ (i : ℝ) + 1 :=
          le_trans (Nat.cast_le.2 h1) (le_of_eq (Nat.cast_succ i))
        exact (ih true).trans (add_le_add h2 le_rfl)
      have hmax : (i : ℝ) ≤ ((max (D.sup pos) i : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _)
      have b1 := mul_le_mul_of_nonneg_left a1 hp0
      have b2 := mul_le_mul_of_nonneg_left a2 hp1
      rw [Coins.ex_cons]
      exact ((add_le_add b1 b2).trans (le_of_eq (coefP_mean q i))).trans (add_le_add hmax le_rfl)

/-! ## Repeated sweeps -/

/-- **`R` repetitions of the sweep** raise the expected top by at most `q² R`. -/
theorem ex_repeat_le (q : ℕ) (hc0 : pos c = 0) {B : List (Edge n)} (hB : Placed c pos 0 B) :
    ∀ (R : ℕ) (D : Finset (Fin n)),
      Coins.ex q (List.replicate R B).flatten D (fun V => ((V.sup pos : ℕ) : ℝ)) ≤
        ((D.sup pos : ℕ) : ℝ) + (R : ℝ) * (q : ℝ) ^ 2
  | 0, D => by
    have h : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * (q : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg 0) (sq_nonneg _)
    show ((D.sup pos : ℕ) : ℝ) ≤ ((D.sup pos : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * (q : ℝ) ^ 2
    exact le_add_of_nonneg_right h
  | R + 1, D => by
    have h1 : Coins.ex q B D (fun V => Coins.ex q (List.replicate R B).flatten V
        (fun W => ((W.sup pos : ℕ) : ℝ))) ≤
        Coins.ex q B D (fun V => ((V.sup pos : ℕ) : ℝ) + (R : ℝ) * (q : ℝ) ^ 2) :=
      Coins.ex_mono q B D fun V => ex_repeat_le q hc0 hB R V
    have h2 : Coins.ex q B D (fun V => ((V.sup pos : ℕ) : ℝ) + (R : ℝ) * (q : ℝ) ^ 2) =
        Coins.ex q B D (fun V => ((V.sup pos : ℕ) : ℝ)) + (R : ℝ) * (q : ℝ) ^ 2 := by
      have h := Coins.ex_add q B D (fun V => ((V.sup pos : ℕ) : ℝ)) (fun _ => (R : ℝ) * (q : ℝ) ^ 2)
      rw [Coins.ex_const q B D ((R : ℝ) * (q : ℝ) ^ 2)] at h
      exact h
    have h3 : Coins.ex q B D (fun V => ((V.sup pos : ℕ) : ℝ)) ≤
        ((D.sup pos : ℕ) : ℝ) + (q : ℝ) ^ 2 := by
      have h := ex_sweep_le q hc0 B 0 D hB
      rwa [max_eq_left (Nat.zero_le (D.sup pos))] at h
    have h4 : ((R + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 = (q : ℝ) ^ 2 + (R : ℝ) * (q : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [List.replicate_succ, List.flatten_cons, Coins.ex_append, h4, ← add_assoc]
    exact h1.trans ((le_of_eq h2).trans (add_le_add h3 le_rfl))

/-! ## The numbering given by a sweep of the star -/

/-- The site of the gate `e` that is not the centre. -/
def leaf (c : Fin n) (e : Edge n) : Fin n := if e.1.1 = c then e.1.2 else e.1.1

theorem leaf_spec {e : Edge n} (he : (starGraph c).Adj e.1.1 e.1.2) :
    leaf c e ≠ c ∧ ((e.1.1 = c ∧ e.1.2 = leaf c e) ∨ (e.1.1 = leaf c e ∧ e.1.2 = c)) := by
  obtain ⟨hne, h⟩ := (starGraph_adj c _ _).1 he
  by_cases h1 : e.1.1 = c
  · have hl : leaf c e = e.1.2 := by
      unfold leaf
      exact ite_eq_left h1
    exact ⟨fun h2 => hne (h1.trans (hl.symm.trans h2).symm), Or.inl ⟨h1, hl.symm⟩⟩
  · have hl : leaf c e = e.1.1 := by
      unfold leaf
      exact ite_eq_right h1
    exact ⟨fun h2 => h1 (hl.symm.trans h2), Or.inr ⟨hl.symm, h.resolve_left h1⟩⟩

theorem edgeSym_eq_leaf {e : Edge n} (he : (starGraph c).Adj e.1.1 e.1.2) :
    edgeSym e = s(c, leaf c e) := by
  unfold edgeSym
  rcases (leaf_spec he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Sym2.eq_iff.2 (Or.inl ⟨h1, h2⟩)
  · exact Sym2.eq_iff.2 (Or.inr ⟨h1, h2⟩)

/-- The leaves of a sweep, in the order of their gates: every site except the centre, once. -/
theorem leaves_spec {χ : ℕ} {B : List (Edge n)} (hB : LayeredSweep (starGraph c) χ B) :
    (B.map (leaf c)).Nodup ∧ (B.map (leaf c)).length = n - 1 := by
  obtain ⟨hadj, hcov, hnd, -⟩ := hB
  have hmap : B.map edgeSym = (B.map (leaf c)).map (fun v => s(c, v)) := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => edgeSym_eq_leaf (hadj e he)
  rw [hmap] at hnd
  have hlnd : (B.map (leaf c)).Nodup := List.Nodup.of_map _ hnd
  refine ⟨hlnd, ?_⟩
  have hset : (B.map (leaf c)).toFinset = Finset.univ.erase c := by
    ext v
    rw [List.mem_toFinset, Finset.mem_erase]
    constructor
    · intro hv
      obtain ⟨e, he, hev⟩ := List.mem_map.1 hv
      refine ⟨?_, Finset.mem_univ v⟩
      rw [← hev]
      exact (leaf_spec (hadj e he)).1
    · intro hv
      have h := hcov c v ((starGraph_adj c c v).2 ⟨fun h => hv.1 h.symm, Or.inl rfl⟩)
      rw [hmap] at h
      obtain ⟨w, hw, hwv⟩ := List.mem_map.1 h
      have h2 : w = v := Sym2.congr_right.1 hwv
      rw [← h2]
      exact hw
  rw [← List.toFinset_card_of_nodup hlnd, hset, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

/-- A sweep of the star numbers the leaves in the order of their gates; the last one has the number
`n − 1`. -/
theorem exists_leaf_numbering {χ : ℕ} {B : List (Edge n)} (hn : 2 ≤ n)
    (hB : LayeredSweep (starGraph c) χ B) :
    ∃ (pos : Fin n → ℕ) (v : Fin n), pos c = 0 ∧ pos v = n - 1 ∧ Placed c pos 0 B := by
  obtain ⟨hlnd, hlen⟩ := leaves_spec hB
  obtain ⟨hadj, -⟩ := hB
  have hlB : (B.map (leaf c)).length = B.length := List.length_map _
  have hget : ∀ (j : ℕ) (hj : j < B.length) (hj' : j < (B.map (leaf c)).length),
      (B.map (leaf c))[j]'hj' = leaf c (B[j]'hj) := fun j hj hj' => List.getElem_map _
  have hpos : ∀ (j : ℕ) (hj : j < B.length),
      (if leaf c (B[j]'hj) = c then 0 else (B.map (leaf c)).idxOf (leaf c (B[j]'hj)) + 1) =
        j + 1 := by
    intro j hj
    have hj' : j < (B.map (leaf c)).length := by
      rw [hlB]
      exact hj
    have hne : leaf c (B[j]'hj) ≠ c := (leaf_spec (hadj _ (List.getElem_mem hj))).1
    have hidx := List.Nodup.idxOf_getElem hlnd j hj'
    rw [hget j hj hj'] at hidx
    rw [ite_eq_right hne, hidx]
  have hlast : n - 2 < B.length := by omega
  refine ⟨fun v => if v = c then 0 else (B.map (leaf c)).idxOf v + 1, leaf c (B[n - 2]'hlast),
    ite_eq_left rfl, (hpos (n - 2) hlast).trans (by omega), placed_of_index B 0 fun j hj => ?_⟩
  refine ⟨leaf c (B[j]'hj), (hpos j hj).trans (by omega), ?_⟩
  exact (leaf_spec (hadj _ (List.getElem_mem hj))).2

/-! ## The influence in a strong design -/

theorem one_sub_le_haarInfluence (hq : 2 ≤ q) (hn : 2 ≤ n) :
    1 - 1 / (q : ℝ) ^ 2 ≤ haarInfluence n q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have h1 : 1 / (q : ℝ) ^ (2 * n) < 1 := by
    rw [div_lt_one (pow_pos hq0 _)]
    exact one_lt_pow₀ hq' (by omega)
  have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hq0 _)]
    exact one_le_pow₀ hq'.le
  have h3 : 0 < 1 / (q : ℝ) ^ (2 * n) := one_div_pos.2 (pow_pos hq0 _)
  unfold haarInfluence
  exact le_div_self (sub_nonneg.2 h2) (sub_pos.2 h1) (sub_le_self _ h3.le)

/-- In a strong design with error `ε` the voter model started at any site `u` contains any site `v`
at the end with probability at least `1 − 1/q² − ε`. -/
theorem voter_ge_of_isStrongDesign {k M : ℕ} {ε : ℝ} {S : Fin M → Edge n} (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hdes : ApproxDesign.IsStrongDesign (ApproxDesign.circuitLaw q S) k ε) (u v : Fin n) :
    1 - 1 / (q : ℝ) ^ 2 - ε ≤
      Coins.ex q (List.ofFn S) {u} (fun D => if v ∈ D then (1 : ℝ) else 0) := by
  have : NeZero q := ⟨by omega⟩
  have hlaw : ApproxDesign.IsStrongDesign
      (ApproxDesign.scheduleLaw q (RandomSchedule.fixed (List.ofFn S))) k ε := by
    rw [ApproxDesign.scheduleLaw_fixed]
    exact hdes
  have hS : SErrLe (randLaw q (RandomSchedule.fixed (List.ofFn S))) k ε :=
    (ApproxDesign.isStrongDesign_scheduleLaw_iff _ k ε).1 hlaw
  have hS2 : SErrLe (randLaw q (RandomSchedule.fixed (List.ofFn S))) 2 ε :=
    fun r hr w => hS r (hr.trans hk) w
  obtain ⟨a, ha⟩ := exists_notScalar hq
  obtain ⟨x, hx⟩ := influenceLower n q hq hn (RandomSchedule.fixed (List.ofFn S)) a ha
    Query.fwd Query.adj (by decide) v u
  have h1 := hx.trans (sErrLe_randLaw_two_iff.1 hS2 Query.fwd Query.adj _ x)
  rw [RandomSchedule.influence_eq_voterInfluence hq _ ha] at h1
  have h2 : (RandomSchedule.fixed (List.ofFn S)).voterInfluence q v u =
      Coins.ex q (List.ofFn S) {u} (fun D => if v ∈ D then (1 : ℝ) else 0) :=
    RandomSchedule.mean_fixed (List.ofFn S) fun T =>
      Coins.ex q T {u} (fun D => if v ∈ D then (1 : ℝ) else 0)
  rw [h2] at h1
  have h3 := one_sub_le_haarInfluence hq hn
  linarith only [h1, h3]

end StarSweeps

open StarSweeps

/-- **One sweep of the star, repeated** (`StarSweepsLower`). -/
theorem starSweepsLower : StarSweepsLower := by
  intro n q k χ c B₀ ε R M S hn hq hk hB hS hdes
  obtain ⟨pos, v, hc0, hv, hpl⟩ := exists_leaf_numbering hn hB
  have hP := voter_ge_of_isStrongDesign hn hq hk hdes c v
  have hT := ex_repeat_le q hc0 hpl R {c}
  have hc1 : ((({c} : Finset (Fin n)).sup pos : ℕ) : ℝ) = 0 := by
    rw [Finset.sup_singleton, hc0, Nat.cast_zero]
  rw [← hS, hc1, zero_add] at hT
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith only [hn']
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- Markov's inequality for the top
  have hpt : Coins.ex q (List.ofFn S) {c}
      (fun D => ((n : ℝ) - 1) * (if v ∈ D then (1 : ℝ) else 0)) ≤
      Coins.ex q (List.ofFn S) {c} (fun V => ((V.sup pos : ℕ) : ℝ)) := by
    refine Coins.ex_mono q (List.ofFn S) {c} fun D => ?_
    show ((n : ℝ) - 1) * (if v ∈ D then (1 : ℝ) else 0) ≤ ((D.sup pos : ℕ) : ℝ)
    by_cases hvD : v ∈ D
    · rw [ite_eq_left hvD, mul_one]
      have h1 : pos v ≤ D.sup pos := Finset.le_sup (f := pos) hvD
      have h2 : n ≤ D.sup pos + 1 := by omega
      have h3 : (n : ℝ) ≤ ((D.sup pos + 1 : ℕ) : ℝ) := Nat.cast_le.2 h2
      rw [Nat.cast_add, Nat.cast_one] at h3
      linarith only [h3]
    · rw [ite_eq_right hvD, mul_zero]
      exact Nat.cast_nonneg _
  have hsm := Coins.ex_smul q (List.ofFn S) {c} ((n : ℝ) - 1)
    (fun D => if v ∈ D then (1 : ℝ) else 0)
  have h5 : ((n : ℝ) - 1) * Coins.ex q (List.ofFn S) {c} (fun D => if v ∈ D then (1 : ℝ) else 0) ≤
      (R : ℝ) * (q : ℝ) ^ 2 := ((le_of_eq hsm.symm).trans hpt).trans hT
  have h6 := mul_le_mul_of_nonneg_right hP hn1
  rw [div_le_iff₀ (pow_pos hq0 2)]
  exact h6.trans ((le_of_eq (mul_comm _ _)).trans h5)

end StrongKDesign

end
