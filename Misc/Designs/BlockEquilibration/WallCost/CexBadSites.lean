import Misc.Designs.BlockEquilibration.WallCostCexStatement
import Misc.Designs.BlockEquilibration.WallCost.CexBadGen

/-!
# Proposition 8(b): the sites of the counterexample

Bookkeeping on the sites of `cexPairs M r Q` (Note 9(b)): ranges and injectivity of `cexU` and `chainSite`, the
validity of every pair (so `cexDirs` and `cexList` are maps of `cexPairs`), the orientation, the membership in
`X'` and `Y'`, and the label map `cb_l0` after the busy phases `busy(X) busy(Y)`.

## Main results

* `cb_valid`: every pair of `cexPairs M r Q` has distinct sites below `cexSites M r`;
* `cb_pairDirs_map`, `cb_orient`, `cb_pairDirs_append`: `pairDirs` is a map for valid lists, and orients `pairGates`;
* `cb_w_inj`, `cb_w_lt`, `cb_l0_w`: the chain sites `w_{c,i}` are distinct, in range, and `cb_l0 w_{c,i} = v_{c,i}`;
* `cb_cover`: every site is in `X'` or `Y'`;
* `cb_Xp_nodup`, `cb_Yp_nodup` and the descriptions `cb_Xf`, `cb_mem_Yf` of `X' ∖ {x_0}` and `Y' ∖ {y_0}`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- The vertices of chain `c` in the genealogy: `v_0 = x_0`, `v_s = u_{c,s}`, `v_{r+1} = y_0`. -/
def cb_v (M r c k : ℕ) : ℕ := if k = 0 then 0 else if k ≤ r then cexU M r c k else cexY M 0

/-- The labels after `busy(X) busy(Y)`: `X ↦ x_0`, `Y ↦ y_0`. -/
def cb_l0 (M x : ℕ) : ℕ := if x ≤ M then 0 else if x ≤ 2 * M + 1 then M + 1 else x

theorem cb_divmod_inj {r a a' b b' : ℕ} (hb : b < r) (hb' : b' < r) (h : r * a + b = r * a' + b') :
    a = a' ∧ b = b' := by
  have hr : 0 < r := by omega
  have h1 := congrArg (· / r) h
  have h2 := congrArg (· % r) h
  simp only [Nat.mul_add_div hr, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb', Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb', add_zero] at h1 h2
  exact ⟨h1, h2⟩

variable {M r : ℕ}

theorem cb_U_ge (c s : ℕ) : 2 * M + 2 ≤ cexU M r c s := by unfold cexU; omega

theorem cb_U_lt {c s : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hs : 1 ≤ s) (hsr : s ≤ r) :
    cexU M r c s < cexSites M r := by
  unfold cexU cexSites
  have h1 : (c - 1) * r ≤ (M - 1) * r := Nat.mul_le_mul_right _ (by omega)
  have h2 : M * r = (M - 1) * r + r := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp [Nat.add_mul]
  have h3 : (r + 2) * M = M * r + 2 * M := by ring
  omega

theorem cb_U_inj {c c' s s' : ℕ} (hc : 1 ≤ c) (hc' : 1 ≤ c') (hs : 1 ≤ s) (hsr : s ≤ r) (hs' : 1 ≤ s')
    (hsr' : s' ≤ r) (h : cexU M r c s = cexU M r c' s') : c = c' ∧ s = s' := by
  unfold cexU at h
  have := cb_divmod_inj (r := r) (a := c - 1) (a' := c' - 1) (b := s - 1) (b' := s' - 1) (by omega)
    (by omega) (by rw [mul_comm r, mul_comm r]; omega)
  omega

theorem cb_w_zero (c : ℕ) : chainSite M r c 0 = c := by simp [chainSite]

theorem cb_w_mid {c i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ r) : chainSite M r c i = cexU M r c i := by
  simp [chainSite, h2]; omega

theorem cb_w_last (c : ℕ) : chainSite M r c (r + 1) = cexY M c := by simp [chainSite]

/-- The chain sites, by type. -/
theorem cb_w_cases (c i : ℕ) (hi : i ≤ r + 1) :
    (i = 0 ∧ chainSite M r c i = c) ∨ (1 ≤ i ∧ i ≤ r ∧ chainSite M r c i = cexU M r c i) ∨
      (i = r + 1 ∧ chainSite M r c i = M + 1 + c) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inl ⟨h, by subst h; exact cb_w_zero c⟩
  · by_cases h' : i ≤ r
    · exact Or.inr (Or.inl ⟨h, h', cb_w_mid h h'⟩)
    · have : i = r + 1 := by omega
      subst this
      exact Or.inr (Or.inr ⟨rfl, cb_w_last c⟩)

theorem cb_w_inj {c c' i k : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hc' : 1 ≤ c') (hcM' : c' ≤ M) (hi : i ≤ r + 1)
    (hk : k ≤ r + 1) (h : chainSite M r c i = chainSite M r c' k) : c = c' ∧ i = k := by
  have g1 := cb_U_ge (M := M) (r := r) c i
  have g2 := cb_U_ge (M := M) (r := r) c' k
  rcases cb_w_cases (M := M) c i hi with ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ | ⟨h1, e1⟩ <;>
    rcases cb_w_cases (M := M) c' k hk with ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ | ⟨h2, e2⟩ <;>
    rw [e1, e2] at h
  all_goals first
    | omega
    | exact cb_U_inj hc hc' h1 h1' h2 h2' h

theorem cb_w_lt {c i : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hi : i ≤ r + 1) :
    chainSite M r c i < cexSites M r := by
  have h3 : (r + 2) * M = r * M + 2 * M := by ring
  rcases cb_w_cases (M := M) c i hi with ⟨_, e⟩ | ⟨h1, h1', e⟩ | ⟨_, e⟩ <;> rw [e]
  · unfold cexSites; omega
  · exact cb_U_lt hc hcM h1 h1'
  · unfold cexSites; omega

theorem cb_l0_w {c i : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hi : i ≤ r + 1) :
    cb_l0 M (chainSite M r c i) = cb_v M r c i := by
  rcases cb_w_cases (M := M) c i hi with ⟨h1, e⟩ | ⟨h1, h1', e⟩ | ⟨h1, e⟩ <;> rw [e]
  · simp [cb_l0, cb_v, h1, hcM]
  · have := cb_U_ge (M := M) (r := r) c i
    simp only [cb_l0, cb_v]
    split_ifs <;> first | rfl | omega
  · simp only [cb_l0, cb_v, cexY]
    split_ifs <;> first | rfl | omega

theorem cb_v_zero (c : ℕ) : cb_v M r c 0 = 0 := by simp [cb_v]

theorem cb_v_last (c : ℕ) : cb_v M r c (r + 1) = M + 1 := by simp [cb_v, cexY]

theorem cb_v_mid {c i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ r) : cb_v M r c i = cexU M r c i := by
  simp only [cb_v]; split_ifs <;> first | rfl | omega

/-- Interior vertices of the chains are distinct from all chain vertices. -/
theorem cb_v_inj {c c' i k : ℕ} (hc : 1 ≤ c) (hc' : 1 ≤ c') (hi : 0 < i) (hir : i ≤ r) (hk : k ≤ r + 1)
    (h : cb_v M r c i = cb_v M r c' k) : c = c' ∧ i = k := by
  rw [cb_v_mid hi hir] at h
  have g := cb_U_ge (M := M) (r := r) c i
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; rw [cb_v_zero] at h; omega
  · by_cases hkr : k ≤ r
    · rw [cb_v_mid hk0 hkr] at h
      exact cb_U_inj hc hc' hi hir hk0 hkr h
    · have : k = r + 1 := by omega
      subst this; rw [cb_v_last] at h; omega

/-! ## Validity and orientation -/

theorem cb_pairDirs_append (n : ℕ) (L₁ L₂ : List (ℕ × ℕ)) :
    pairDirs n (L₁ ++ L₂) = pairDirs n L₁ ++ pairDirs n L₂ := List.filterMap_append

theorem cb_pairDirs_map {n : ℕ} {L : List (ℕ × ℕ)} (h : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    (pairDirs n L).map (Prod.map Fin.val Fin.val) = L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    simp only [pairDirs, List.filterMap_cons] at ih ⊢
    rw [dite_eq_left_of_eq_true (eq_true hp), List.map_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

theorem cb_orient (n : ℕ) (L : List (ℕ × ℕ)) : IsOrientation (pairGates n L) (pairDirs n L) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons p L ih =>
    unfold IsOrientation at ih ⊢
    simp only [pairGates, pairDirs, List.filterMap_cons] at ih ⊢
    split_ifs with hp
    · exact List.Forall₂.cons (Or.inl rfl) ih
    · exact ih

theorem cb_busy_valid {n Q h : ℕ} {Z : List ℕ} (hZ : ∀ z ∈ Z, z < n) (hh : h < n) :
    ∀ p ∈ busyPairs Q Z h, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := by
  intro p hp
  simp only [busyPairs, List.mem_flatten, List.mem_replicate] at hp
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
  simp only [List.mem_filter, decide_eq_true_eq] at hz
  exact ⟨hZ z hz.1, hh, hz.2⟩

theorem cb_mem_Cs {c : ℕ} : c ∈ cexCs M ↔ 1 ≤ c ∧ c ≤ M := by
  simp only [cexCs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨c - 1, by omega, by omega⟩

theorem cb_mem_Xp {x : ℕ} : x ∈ cexXp M r ↔
    x ≤ M ∨ ∃ c s, 1 ≤ c ∧ c ≤ M ∧ 1 ≤ s ∧ s + 1 ≤ r ∧ x = cexU M r c s := by
  simp only [cexXp, cexXs, List.mem_append, List.mem_range, List.mem_flatMap, cb_mem_Cs, List.mem_map]
  constructor
  · rintro (h | ⟨c, hc, s, hs, rfl⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨c, s + 1, hc.1, hc.2, by omega, by omega, rfl⟩
  · rintro (h | ⟨c, s, h1, h2, h3, h4, rfl⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨c, ⟨h1, h2⟩, s - 1, by omega, by rw [Nat.sub_add_cancel h3]⟩

theorem cb_mem_Yp {x : ℕ} : x ∈ cexYp M r ↔
    (M + 1 ≤ x ∧ x ≤ 2 * M + 1) ∨ ∃ c, 1 ≤ c ∧ c ≤ M ∧ x = cexU M r c r := by
  simp only [cexYp, cexYs, cexY, List.mem_append, List.mem_range, List.mem_map, cb_mem_Cs]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨c, hc.1, hc.2, rfl⟩
  · rintro (h | ⟨c, h1, h2, rfl⟩)
    · exact Or.inl ⟨x - (M + 1), by omega, by omega⟩
    · exact Or.inr ⟨c, ⟨h1, h2⟩, rfl⟩

/-- Every site lies in `X'` or in `Y'`. -/
theorem cb_cover (hr : 1 ≤ r) {x : ℕ} (hx : x < cexSites M r) : x ∈ cexXp M r ∨ x ∈ cexYp M r := by
  rw [cb_mem_Xp, cb_mem_Yp]
  by_cases h1 : x ≤ M
  · exact Or.inl (Or.inl h1)
  by_cases h2 : x ≤ 2 * M + 1
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  obtain ⟨q, hqx⟩ : ∃ q, q = x - (2 * M + 2) := ⟨_, rfl⟩
  have hq : q < r * M := by
    unfold cexSites at hx; have : (r + 2) * M = r * M + 2 * M := by ring
    omega
  have hdiv : q / r < M := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact hq)
  have hmod : q % r < r := Nat.mod_lt _ (by omega)
  have hqe : q / r * r + q % r = q := Nat.div_add_mod' q r
  generalize q / r = a at *
  generalize q % r = b at *
  have hu : x = cexU M r (a + 1) (b + 1) := by
    unfold cexU; simp only [Nat.add_sub_cancel]; omega
  by_cases h3 : b + 1 = r
  · exact Or.inr (Or.inr ⟨a + 1, by omega, by omega, by rw [hu, h3]⟩)
  · exact Or.inl (Or.inr ⟨a + 1, b + 1, by omega, by omega, by omega, by omega, hu⟩)

theorem cb_valid (hM : 1 ≤ M) (hr : 1 ≤ r) (Q : ℕ) :
    ∀ p ∈ cexPairs M r Q, p.1 < cexSites M r ∧ p.2 < cexSites M r ∧ p.1 ≠ p.2 := by
  have hn : 2 * M + 2 ≤ cexSites M r := by
    unfold cexSites; have : (r + 2) * M = r * M + 2 * M := by ring
    omega
  have hX : ∀ z ∈ cexXp M r, z < cexSites M r := by
    intro z hz
    rcases cb_mem_Xp.1 hz with h | ⟨c, s, h1, h2, h3, h4, rfl⟩
    · omega
    · exact cb_U_lt h1 h2 h3 (by omega)
  have hY : ∀ z ∈ cexYp M r, z < cexSites M r := by
    intro z hz
    rcases cb_mem_Yp.1 hz with h | ⟨c, h1, h2, rfl⟩
    · omega
    · exact cb_U_lt h1 h2 hr le_rfl
  have hXs : ∀ z ∈ cexXs M, z < cexSites M r := fun z hz =>
    hX z (List.mem_append_left _ hz)
  have hYs : ∀ z ∈ cexYs M, z < cexSites M r := fun z hz =>
    hY z (List.mem_append_left _ hz)
  intro p hp
  simp only [cexPairs, List.mem_append] at hp
  rcases hp with ((((h | h) | h) | h) | h) | h
  · exact cb_busy_valid hXs (by omega) p h
  · exact cb_busy_valid hYs (by unfold cexY; omega) p h
  · obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 h
    rw [cb_mem_Cs] at hc
    simp only [chainPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    refine ⟨cb_w_lt (i := i) hc.1 hc.2 (by omega), cb_w_lt (i := i + 1) hc.1 hc.2 (by omega), fun e => ?_⟩
    have := (cb_w_inj (i := i) (k := i + 1) hc.1 hc.2 hc.1 hc.2 (by omega) (by omega) e).2
    omega
  · obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 h
    rw [cb_mem_Cs] at hc
    simp only [zipperPairs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at hp
    obtain ⟨s, ⟨s', hs', rfl⟩, i, hi, rfl⟩ := hp
    refine ⟨cb_w_lt (i := s' + 1 + i) hc.1 hc.2 (by omega), cb_w_lt (i := s' + 1 - 1) hc.1 hc.2 (by omega),
      fun e => ?_⟩
    have := (cb_w_inj (i := s' + 1 + i) (k := s' + 1 - 1) hc.1 hc.2 hc.1 hc.2 (by omega) (by omega) e).2
    omega
  · exact cb_busy_valid hX (by omega) p h
  · exact cb_busy_valid hY (by unfold cexY; omega) p h

/-! ## The stars of the busy phases -/

theorem cb_Cs_nodup (M : ℕ) : (cexCs M).Nodup :=
  (List.nodup_range).map (fun _ _ h => by omega)

theorem cb_Xf : (cexXp M r).filter (· ≠ 0) =
    cexCs M ++ (cexCs M).flatMap fun c => (List.range (r - 1)).map fun s => cexU M r c (s + 1) := by
  rw [cexXp, List.filter_append, cexXs, List.range_succ_eq_map, List.filter_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  · rw [List.filter_eq_self.2]
    · rfl
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      simp
  · rw [List.filter_eq_self.2]
    intro a ha
    obtain ⟨c, _, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 ha
    have := cb_U_ge (M := M) (r := r) c (s + 1)
    simp only [ne_eq, decide_eq_true_eq]
    omega

theorem cb_mem_Yf {x : ℕ} : x ∈ (cexYp M r).filter (· ≠ cexY M 0) ↔
    (M + 2 ≤ x ∧ x ≤ 2 * M + 1) ∨ ∃ c, 1 ≤ c ∧ c ≤ M ∧ x = cexU M r c r := by
  rw [List.mem_filter, decide_eq_true_iff, cb_mem_Yp]
  simp only [cexY]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact Or.inl (by omega)
    · exact Or.inr h
  · rintro (h | ⟨c, h1, h2, rfl⟩)
    · exact ⟨Or.inl (by omega), by omega⟩
    · have := cb_U_ge (M := M) (r := r) c r
      exact ⟨Or.inr ⟨c, h1, h2, rfl⟩, by omega⟩

theorem cb_mem_Xf {x : ℕ} : x ∈ (cexXp M r).filter (· ≠ 0) ↔
    (1 ≤ x ∧ x ≤ M) ∨ ∃ c s, 1 ≤ c ∧ c ≤ M ∧ 1 ≤ s ∧ s + 1 ≤ r ∧ x = cexU M r c s := by
  rw [List.mem_filter, decide_eq_true_iff, cb_mem_Xp]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact Or.inl (by omega)
    · exact Or.inr h
  · rintro (h | ⟨c, s, h1, h2, h3, h4, rfl⟩)
    · exact ⟨Or.inl (by omega), by omega⟩
    · have := cb_U_ge (M := M) (r := r) c s
      exact ⟨Or.inr ⟨c, s, h1, h2, h3, h4, rfl⟩, by omega⟩

theorem cb_Xs_nodup : ((cexXs M).filter (· ≠ 0)).Nodup := List.nodup_range.filter _

theorem cb_Ys_nodup : ((cexYs M).filter (· ≠ cexY M 0)).Nodup :=
  ((List.nodup_range).map (fun a b h => by unfold cexY at h; omega)).filter _

theorem cb_Xp_nodup (hr : 1 ≤ r) : ((cexXp M r).filter (· ≠ 0)).Nodup := by
  refine (List.nodup_append.2 ⟨List.nodup_range, ?_, ?_⟩).filter _
  · refine List.nodup_flatMap.2 ⟨fun c hc => ?_, ?_⟩
    · rw [cb_mem_Cs] at hc
      refine List.nodup_range.map_on fun a ha b hb h => ?_
      rw [List.mem_range] at ha hb
      have := (cb_U_inj hc.1 hc.1 (by omega) (by omega) (by omega) (by omega) h).2
      omega
    · refine (cb_Cs_nodup M).pairwise_of_forall_ne fun c hc c' hc' hne => ?_
      rw [cb_mem_Cs] at hc hc'
      refine List.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s', hs', e⟩ := List.mem_map.1 hx'
      rw [List.mem_range] at hs hs'
      exact hne (cb_U_inj hc'.1 hc.1 (by omega) (by omega) (by omega) (by omega) e).1.symm
  · intro a ha b hb e
    subst e
    rw [List.mem_range] at ha
    obtain ⟨c, _, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hb
    have := cb_U_ge (M := M) (r := r) c (s + 1)
    omega

theorem cb_Yp_nodup (hr : 1 ≤ r) : ((cexYp M r).filter (· ≠ cexY M 0)).Nodup := by
  refine (List.nodup_append.2 ⟨(List.nodup_range).map (fun a b h => by unfold cexY at h; omega), ?_, ?_⟩).filter _
  · refine (cb_Cs_nodup M).map_on fun c hc c' hc' h => ?_
    rw [cb_mem_Cs] at hc hc'
    exact (cb_U_inj hc.1 hc'.1 hr le_rfl hr le_rfl h).1
  · intro a ha b hb e
    subst e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, _, e⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hi
    have := cb_U_ge (M := M) (r := r) c r
    unfold cexY at e
    omega

end BlockEquilibration
