import Misc.Designs.BlockEquilibration.WallCost.CexBadSites

/-!
# Proposition 8(b): the genealogy of `P_M`, phase by phase

Note 9(b) ("Genealogy"), step 2. Sites and labels are natural numbers; `w = chainSite M r c` and
`v = cb_v M r c` (`v_0 = x_0`, `v_s = u_{c,s}`, `v_{r+1} = y_0`).

* `busy(X) busy(Y)` act deterministically (`cb_busyXY`): afterwards the labels are `cb_l0` (`X ↦ x_0`,
  `Y ↦ y_0`).
* From the labels `cb_l0`, the chains give the path edges `(v_i, v_{i+1})` (`cb_gen_CH`), after which
  `w_i ↦ v_{i+1}` (`cb_lab_CH`).
* The zipper of chain `c` gives `r - s` copies of `(v_{s+1}, v_s)` for `s = r-1, …, 1`, after which
  `w_t ↦ v_1` for `1 ≤ t ≤ r-1` (`cb_zips`).
* `busy(X')` gives the star `(v_1, x_0)` (once from `x_c`, once from each `u_{c,s}`, `s < r`), then self-loops;
  `busy(Y')` gives only self-loops; the final labels are `x_0` on `X'` and `y_0` on `Y'` (`cb_phases`).
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-! ## Generic facts on fresh lists -/

theorem cb_fresh_iff {D : List (ℕ × ℕ)} : cb_fresh D ↔ D.Pairwise (fun a e => e.1 ≠ a.1 ∧ e.2 ≠ a.1) := by
  induction D with
  | nil => simp [cb_fresh]
  | cons d D ih => simp only [cb_fresh, List.pairwise_cons, ih]

theorem cb_look_of_mem {D : List (ℕ × ℕ)} (h : cb_fresh D) {x y : ℕ} (hm : (x, y) ∈ D) :
    cb_look D x = y := by
  induction D with
  | nil => simp at hm
  | cons d D ih =>
    simp only [cb_look]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hx : x ≠ d.1 := (h.1 _ hm).1
      simp only [hx, ↓reduceIte]
      exact ih h.2 hm

variable {M r : ℕ}

/-! ## `busy(X) busy(Y)` -/

theorem cb_mem_Xsf {x : ℕ} : x ∈ (cexXs M).filter (· ≠ 0) ↔ 1 ≤ x ∧ x ≤ M := by
  rw [List.mem_filter, decide_eq_true_iff, cexXs, List.mem_range]; omega

theorem cb_mem_Ysf {x : ℕ} : x ∈ (cexYs M).filter (· ≠ cexY M 0) ↔ M + 2 ≤ x ∧ x ≤ 2 * M + 1 := by
  rw [List.mem_filter, decide_eq_true_iff, cexYs, List.mem_map]
  simp only [List.mem_range, cexY]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩; omega
  · intro h; exact ⟨⟨x - (M + 1), by omega, by omega⟩, by omega⟩

theorem cb_busyXY (Q : ℕ) (hQ : 1 ≤ Q) :
    cb_lab (busyPairs Q (cexXs M) 0 ++ busyPairs Q (cexYs M) (cexY M 0)) id = cb_l0 M ∧
      cb_busyOK (busyPairs Q (cexXs M) 0 ++ busyPairs Q (cexYs M) (cexY M 0)) (id : ℕ → ℕ) := by
  have h1 : cb_lab (busyPairs Q (cexXs M) 0) (id : ℕ → ℕ) =
      fun x => if x ∈ (cexXs M).filter (· ≠ 0) then 0 else x :=
    cb_busy_lab Q hQ (cexXs M) 0 cb_Xs_nodup id
  set g : ℕ → ℕ := fun x => if x ∈ (cexXs M).filter (· ≠ 0) then 0 else x with hg
  have h2 : cb_lab (busyPairs Q (cexYs M) (cexY M 0)) g =
      fun x => if x ∈ (cexYs M).filter (· ≠ cexY M 0) then g (cexY M 0) else g x :=
    cb_busy_lab Q hQ (cexYs M) (cexY M 0) cb_Ys_nodup g
  refine ⟨?_, cb_busyOK_append (cb_busy_ok Q hQ (cexXs M) 0 cb_Xs_nodup id fun z _ y h => h) ?_⟩
  · rw [cb_lab_append, h1, h2]
    funext x
    simp only [hg]
    simp only [cb_mem_Xsf, cb_mem_Ysf]
    simp only [cb_l0, cexY]
    have e1 : ¬ (1 ≤ M + 1 + 0 ∧ M + 1 + 0 ≤ M) := by omega
    simp only [e1, ↓reduceIte]
    split_ifs <;> omega
  · rw [h1]
    refine cb_busy_ok Q hQ (cexYs M) (cexY M 0) cb_Ys_nodup g fun z hz y hy => ?_
    rw [cb_mem_Ysf] at hz
    simp only [hg, cb_mem_Xsf] at hy
    split_ifs at hy <;> omega

/-! ## The chains -/

theorem cb_CH_mem {d : ℕ × ℕ} : d ∈ (cexCs M).flatMap (chainPairs M r) ↔
    ∃ c i, 1 ≤ c ∧ c ≤ M ∧ i ≤ r ∧ d = (chainSite M r c i, chainSite M r c (i + 1)) := by
  simp only [List.mem_flatMap, cb_mem_Cs, chainPairs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, i, hi, rfl⟩; exact ⟨c, i, hc.1, hc.2, by omega, rfl⟩
  · rintro ⟨c, i, h1, h2, h3, rfl⟩; exact ⟨c, ⟨h1, h2⟩, i, by omega, rfl⟩

theorem cb_CH_fresh : cb_fresh ((cexCs M).flatMap (chainPairs M r)) := by
  rw [cb_fresh_iff, List.pairwise_flatMap]
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [cb_mem_Cs] at hc
    rw [chainPairs, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i k} hi hk hik => ?_
    rw [List.mem_range] at hi hk
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (cb_w_inj (i := k) (k := i) hc.1 hc.2 hc.1 hc.2 (by omega) (by omega) e).2; omega
    · have := (cb_w_inj (i := k + 1) (k := i) hc.1 hc.2 hc.1 hc.2 (by omega) (by omega) e).2; omega
  · refine (cb_Cs_nodup M).pairwise_of_forall_ne fun c hc c' hc' hne => ?_
    rw [cb_mem_Cs] at hc hc'
    intro a ha e he
    simp only [chainPairs, List.mem_map, List.mem_range] at ha he
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨k, hk, rfl⟩ := he
    exact ⟨fun h => hne (cb_w_inj (i := k) (k := i) hc'.1 hc'.2 hc.1 hc.2 (by omega) (by omega) h).1.symm,
      fun h => hne (cb_w_inj (i := k + 1) (k := i) hc'.1 hc'.2 hc.1 hc.2 (by omega) (by omega) h).1.symm⟩

theorem cb_gen_CH :
    cb_gen ((cexCs M).flatMap (chainPairs M r)) (cb_l0 M) =
      (cexCs M).flatMap fun c => (List.range (r + 1)).map fun i => (cb_v M r c i, cb_v M r c (i + 1)) := by
  rw [cb_gen_fresh cb_CH_fresh, List.map_flatMap]
  refine List.flatMap_congr fun c hc => ?_
  rw [cb_mem_Cs] at hc
  rw [chainPairs, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp_apply, cb_l0_w hc.1 hc.2 (by omega : i ≤ r + 1),
    cb_l0_w hc.1 hc.2 (by omega : i + 1 ≤ r + 1)]

/-- The labels after the chains. -/
def cb_l1 (M r : ℕ) : ℕ → ℕ := cb_lab ((cexCs M).flatMap (chainPairs M r)) (cb_l0 M)

theorem cb_l1_w {c i : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hi : i ≤ r) :
    cb_l1 M r (chainSite M r c i) = cb_v M r c (i + 1) := by
  rw [cb_l1, cb_lab_fresh cb_CH_fresh, Function.comp_apply,
    cb_look_of_mem cb_CH_fresh (cb_CH_mem.2 ⟨c, i, hc, hcM, hi, rfl⟩), cb_l0_w hc hcM (by omega)]

theorem cb_l1_of {x : ℕ} (hx : ∀ c i, 1 ≤ c → c ≤ M → i ≤ r → chainSite M r c i ≠ x) :
    cb_l1 M r x = cb_l0 M x := by
  rw [cb_l1]
  refine cb_lab_of_not_first (fun d hd => ?_) _
  obtain ⟨c, i, h1, h2, h3, rfl⟩ := cb_CH_mem.1 hd
  exact hx c i h1 h2 h3

/-! ## The zippers -/

theorem cb_zip_first {c : ℕ} {d : ℕ × ℕ} (hd : d ∈ zipperPairs M r c) :
    ∃ t, 1 ≤ t ∧ t ≤ r - 1 ∧ d.1 = chainSite M r c t := by
  simp only [zipperPairs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at hd
  obtain ⟨s, ⟨s', hs', rfl⟩, i, hi, rfl⟩ := hd
  exact ⟨s' + 1 + i, by omega, by omega, rfl⟩

theorem cb_zip_aux (hr : 1 ≤ r) {c : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (k : ℕ) :
    ∀ (l : ℕ → ℕ), k ≤ r - 1 →
      (∀ i, i ≤ k → l (chainSite M r c i) = cb_v M r c (i + 1)) →
      (∀ t, k < t → t ≤ r - 1 → l (chainSite M r c t) = cb_v M r c (k + 1)) →
      cb_gen (((List.range k).reverse.map (· + 1)).flatMap fun s =>
          (List.range (r - s)).map fun i => (chainSite M r c (s + i), chainSite M r c (s - 1))) l =
        ((List.range k).reverse.map (· + 1)).flatMap
          (fun s => List.replicate (r - s) (cb_v M r c (s + 1), cb_v M r c s)) ∧
      ∀ t, 1 ≤ t → t ≤ r - 1 → cb_lab (((List.range k).reverse.map (· + 1)).flatMap fun s =>
          (List.range (r - s)).map fun i => (chainSite M r c (s + i), chainSite M r c (s - 1))) l
            (chainSite M r c t) = cb_v M r c 1 := by
  have winj : ∀ i k, i ≤ r + 1 → k ≤ r + 1 → chainSite M r c i = chainSite M r c k → i = k :=
    fun i k hi hk h => (cb_w_inj hc hcM hc hcM hi hk h).2
  induction k with
  | zero =>
    intro l _ _ h2
    refine ⟨rfl, fun t ht1 ht2 => ?_⟩
    exact h2 t (by omega) ht2
  | succ k ih =>
    intro l hk h1 h2
    have hS : (List.range (k + 1)).reverse.map (· + 1) = (k + 1) :: (List.range k).reverse.map (· + 1) := by
      simp [List.range_succ]
    rw [hS, List.flatMap_cons, List.flatMap_cons, cb_gen_append, cb_lab_append]
    set P := (List.range (r - (k + 1))).map fun i => chainSite M r c (k + 1 + i) with hP
    have hst : ((List.range (r - (k + 1))).map fun i =>
        (chainSite M r c (k + 1 + i), chainSite M r c (k + 1 - 1))) =
        P.map fun z => (z, chainSite M r c k) := by
      rw [hP, List.map_map]; rfl
    have hPn : P.Nodup := List.nodup_range.map_on fun a ha b hb h => by
      rw [List.mem_range] at ha hb
      have := winj _ _ (by omega) (by omega) h
      omega
    have hmemP : ∀ t, t ≤ r + 1 → (chainSite M r c t ∈ P ↔ k + 1 ≤ t ∧ t ≤ r - 1) := by
      intro t ht
      rw [hP, List.mem_map]
      constructor
      · rintro ⟨i, hi, e⟩
        rw [List.mem_range] at hi
        have := winj _ _ (by omega) ht e
        omega
      · intro h
        exact ⟨t - (k + 1), List.mem_range.2 (by omega), by rw [show k + 1 + (t - (k + 1)) = t by omega]⟩
    have hbP : chainSite M r c k ∉ P := fun h => by
      have := (hmemP k (by omega)).1 h
      omega
    rw [hst, cb_gen_star hPn hbP, cb_lab_star hPn hbP]
    set l' : ℕ → ℕ := fun x => if x ∈ P then l (chainSite M r c k) else l x with hl'
    have h1' : ∀ i, i ≤ k → l' (chainSite M r c i) = cb_v M r c (i + 1) := by
      intro i hi
      have : chainSite M r c i ∉ P := fun h => by have := (hmemP i (by omega)).1 h; omega
      simp only [hl', this, ↓reduceIte]
      exact h1 i (by omega)
    have h2' : ∀ t, k < t → t ≤ r - 1 → l' (chainSite M r c t) = cb_v M r c (k + 1) := by
      intro t ht1 ht2
      have : chainSite M r c t ∈ P := (hmemP t (by omega)).2 ⟨by omega, ht2⟩
      simp only [hl', this, ↓reduceIte]
      exact h1 k (by omega)
    obtain ⟨ihg, ihl⟩ := ih l' (by omega) h1' h2'
    refine ⟨?_, fun t ht1 ht2 => ihl t ht1 ht2⟩
    rw [ihg]
    congr 1
    rw [hP, List.map_map]
    have : ∀ i ∈ List.range (r - (k + 1)),
        ((fun z => (l z, l (chainSite M r c k))) ∘ fun i => chainSite M r c (k + 1 + i)) i =
          (cb_v M r c (k + 1 + 1), cb_v M r c (k + 1)) := by
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]
      rw [h1 k (by omega)]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [h1 (k + 1) le_rfl]
      · rw [h2 (k + 1 + i) (by omega) (by omega)]
    rw [List.map_congr_left this, List.map_const', List.length_range]

theorem cb_zips (hr : 1 ≤ r) (cs : List ℕ) (hcs : cs.Nodup) (hcs' : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ M)
    (l : ℕ → ℕ) (hl : ∀ c ∈ cs, ∀ i, i ≤ r - 1 → l (chainSite M r c i) = cb_v M r c (i + 1)) :
    cb_gen (cs.flatMap (zipperPairs M r)) l =
        cs.flatMap (fun c => ((List.range (r - 1)).reverse.map (· + 1)).flatMap
          (fun s => List.replicate (r - s) (cb_v M r c (s + 1), cb_v M r c s))) ∧
      ∀ c ∈ cs, ∀ t, 1 ≤ t → t ≤ r - 1 →
        cb_lab (cs.flatMap (zipperPairs M r)) l (chainSite M r c t) = cb_v M r c 1 := by
  induction cs generalizing l with
  | nil => exact ⟨rfl, fun c hc => by simp at hc⟩
  | cons c cs ih =>
    obtain ⟨hnc, hcs2⟩ := List.nodup_cons.1 hcs
    have hc := hcs' c List.mem_cons_self
    have hsub : ∀ c' ∈ cs, 1 ≤ c' ∧ c' ≤ M := fun c' h => hcs' c' (List.mem_cons_of_mem _ h)
    obtain ⟨zg, zl⟩ := cb_zip_aux (M := M) hr hc.1 hc.2 (r - 1) l le_rfl
      (fun i hi => hl c List.mem_cons_self i hi) (fun t h1 h2 => by omega)
    rw [List.flatMap_cons, List.flatMap_cons, cb_gen_append, cb_lab_append]
    have hnf : ∀ c' ∈ cs, ∀ i, i ≤ r + 1 → ∀ d ∈ zipperPairs M r c, d.1 ≠ chainSite M r c' i := by
      intro c' hc' i hi d hd e
      obtain ⟨t, ht1, ht2, e'⟩ := cb_zip_first hd
      rw [e'] at e
      have := (cb_w_inj hc.1 hc.2 (hsub c' hc').1 (hsub c' hc').2 (by omega) hi e).1
      exact hnc (this ▸ hc')
    have hl' : ∀ c' ∈ cs, ∀ i, i ≤ r - 1 →
        cb_lab (zipperPairs M r c) l (chainSite M r c' i) = cb_v M r c' (i + 1) := by
      intro c' hc' i hi
      rw [cb_lab_of_not_first (hnf c' hc' i (by omega)) l]
      exact hl c' (List.mem_cons_of_mem _ hc') i hi
    obtain ⟨ig, il⟩ := ih hcs2 hsub _ hl'
    refine ⟨?_, ?_⟩
    · rw [ig]
      exact congrArg (· ++ _) zg
    · intro c' hc' t ht1 ht2
      rcases List.mem_cons.1 hc' with rfl | hc'
      · rw [cb_lab_of_not_first]
        · exact zl t ht1 ht2
        · intro d hd e
          obtain ⟨c'', hc'', hd⟩ := List.mem_flatMap.1 hd
          obtain ⟨t', ht1', ht2', e'⟩ := cb_zip_first hd
          rw [e'] at e
          have := (cb_w_inj (hsub c'' hc'').1 (hsub c'' hc'').2 hc.1 hc.2 (by omega) (by omega) e).1
          exact hnc (this ▸ hc'')
      · exact il c' hc' t ht1 ht2

theorem cb_ZP_of {x : ℕ} (hx : ∀ c t, 1 ≤ c → c ≤ M → 1 ≤ t → t ≤ r - 1 → chainSite M r c t ≠ x)
    (l : ℕ → ℕ) : cb_lab ((cexCs M).flatMap (zipperPairs M r)) l x = l x := by
  refine cb_lab_of_not_first (fun d hd => ?_) l
  obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 hd
  rw [cb_mem_Cs] at hc
  obtain ⟨t, h1, h2, e⟩ := cb_zip_first hd
  rw [e]
  exact hx c t hc.1 hc.2 h1 h2

/-! ## `busy(X')` and `busy(Y')` -/

/-- The labels after the zippers. -/
def cb_l2 (M r : ℕ) : ℕ → ℕ := cb_lab ((cexCs M).flatMap (zipperPairs M r)) (cb_l1 M r)

theorem cb_zip_ne {c t x : ℕ} (_hc : 1 ≤ c) (ht : 1 ≤ t) (htr : t ≤ r - 1) (hx : x < 2 * M + 2) :
    chainSite M r c t ≠ x := by
  rw [cb_w_mid ht (by omega)]
  have := cb_U_ge (M := M) (r := r) c t
  omega

theorem cb_l2_zero : cb_l2 M r 0 = 0 := by
  rw [cb_l2, cb_ZP_of (fun c t hc _ ht htr => cb_zip_ne hc ht htr (by omega)), cb_l1_of]
  · simp [cb_l0]
  · intro c i hc hcM hi
    rcases cb_w_cases (M := M) (r := r) c i (by omega) with ⟨_, e⟩ | ⟨h1, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · omega
    · have := cb_U_ge (M := M) (r := r) c i; omega
    · omega

theorem cb_l2_x {c : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) : cb_l2 M r c = cb_v M r c 1 := by
  rw [cb_l2, cb_ZP_of (fun c' t hc' _ ht htr => cb_zip_ne hc' ht htr (by omega))]
  have := cb_l1_w (M := M) (r := r) hc hcM (Nat.zero_le r)
  rwa [cb_w_zero] at this

theorem cb_l2_u (hr : 1 ≤ r) {c s : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hs : 1 ≤ s) (hsr : s ≤ r - 1) :
    cb_l2 M r (cexU M r c s) = cb_v M r c 1 := by
  have h := (cb_zips (M := M) hr (cexCs M) (cb_Cs_nodup M) (fun c hc => cb_mem_Cs.1 hc) (cb_l1 M r)
    (fun c hc i hi => cb_l1_w (cb_mem_Cs.1 hc).1 (cb_mem_Cs.1 hc).2 (by omega))).2 c (cb_mem_Cs.2 ⟨hc, hcM⟩)
    s hs hsr
  rwa [cb_w_mid hs (by omega)] at h

theorem cb_l2_y {c : ℕ} (hcM : c ≤ M) : cb_l2 M r (M + 1 + c) = M + 1 := by
  rw [cb_l2, cb_ZP_of (fun c' t hc' _ ht htr => cb_zip_ne hc' ht htr (by omega)), cb_l1_of]
  · simp only [cb_l0]
    split_ifs <;> omega
  · intro c' i hc hcM' hi
    rcases cb_w_cases (M := M) (r := r) c' i (by omega) with ⟨_, e⟩ | ⟨h1, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · omega
    · have := cb_U_ge (M := M) (r := r) c' i; omega
    · omega

theorem cb_l2_ur (hr : 1 ≤ r) {c : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) : cb_l2 M r (cexU M r c r) = M + 1 := by
  rw [cb_l2, cb_ZP_of]
  · rw [← cb_w_mid hr le_rfl, cb_l1_w hc hcM le_rfl, cb_v_last]
  · intro c' t hc' hcM' ht htr e
    rw [cb_w_mid ht (by omega)] at e
    have := (cb_U_inj hc' hc ht (by omega) hr le_rfl e).2
    omega

/-- The phases after `busy(X) busy(Y)`. -/
def cb_R (M r Q : ℕ) : List (ℕ × ℕ) :=
  (cexCs M).flatMap (chainPairs M r) ++ (cexCs M).flatMap (zipperPairs M r) ++ busyPairs Q (cexXp M r) 0 ++
    busyPairs Q (cexYp M r) (cexY M 0)

theorem cb_cexPairs (M r Q : ℕ) :
    cexPairs M r Q = (busyPairs Q (cexXs M) 0 ++ busyPairs Q (cexYs M) (cexY M 0)) ++ cb_R M r Q := by
  simp [cexPairs, cb_R, List.append_assoc]

/-- The genealogy of `cb_R` from the labels `cb_l0`: the chain bundles, then self-loops; and the final labels. -/
theorem cb_phases (hM : 1 ≤ M) (hr : 1 ≤ r) (Q : ℕ) (hQ : 1 ≤ Q) :
    (∃ L, cb_gen (cb_R M r Q) (cb_l0 M) =
        ((cexCs M).flatMap fun c => (List.range (r + 1)).map fun i => (cb_v M r c i, cb_v M r c (i + 1))) ++
        ((cexCs M).flatMap fun c => ((List.range (r - 1)).reverse.map (· + 1)).flatMap
          (fun s => List.replicate (r - s) (cb_v M r c (s + 1), cb_v M r c s))) ++
        ((cexCs M).map (fun c => (cb_v M r c 1, 0)) ++
          (cexCs M).flatMap fun c => (List.range (r - 1)).map fun _ => (cb_v M r c 1, 0)) ++ L ∧
        ∀ e ∈ L, e.1 = e.2) ∧
      (∀ x, x < cexSites M r → cb_lab (cb_R M r Q) (cb_l0 M) x = 0 ∨
        cb_lab (cb_R M r Q) (cb_l0 M) x = M + 1) ∧
      cb_lab (cb_R M r Q) (cb_l0 M) 0 = 0 ∧ cb_lab (cb_R M r Q) (cb_l0 M) (M + 1) = M + 1 := by
  set g := cb_l2 M r with hg
  have hlab2 : cb_lab ((cexCs M).flatMap (chainPairs M r) ++ (cexCs M).flatMap (zipperPairs M r))
      (cb_l0 M) = g := by rw [cb_lab_append]; rfl
  set Xf := (cexXp M r).filter (· ≠ 0) with hXf
  set Yf := (cexYp M r).filter (· ≠ cexY M 0) with hYf
  have hlab3 : cb_lab (busyPairs Q (cexXp M r) 0) g = fun x => if x ∈ Xf then g 0 else g x :=
    cb_busy_lab Q hQ (cexXp M r) 0 (cb_Xp_nodup hr) g
  set g' : ℕ → ℕ := fun x => if x ∈ Xf then g 0 else g x with hg'
  have hlab4 : cb_lab (busyPairs Q (cexYp M r) (cexY M 0)) g' =
      fun x => if x ∈ Yf then g' (cexY M 0) else g' x :=
    cb_busy_lab Q hQ (cexYp M r) (cexY M 0) (cb_Yp_nodup hr) g'
  have hgy : g' (cexY M 0) = M + 1 := by
    have : cexY M 0 ∉ Xf := by
      rw [hXf, cb_mem_Xf]
      rintro (h | ⟨c, s, _, _, _, _, e⟩)
      · unfold cexY at h; omega
      · have := cb_U_ge (M := M) (r := r) c s; unfold cexY at e; omega
    simp only [hg', this, ↓reduceIte]
    exact cb_l2_y (Nat.zero_le M)
  have hYval : ∀ z ∈ Yf, g' z = M + 1 := by
    intro z hz
    rcases cb_mem_Yf.1 hz with hz1 | ⟨c', h1', h2', rfl⟩
    · have hX : z ∉ Xf := by
        rw [hXf, cb_mem_Xf]
        rintro (h | ⟨c, s, h1, _, h3, h4, rfl⟩)
        · omega
        · have := cb_U_ge (M := M) (r := r) c s; omega
      simp only [hg', hX, ↓reduceIte]
      have := cb_l2_y (M := M) (r := r) (c := z - (M + 1)) (by omega)
      rwa [show M + 1 + (z - (M + 1)) = z by omega] at this
    · have hX : cexU M r c' r ∉ Xf := by
        rw [hXf, cb_mem_Xf]
        rintro (h | ⟨c, s, h1, _, h3, h4, e⟩)
        · have := cb_U_ge (M := M) (r := r) c' r; omega
        · have := (cb_U_inj h1' h1 hr le_rfl h3 (by omega) e).2; omega
      simp only [hg', hX, ↓reduceIte]
      exact cb_l2_ur hr h1' h2'
  have hlabR : cb_lab (cb_R M r Q) (cb_l0 M) = fun x => if x ∈ Yf then g' (cexY M 0) else g' x := by
    rw [cb_R, cb_lab_append, cb_lab_append, hlab2, hlab3, hlab4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨L₁, hL₁, hl₁⟩ := cb_busy_gen Q hQ (cexXp M r) 0 (cb_Xp_nodup hr) g
    obtain ⟨L₂, hL₂, hl₂⟩ := cb_busy_gen Q hQ (cexYp M r) (cexY M 0) (cb_Yp_nodup hr) g'
    refine ⟨L₁ ++ (Yf.map (fun z => (g' z, g' (cexY M 0))) ++ L₂), ?_, ?_⟩
    · rw [cb_R, cb_gen_append, cb_gen_append, cb_gen_append, cb_lab_append, cb_lab_append, hlab2,
        hlab3]
      erw [hL₁, hL₂]
      rw [cb_gen_CH, ← cb_l1, (cb_zips (M := M) hr (cexCs M) (cb_Cs_nodup M) (fun c hc => cb_mem_Cs.1 hc)
        (cb_l1 M r) (fun c hc i hi => cb_l1_w (cb_mem_Cs.1 hc).1 (cb_mem_Cs.1 hc).2 (by omega))).1]
      have hXmap : ((cexXp M r).filter (· ≠ 0)).map (fun z => (g z, g 0)) =
          (cexCs M).map (fun c => (cb_v M r c 1, 0)) ++
            (cexCs M).flatMap fun c => (List.range (r - 1)).map fun _ => (cb_v M r c 1, 0) := by
        rw [cb_Xf, List.map_append, List.map_flatMap]
        congr 1
        · refine List.map_congr_left fun c hc => ?_
          rw [cb_mem_Cs] at hc
          rw [hg, cb_l2_x hc.1 hc.2, cb_l2_zero]
        · refine List.flatMap_congr fun c hc => ?_
          rw [cb_mem_Cs] at hc
          rw [List.map_map]
          refine List.map_congr_left fun s hs => ?_
          rw [List.mem_range] at hs
          simp only [Function.comp_apply]
          rw [hg, cb_l2_u hr hc.1 hc.2 (by omega) (by omega), cb_l2_zero]
      rw [hXmap]
      simp only [List.append_assoc]
      rfl
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hl₁ e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
        simp only [hYval z hz, hgy]
      · exact hl₂ e he
  · intro x hx
    rw [hlabR]
    simp only
    split_ifs with h1
    · exact Or.inr hgy
    · rcases cb_cover hr hx with h | h
      · simp only [hg']
        split_ifs with h2
        · exact Or.inl cb_l2_zero
        · left
          have : x = 0 := by
            by_contra hne
            exact h2 (List.mem_filter.2 ⟨h, decide_eq_true hne⟩)
          rw [this]; exact cb_l2_zero
      · right
        have : x = cexY M 0 := by
          by_contra hne
          exact h1 (List.mem_filter.2 ⟨h, decide_eq_true hne⟩)
        rw [this]; exact hgy
  · rw [hlabR]
    have h0Y : (0 : ℕ) ∉ Yf := by
      rw [hYf, cb_mem_Yf]
      rintro (h | ⟨c, _, _, e⟩)
      · omega
      · have := cb_U_ge (M := M) (r := r) c r; omega
    have h0X : (0 : ℕ) ∉ Xf := by simp [hXf]
    simp only [h0Y, ↓reduceIte, hg', h0X]
    exact cb_l2_zero
  · rw [hlabR]
    have : M + 1 ∉ Yf := by simp [hYf, cexY]
    simp only [this, ↓reduceIte]
    exact hgy

end BlockEquilibration
