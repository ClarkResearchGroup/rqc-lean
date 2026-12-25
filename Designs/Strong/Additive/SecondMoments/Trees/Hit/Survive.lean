import Designs.Strong.Additive.SecondMoments.Trees.Hit.Geometry

/-!
# Local survival

If the round-trip growth rate exceeds `1` (`HasCert q d`), then a site of height `h` that is active stays
recurrently active inside its own branch, with the parent edge only ever switching it off: at every time
`s ≤ h / ρ` it is active with probability at least `δ`, where `ρ` and `δ` depend only on `q` and `d`.

Proof. Let `z` be a site and `U` the `d^r` sites `r` levels below. By `star_step` along the path, the discounted
probabilities of going from `z` to `u ∈ U` and back are at least `c (G1 1)^r` each, so for large `r` there are
two times `t₁`, `t₂` with `∑_u P(z → u at t₁) P(u → z at t₂) ≥ 2` (`exists_times`). Given survival with
probability `δ` at height `ht z − r`, independence of the branches of the sites of `U` gives survival at height
`ht z` with probability at least `2 δ (1 − δ)^{|U|} ≥ δ`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Local

variable {n q d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

open Classical in
/-- The resolvent of `x_{c 0}` along a path `c 0, …, c r`, evaluated at `{c r}`: one hop at the far end and one
certificate step at each interior site. -/
theorem res_path_le {μ : ℝ} {G0 G1 : ℕ → ℝ} (hc : IsCert q d μ G0 G1) {G : SimpleGraph (Fin n)}
    {A : Finset (Fin n)} {c : ℕ → Fin n} {r : ℕ} (hr1 : 1 ≤ r) (hA : ∀ i ≤ r, c i ∈ A)
    (hadj : ∀ i < r, G.Adj (c i) (c (i + 1))) (hne : ∀ i, i + 2 ≤ r → c (i + 2) ≠ c i)
    (hint : ∀ i, 0 < i → i < r → ∀ y, G.Adj (c i) y → y ∈ A)
    (hdeg : ∀ i, 0 < i → i < r → (univ.filter fun y => G.Adj (c i) y).card = d + 1)
    (hdeg' : ∀ v, (univ.filter fun y => G.Adj v y).card ≤ d + 1)
    (htri : ∀ v y z, G.Adj v y → G.Adj v z → ¬ G.Adj y z) :
    coefP q / (μ + d + 1) ^ 2 * G1 1 ^ r ≤ res q (graphRate G) A μ (ind (c 0)) {c r} := by
  have hμ := hc.pos
  have hr := graphRate_nonneg G
  have hβ0 : 0 ≤ G1 1 := (hc.nonneg 1).trans (hc.le 1)
  have hβ1 : G1 1 ≤ 1 := hc.le_one 1
  have hf : 0 ≤ ind (c 0) := fun V => by
    unfold ind
    split_ifs <;> norm_num
  set φ := res q (graphRate G) A μ (ind (c 0)) with hφ
  have hφm : Monotone φ := res_monotone hr hμ (ind_monotone _)
  have hφ0 : 0 ≤ φ := res_nonneg hr hf
  have hφe : ∀ V, gen q (graphRate G) A φ V ≤ μ * φ V := fun V => by
    rw [hφ, gen_res hr hμ]
    exact sub_le_self _ (hf V)
  have hpos : 0 < μ + d + 1 := by positivity
  have hchain : ∀ i < r, G1 1 ^ i / (μ + d + 1) ≤ φ {c (i + 1), c i} := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := ind_le_res (q := q) (A := A) hr hμ (hA 0 (Nat.zero_le _)) {c 1, c 0}
      have h2 : ind (c 0) {c 1, c 0} = 1 := by simp [ind]
      have h3 : siteRate (graphRate G) (c 0) ≤ d + 1 := by
        rw [siteRate_graphRate]
        exact_mod_cast hdeg' (c 0)
      have h4 : 0 ≤ siteRate (graphRate G) (c 0) := by
        rw [siteRate_graphRate]
        positivity
      rw [h2] at h1
      rw [pow_zero]
      refine le_trans ?_ h1
      exact one_div_le_one_div_of_le (by linarith only [hμ, h4]) (by linarith only [h3])
    | succ i ih =>
      intro hi
      have h1 := star_step hc (v := c (i + 1)) (w := c i) (x := c (i + 2)) (hA _ hi.le)
        (hadj i (by omega)).symm (hadj (i + 1) hi) (hne i (by omega)) (hint _ (by omega) hi)
        (hdeg _ (by omega) hi) (fun y _ => hdeg' y) (fun y z => htri _ y z) hφm hφ0 hφe
      refine le_trans ?_ h1
      rw [pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) hβ0
  have h1 := hchain (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr1] at h1
  have h2 := hop_step (q := q) hμ (hA r le_rfl) (hA (r - 1) (by omega))
    (by
      have := (hadj (r - 1) (by omega)).symm
      rwa [Nat.sub_add_cancel hr1] at this)
    (hdeg' (c r)) hφm hφ0 hφe
  refine le_trans ?_ h2
  have hp : 0 ≤ coefP q / (μ + d + 1) := div_nonneg (Coins.coefP_nonneg q) hpos.le
  have h3 : G1 1 ^ r / (μ + d + 1) ≤ φ {c r, c (r - 1)} :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hβ0 hβ1 (Nat.sub_le r 1)) hpos.le) h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hp)
  rw [div_mul_div_comm, ← pow_two, div_mul_eq_mul_div]

/-- Every site of a tree graph has total rate at most `d + 1`. -/
theorem siteRate_tree_le (T : IsDaryTree d H root par ht) (v : Fin n) :
    siteRate (graphRate (treeGraph root par)) v ≤ d + 1 := by
  classical
  rw [siteRate_graphRate]
  exact_mod_cast T.degree_le v

/-- A site stays active for a bounded time with probability bounded below. -/
theorem exp_le_semi_self (T : IsDaryTree d H root par ht) {A : Finset (Fin n)} {z : Fin n} (hz : z ∈ A) {s τ : ℝ}
    (hs : 0 ≤ s) (hsτ : s ≤ τ) :
    Real.exp (-((d + 1) * τ)) ≤ semi q (graphRate (treeGraph root par)) A s (ind z) {z} := by
  have h := exp_mul_ind_le_semi (q := q) (graphRate_nonneg (treeGraph root par)) hs hz {z}
  have h1 : ind z {z} = 1 := by simp [ind]
  rw [h1, mul_one] at h
  refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h
  exact mul_le_mul (siteRate_tree_le T z) hsτ hs (by positivity)

/-- The sites of a block below a nonroot site: nonroot, in the branch, and `r` steps below the top. -/
theorem mem_blk_data (T : IsDaryTree d H root par ht) {z u : Fin n} {r : ℕ} (hz : z ≠ root)
    (hu : u ∈ blk par ht z r) : u ∈ darySub par z ∧ u ≠ root ∧ ht u + r = ht z ∧ par^[r] u = z := by
  obtain ⟨hmem, hh⟩ := mem_filter.1 hu
  have hzH := T.ht_lt hz
  refine ⟨hmem, ?_, hh, ?_⟩
  · intro h
    rw [h, T.ht_root] at hh
    omega
  · obtain ⟨k, hk⟩ := mem_darySub.1 hmem
    have h1 := T.ht_iterate u k
    rw [hk] at h1
    have hkr : k = r := by omega
    rwa [hkr] at hk

/-- The branches of the sites of one block are disjoint. -/
theorem blk_pairwiseDisjoint_self (T : IsDaryTree d H root par ht) {z : Fin n} {r : ℕ} (hz : z ≠ root) :
    ((blk par ht z r : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (darySub par) := by
  intro u hu v hv huv
  refine disjoint_left.2 fun x hxu hxv => huv ?_
  obtain ⟨-, hur, hhu, -⟩ := mem_blk_data T hz (mem_coe.1 hu)
  obtain ⟨-, -, hhv, -⟩ := mem_blk_data T hz (mem_coe.1 hv)
  obtain ⟨a, ha⟩ := mem_darySub.1 hxu
  obtain ⟨b, hb⟩ := mem_darySub.1 hxv
  exact T.eq_of_iterate_of_ht_eq ha hb hur (by omega)

/-- **Two times.** Going from `z` to a block `r` levels below at time `t₁` and back at time `t₂` has total weight
at least `2`, with `r` and the bound on the times independent of the tree. -/
theorem exists_two_times (hq : 2 ≤ q) (hd : 2 ≤ d) (hcert : HasCert q d) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht →
        ∀ z : Fin n, z ≠ root → r ≤ ht z → ∃ t₁ t₂ : ℝ, 1 ≤ t₁ ∧ t₁ ≤ T + 1 ∧ 0 ≤ t₂ ∧ t₂ ≤ T ∧
          2 ≤ ∑ u ∈ blk par ht z r,
            semi q (graphRate (treeGraph root par)) (darySub par z) t₁ (ind u) {z} *
              semi q (graphRate (treeGraph root par)) (darySub par z) t₂ (ind z) {u} := by
  obtain ⟨μ, G0, G1, hc, hgrow⟩ := hcert
  have hμ := hc.pos
  have hβ0 : 0 ≤ G1 1 := (hc.nonneg 1).trans (hc.le 1)
  have hp : 0 < coefP q := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    unfold coefP
    positivity
  set κ : ℝ := coefP q / (μ + d + 1) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * Real.exp (d + 1) / (μ ^ 2 * κ ^ 2)) hgrow
  set r := m + 1 with hrdef
  have hlarge : 4 * Real.exp (d + 1) ≤ μ ^ 2 * (κ ^ 2 * (d * G1 1 ^ 2) ^ r) := by
    have h1 : 4 * Real.exp (d + 1) / (μ ^ 2 * κ ^ 2) ≤ (d * G1 1 ^ 2) ^ r :=
      hm.le.trans (pow_le_pow_right₀ hgrow.le (by omega))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]
  refine ⟨r, by omega, (d : ℝ) ^ r / μ, by positivity, ?_⟩
  intro n H root par ht T z hz hrz
  set G := treeGraph root par with hG
  set A := darySub par z with hAdef
  have hr := graphRate_nonneg G
  have hcard : (blk par ht z r).card = d ^ r := T.card_blk hrz
  have hzH := T.ht_lt hz
  set M : ℝ := κ ^ 2 * (d * G1 1 ^ 2) ^ r with hMdef
  have hpath : ∀ u ∈ blk par ht z r,
      κ * G1 1 ^ r ≤ res q (graphRate G) A μ (ind u) {z} ∧
        κ * G1 1 ^ r ≤ res q (graphRate G) A μ (ind z) {u} := by
    intro u hu
    obtain ⟨huA, -, hhu, hur⟩ := mem_blk_data T hz hu
    have hht : ∀ i ≤ r, ht (par^[i] u) = ht u + i := by
      intro i hi
      rw [T.ht_iterate]
      omega
    have hnr : ∀ i ≤ r, par^[i] u ≠ root := by
      intro i hi h
      have h1 := hht i hi
      rw [h, T.ht_root] at h1
      omega
    have hA : ∀ i ≤ r, par^[i] u ∈ A := by
      intro i hi
      refine mem_darySub.2 ⟨r - i, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hur]
    have hadj : ∀ i < r, G.Adj (par^[i] u) (par^[i + 1] u) := by
      intro i hi
      rw [hG, T.treeGraph_adj]
      exact Or.inl ⟨hnr i hi.le, (Function.iterate_succ_apply' par i u).symm⟩
    have hne : ∀ i j, i ≤ r → j ≤ r → i ≠ j → par^[i] u ≠ par^[j] u := by
      intro i j hi hj hij h
      have h1 := hht i hi
      rw [h, hht j hj] at h1
      omega
    have hint : ∀ i, 0 < i → i < r → ∀ y, G.Adj (par^[i] u) y → y ∈ A := by
      intro i _ hi y hy
      rw [hG, T.treeGraph_adj] at hy
      rcases hy with ⟨-, h⟩ | ⟨-, h⟩
      · rw [← h, ← Function.iterate_succ_apply' par i u]
        exact hA _ hi
      · exact mem_darySub_of_par_mem (h ▸ hA i hi.le)
    classical
    have hdeg : ∀ i, 0 < i → i < r → (univ.filter fun y => G.Adj (par^[i] u) y).card = d + 1 := by
      intro i hi0 hi
      exact T.degree_eq (hnr i hi.le) (by rw [hht i hi.le]; omega)
    have hdeg' : ∀ v, (univ.filter fun y => G.Adj v y).card ≤ d + 1 := fun v => T.degree_le v
    have htri : ∀ v y w, G.Adj v y → G.Adj v w → ¬ G.Adj y w := fun v y w => T.triangle_free
    constructor
    · have h := res_path_le hc (A := A) (c := fun i => par^[i] u) (r := r) (by omega) hA hadj
        (fun i hi => hne _ _ hi (by omega) (by omega)) hint hdeg hdeg' htri
      rw [hur] at h
      exact h
    · have h := res_path_le hc (G := G) (A := A) (c := fun i => par^[r - i] u) (r := r) (by omega)
        (fun i _ => hA _ (Nat.sub_le _ _))
        (fun i hi => by
          have h := (hadj (r - (i + 1)) (by omega)).symm
          rwa [show r - (i + 1) + 1 = r - i by omega] at h)
        (fun i hi => hne _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega))
        (fun i hi0 hi => hint _ (by omega) (by omega))
        (fun i hi0 hi => hdeg _ (by omega) (by omega)) hdeg' htri
      simp only [Nat.sub_zero, Nat.sub_self, Function.iterate_zero, id_eq] at h
      rwa [hur] at h
  have hM : M ≤ ∑ u ∈ blk par ht z r,
      res q (graphRate G) A μ (ind u) {z} * res q (graphRate G) A μ (ind z) {u} := by
    have h1 : ∑ _u ∈ blk par ht z r, (κ * G1 1 ^ r) * (κ * G1 1 ^ r) = M := by
      rw [sum_const, hcard, nsmul_eq_mul, hMdef, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    rw [← h1]
    refine sum_le_sum fun u hu => ?_
    have h0 : 0 ≤ κ * G1 1 ^ r := mul_nonneg hκ0.le (pow_nonneg hβ0 _)
    exact mul_le_mul (hpath u hu).1 (hpath u hu).2 h0 (h0.trans (hpath u hu).1)
  have hT : 4 * (blk par ht z r).card * Real.exp (-(μ * ((d : ℝ) ^ r / μ))) ≤ μ ^ 2 * M := by
    have h1 : μ * ((d : ℝ) ^ r / μ) = (d : ℝ) ^ r := by field_simp
    have h2 : (d : ℝ) ^ r * Real.exp (-(d : ℝ) ^ r) ≤ 1 := by
      have h3 : (d : ℝ) ^ r ≤ Real.exp ((d : ℝ) ^ r) := by
        linarith only [Real.add_one_le_exp ((d : ℝ) ^ r)]
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(d : ℝ) ^ r)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    have h5 : 1 ≤ Real.exp (d + 1) := Real.one_le_exp (by positivity)
    rw [h1, hcard, Nat.cast_pow]
    linarith only [h2, h5, hlarge]
  have hind0 : ∀ v : Fin n, 0 ≤ ind v := fun v V => by
    unfold ind
    split_ifs <;> norm_num
  have hind1 : ∀ v : Fin n, ind v ≤ 1 := fun v V => by
    unfold ind
    split_ifs <;> norm_num
  obtain ⟨t₁, ht₁, t₂, ht₂, h⟩ := exists_times (q := q) (A := A) hr hμ (blk par ht z r) (fun u => ind u)
    (fun _ => ind z) (fun _ => {z}) (fun u => {u}) (fun _ _ => hind0 _) (fun _ _ => hind1 _)
    (fun _ _ => hind0 _) (fun _ _ => hind1 _) (by positivity) hM hT
  refine ⟨1 + t₁, t₂, by linarith only [ht₁.1], by linarith only [ht₁.2], ht₂.1, ht₂.2, ?_⟩
  -- `z` first waits for one time unit
  have hwait : ∀ u : Fin n, Real.exp (-(d + 1)) * semi q (graphRate G) A t₁ (ind u) {z}
      ≤ semi q (graphRate G) A (1 + t₁) (ind u) {z} := by
    intro u
    set g := semi q (graphRate G) A t₁ (ind u) with hg
    have hg0 : 0 ≤ g := semi_nonneg hr ht₁.1 (hind0 u)
    have hgm : Monotone g := semi_monotone hr ht₁.1 (ind_monotone u)
    have h1 : g {z} • ind z ≤ g := by
      intro V
      simp only [Pi.smul_apply, smul_eq_mul, ind]
      split_ifs with hzV
      · rw [mul_one]
        exact hgm (singleton_subset_iff.2 hzV)
      · rw [mul_zero]
        exact hg0 V
    have h2 := semi_le_semi (q := q) (A := A) hr zero_le_one h1 {z}
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
    rw [semi_add_apply, ← hg]
    refine le_trans ?_ h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hg0 _)
    have h3 := exp_le_semi_self (q := q) T (A := A) (mem_darySub_self z) (s := 1) (τ := 1) zero_le_one le_rfl
    rwa [mul_one] at h3
  have h2 : 2 * Real.exp (d + 1) ≤ ∑ u ∈ blk par ht z r,
      semi q (graphRate G) A t₁ (ind u) {z} * semi q (graphRate G) A t₂ (ind z) {u} :=
    le_trans (by linarith only [hlarge]) h
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(d + 1 : ℝ))).le
  have h4 : Real.exp (-(d + 1 : ℝ)) * (2 * Real.exp (d + 1)) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h4, mul_sum] at h3
  refine h3.trans (sum_le_sum fun u _ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hwait u) (semi_nonneg hr ht₂.1 (hind0 z) _)

/-- The largest of the `b u` over the active sites `u` of `U`, and `0` if there is none. -/
def maxOn (b : Fin n → ℝ) (U : Finset (Fin n)) : Fn n := fun V => U.fold max 0 fun u => b u * ind u V

/-- `maxOn` is nonnegative. -/
theorem maxOn_nonneg (b : Fin n → ℝ) (U : Finset (Fin n)) : 0 ≤ maxOn b U := fun _ =>
  (le_fold_max _).2 (Or.inl le_rfl)

/-- `maxOn` is monotone for nonnegative weights. -/
theorem maxOn_monotone {b : Fin n → ℝ} (hb : ∀ u, 0 ≤ b u) (U : Finset (Fin n)) : Monotone (maxOn b U) := by
  intro V W h
  refine (fold_max_le _).2 ⟨maxOn_nonneg b U W, fun u hu => ?_⟩
  exact (le_fold_max _).2 (Or.inr ⟨u, hu, mul_le_mul_of_nonneg_left (ind_monotone u h) (hb u)⟩)

/-- `maxOn` depends only on a region containing its sites. -/
theorem maxOn_depOn (b : Fin n → ℝ) {U A : Finset (Fin n)} (h : U ⊆ A) : DepOn A (maxOn b U) := by
  intro V W hVW
  refine fold_congr fun u hu => ?_
  rw [ind_depOn (h hu) V W hVW]

/-- **Peeling.** If each site of `U` survives in its own region with probability `δ`, the regions being disjoint,
then on a larger region the largest weight of an active site of `U` is kept, up to a factor. -/
theorem peel {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) {s δ : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (R : Fin n → Finset (Fin n)) {b : Fin n → ℝ} (hb : ∀ u, 0 ≤ b u) (U : Finset (Fin n)) (hmem : ∀ u ∈ U, u ∈ R u)
    (hdisj : (U : Set (Fin n)).PairwiseDisjoint R)
    (hsur : ∀ u ∈ U, ∀ V, δ * ind u V ≤ semi q r (R u) s (ind u) V) (C : Finset (Fin n)) (hC : ∀ u ∈ U, R u ⊆ C)
    (V : Finset (Fin n)) : (1 - δ) ^ U.card * δ * ∑ u ∈ U, b u * ind u V ≤ semi q r C s (maxOn b U) V := by
  induction U using Finset.induction_on generalizing C V with
  | empty =>
    rw [sum_empty, mul_zero]
    exact semi_nonneg hr hs (maxOn_nonneg b ∅) V
  | @insert i U hi ih =>
    set A := U.biUnion R with hA
    set B := R i with hB
    have hAB : Disjoint A B := by
      refine (disjoint_biUnion_left _ _ _).2 fun u hu => ?_
      exact hdisj (mem_coe.2 (mem_insert_of_mem hu)) (mem_coe.2 (mem_insert_self i U))
        (fun h => hi (h ▸ hu))
    have hUA : U ⊆ A := fun u hu => mem_biUnion.2 ⟨u, hu, hmem u (mem_insert_of_mem hu)⟩
    have hiB : i ∈ B := hmem i (mem_insert_self i U)
    have hABC : A ∪ B ⊆ C :=
      union_subset (biUnion_subset.2 fun u hu => hC u (mem_insert_of_mem hu)) (hC i (mem_insert_self i U))
    set Y := maxOn b U with hY
    have hY0 : 0 ≤ Y := maxOn_nonneg b U
    have hYd : DepOn A Y := maxOn_depOn b hUA
    set h : Fn n := fun W => max (b i - Y W) 0 with hh
    have hhd : DepOn A h := fun W W' hW => by simp only [hh, hYd W W' hW]
    have hF : maxOn b (insert i U) = Y + fun W => h W * ind i W := by
      funext W
      have h1 : maxOn b (insert i U) W = max (b i * ind i W) (Y W) := fold_insert hi
      rw [h1, Pi.add_apply]
      simp only [hh, ind]
      split_ifs
      · rw [mul_one, mul_one, ← max_add_add_left, add_sub_cancel, add_zero]
      · rw [mul_zero, mul_zero, add_zero]
        exact max_eq_right (hY0 W)
    have hSB : (fun W => (1 - δ) * Y W + δ * (b i * ind i W)) ≤ semi q r B s (maxOn b (insert i U)) := by
      intro W
      rw [hF, map_add, semi_of_depOn hAB.symm hYd, semi_mul_left hAB.symm hhd, Pi.add_apply]
      have h1 : h W * (δ * ind i W) ≤ h W * semi q r B s (ind i) W :=
        mul_le_mul_of_nonneg_left (hsur i (mem_insert_self i U) W) (le_max_right _ _)
      have h2 : (b i - Y W) * (δ * ind i W) ≤ h W * (δ * ind i W) := by
        refine mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hδ0 ?_)
        unfold ind
        split_ifs <;> norm_num
      have h3 : δ * ind i W * Y W ≤ δ * Y W := by
        refine mul_le_mul_of_nonneg_right ?_ (hY0 W)
        unfold ind
        split_ifs <;> linarith only [hδ0]
      linarith only [h1, h2, h3]
    have hchain : semi q r A s (fun W => (1 - δ) * Y W + δ * (b i * ind i W)) V
        ≤ semi q r C s (maxOn b (insert i U)) V := by
      refine le_trans (semi_le_semi hr hs hSB V) ?_
      refine semi_semi_le hr hs hAB hABC (maxOn_monotone hb _) (maxOn_depOn b ?_) V
      exact insert_subset (mem_union_right _ hiB) (hUA.trans subset_union_left)
    have hlin : semi q r A s (fun W => (1 - δ) * Y W + δ * (b i * ind i W)) V
        = (1 - δ) * semi q r A s Y V + δ * (b i * ind i V) := by
      have h1 : (fun W => (1 - δ) * Y W + δ * (b i * ind i W)) = (1 - δ) • Y + (δ * b i) • ind i := by
        funext W
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [h1, map_add, map_smul, map_smul, semi_of_depOn hAB (ind_depOn hiB)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hIH := ih (fun u hu => hmem u (mem_insert_of_mem hu))
      (hdisj.subset (coe_subset.2 (subset_insert i U))) (fun u hu => hsur u (mem_insert_of_mem hu)) A
      (fun u hu => subset_biUnion_of_mem R hu) V
    refine le_trans ?_ (hlin ▸ hchain)
    rw [card_insert_of_notMem hi, sum_insert hi]
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
    have h2 := mul_le_mul_of_nonneg_left hIH h1δ
    have h3 : (1 - δ) ^ (U.card + 1) * (δ * (b i * ind i V)) ≤ δ * (b i * ind i V) := by
      refine mul_le_of_le_one_left (mul_nonneg hδ0 (mul_nonneg (hb i) ?_))
        (pow_le_one₀ h1δ (by linarith only [hδ0]))
      unfold ind
      split_ifs <;> norm_num
    refine le_trans (le_of_eq ?_) (add_le_add h2 h3)
    ring

/-- **Local survival.** -/
theorem local_survival {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (hcert : HasCert q d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ ρ : ℕ, 1 ≤ ρ ∧
      ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht →
        ∀ (z : Fin n) (s : ℝ), z ≠ root → 0 ≤ s → ρ * s ≤ ht z →
          δ ≤ semi q (graphRate (treeGraph root par)) (darySub par z) s (ind z) {z} := by
  obtain ⟨r, hr1, τ, hτ, htimes⟩ := exists_two_times hq hd hcert
  set N : ℕ := d ^ r with hN
  set δ : ℝ := min (1 / (2 * (N : ℝ) + 2)) (Real.exp (-((d + 1) * (2 * τ + 2)))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (Real.exp_pos _)
  have hδN : δ ≤ 1 / (2 * (N : ℝ) + 2) := min_le_left _ _
  have hδ1 : δ ≤ 1 := by
    refine hδN.trans ?_
    rw [div_le_one (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hNδ : (N : ℝ) * δ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδN
    linarith only [hδN, hδ0]
  have hhalf : 1 / 2 ≤ (1 - δ) ^ N := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith only [hδ1]) N
    rw [← sub_eq_add_neg] at h
    linarith only [h, hNδ]
  refine ⟨δ, hδ0, hδ1, 2 * (r + 1), by omega, ?_⟩
  intro n H root par ht T z s hz hs hsz
  set R := graphRate (treeGraph root par) with hR
  have hRn : ∀ e, 0 ≤ R e := graphRate_nonneg _
  have hshort : ∀ (z : Fin n) (s : ℝ), 0 ≤ s → s ≤ 2 * τ + 2 → δ ≤ semi q R (darySub par z) s (ind z) {z} :=
    fun z s h0 h1 => (min_le_right _ _).trans (exp_le_semi_self T (mem_darySub_self z) h0 h1)
  have claim : ∀ (k : ℕ) (z : Fin n), z ≠ root → k * (r + 1) ≤ ht z → ∀ s : ℝ, 0 ≤ s → s ≤ k →
      δ ≤ semi q R (darySub par z) s (ind z) {z} := by
    intro k
    induction k with
    | zero =>
      intro z _ _ s h0 h1
      rw [Nat.cast_zero] at h1
      exact hshort z s h0 (by linarith only [h1, hτ])
    | succ k ih =>
      intro z hz hk s h0 h1
      by_cases hs2 : s ≤ 2 * τ + 2
      · exact hshort z s h0 hs2
      rw [Nat.succ_mul] at hk
      have hrz : r ≤ ht z := by omega
      obtain ⟨t₁, t₂, h11, h12, h21, h22, hsum⟩ := htimes n H root par ht T z hz hrz
      rw [← hR] at hsum
      set s' := s - t₁ - t₂ with hs'
      have hs'0 : 0 ≤ s' := by linarith only [hs2, h12, h22, hs']
      have hs'k : s' ≤ k := by
        rw [Nat.cast_succ] at h1
        linarith only [h1, h11, h21, hs']
      set A := darySub par z with hA
      set U := blk par ht z r with hU
      set b : Fin n → ℝ := fun u => semi q R A t₂ (ind z) {u} with hb
      have hind0 : ∀ v : Fin n, 0 ≤ ind v := fun v V => by
        unfold ind
        split_ifs <;> norm_num
      have hb0 : ∀ u, 0 ≤ b u := fun u => semi_nonneg hRn h21 (hind0 z) _
      have hmax : maxOn b U ≤ semi q R A t₂ (ind z) := by
        intro V
        refine (fold_max_le _).2 ⟨semi_nonneg hRn h21 (hind0 z) V, fun u _ => ?_⟩
        unfold ind
        split_ifs with huV
        · rw [mul_one]
          exact semi_monotone hRn h21 (ind_monotone z) (singleton_subset_iff.2 huV)
        · rw [mul_zero]
          exact semi_nonneg hRn h21 (hind0 z) V
      have hsur : ∀ u ∈ U, ∀ V, δ * ind u V ≤ semi q R (darySub par u) s' (ind u) V := by
        intro u hu V
        obtain ⟨-, hur, hhu, -⟩ := mem_blk_data T hz hu
        have h2 := ih u hur (by omega) s' hs'0 hs'k
        unfold ind
        split_ifs with huV
        · rw [mul_one]
          exact h2.trans (semi_monotone hRn hs'0 (ind_monotone u) (singleton_subset_iff.2 huV))
        · rw [mul_zero]
          exact semi_nonneg hRn hs'0 (hind0 u) V
      have hcard : U.card = N := T.card_blk hrz
      have hpeel : ((1 - δ) ^ N * δ) • (∑ u ∈ U, b u • ind u) ≤ semi q R A s' (maxOn b U) := by
        intro V
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← hcard]
        exact peel hRn hs'0 hδ0.le hδ1 (darySub par) hb0 U (fun u _ => mem_darySub_self u)
          (blk_pairwiseDisjoint_self T hz) hsur A
          (fun u hu => IsDaryTree.darySub_subset_of_mem (mem_blk_data T hz hu).1) V
      have hsplit : semi q R A s (ind z) = semi q R A t₁ (semi q R A s' (semi q R A t₂ (ind z))) := by
        rw [← semi_add_apply, ← semi_add_apply]
        congr 2
        rw [hs']
        ring
      have ht10 : 0 ≤ t₁ := zero_le_one.trans h11
      have h3 := semi_le_semi (q := q) (A := A) hRn ht10
        (hpeel.trans (semi_le_semi (q := q) (A := A) hRn hs'0 hmax)) {z}
      rw [← hsplit, map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h3
      simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h3
      have h4 : 2 ≤ ∑ u ∈ U, b u * semi q R A t₁ (ind u) {z} := by
        simpa only [mul_comm, hb] using hsum
      refine le_trans ?_ h3
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_nonneg (sub_nonneg.2 hδ1) N) hδ0.le)
      have h6 := mul_le_mul_of_nonneg_right hhalf hδ0.le
      linarith only [h5, h6]
  by_cases hs2 : s ≤ 2 * τ + 2
  · exact hshort z s hs hs2
  refine claim ⌈s⌉₊ z hz ?_ s hs (Nat.le_ceil s)
  have h1 := Nat.ceil_lt_add_one hs
  have h2 : (⌈s⌉₊ : ℝ) * (r + 1) ≤ ((2 * (r + 1) : ℕ) : ℝ) * s := by
    have h3 : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith only [h1, hs2, hτ]
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ r + 1 by positivity)
    push_cast
    linarith only [h4]
  exact_mod_cast h2.trans hsz

end StrongDesign

end
