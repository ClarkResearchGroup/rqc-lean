import Designs.Strong.Additive.SecondMoments.Trees.Local.Semigroup

/-!
# From many active sources to many active targets

Sources `W`, targets `U`, and disjoint regions `Rg u ∋ u`. A site that is active stays active in its own region
at any later time up to `Smax` with probability at least `δ`. An active source reaches a target `v` in time `ℓ`
with probability at least `κ`, without using the regions of any set `E` of other targets. Each target gets `m`
attempts of duration `ℓ`, one target after the other. Then all but a small fraction of the targets behave as if
they were active at the end independently with probability `δ (1 − (1 − κ)^m)`; the error `|U| m (1 − δ)^{|W|}`
is the probability that at the start of some attempt no source is active.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {r : Edge n → ℝ}

/-- The hypotheses on sources, targets and regions. -/
structure BlockHyp (q : ℕ) (r : Edge n → ℝ) (W U : Finset (Fin n)) (Rg : Fin n → Finset (Fin n))
    (δ κ ℓ Smax : ℝ) : Prop where
  self_mem : ∀ u ∈ W ∪ U, u ∈ Rg u
  disj : ((W ∪ U : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Rg
  surv : ∀ u ∈ W ∪ U, ∀ s, 0 ≤ s → s ≤ Smax → δ ≤ semi q r (Rg u) s (ind u) {u}
  reach : ∀ u ∈ W, ∀ v ∈ U, ∀ E ⊆ U, v ∉ E → κ ≤ semi q r (univ \ E.biUnion Rg) ℓ (ind v) {u}

/-! ## Products of non-activity factors

`noHit q r Rg θ s J` is `∏_{u ∈ J} (1 − θ S^{Rg u}_s x_u)`. At `θ = 1` and `J = W` it bounds the probability that no
source is active. -/

/-- A product of two numbers of `[0, 1]` is at most `1`. -/
theorem mul_le_one_of_mem {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- The product `∏_{u ∈ J} (1 − θ S^{Rg u}_s x_u)`. -/
def noHit (q : ℕ) (r : Edge n → ℝ) (Rg : Fin n → Finset (Fin n)) (θ s : ℝ) (J : Finset (Fin n)) : Fn n :=
  fun V => ∏ u ∈ J, (1 - θ * semi q r (Rg u) s (ind u) V)

/-- The restricted activity of a site is nonnegative. -/
theorem semi_ind_nonneg (hr : ∀ e, 0 ≤ r e) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin n)) (u : Fin n)
    (V : Finset (Fin n)) : 0 ≤ semi q r A s (ind u) V := by
  have h0 : (0 : Fn n) ≤ ind u := fun D => by
    unfold ind; split_ifs <;> norm_num
  exact semi_nonneg hr hs h0 V

/-- The restricted activity of a site is at most `1`. -/
theorem semi_ind_le_one (hr : ∀ e, 0 ≤ r e) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin n)) (u : Fin n)
    (V : Finset (Fin n)) : semi q r A s (ind u) V ≤ 1 := by
  have h1 : ind u ≤ fun _ => (1 : ℝ) := fun D => by
    unfold ind; split_ifs <;> norm_num
  have := semi_le_semi (q := q) (A := A) hr hs h1 V
  rwa [semi_const] at this

/-- Each factor of `noHit` lies in `[0, 1]`. -/
theorem noHit_factor_mem (hr : ∀ e, 0 ≤ r e) {θ s : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s)
    (A : Finset (Fin n)) (u : Fin n) (V : Finset (Fin n)) :
    0 ≤ 1 - θ * semi q r A s (ind u) V ∧ 1 - θ * semi q r A s (ind u) V ≤ 1 := by
  have h0 := semi_ind_nonneg (q := q) hr hs A u V
  have h1 := semi_ind_le_one (q := q) hr hs A u V
  constructor
  · exact sub_nonneg.2 (mul_le_one_of_mem hθ1 h0 h1)
  · exact sub_le_self _ (mul_nonneg hθ0 h0)

theorem noHit_nonneg (hr : ∀ e, 0 ≤ r e) {θ s : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s)
    (Rg : Fin n → Finset (Fin n)) (J V : Finset (Fin n)) : 0 ≤ noHit q r Rg θ s J V :=
  Finset.prod_nonneg fun u _ => (noHit_factor_mem hr hθ0 hθ1 hs (Rg u) u V).1

theorem noHit_le_one (hr : ∀ e, 0 ≤ r e) {θ s : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s)
    (Rg : Fin n → Finset (Fin n)) (J V : Finset (Fin n)) : noHit q r Rg θ s J V ≤ 1 :=
  Finset.prod_le_one₀ (fun u _ => (noHit_factor_mem hr hθ0 hθ1 hs (Rg u) u V).1)
    (fun u _ => (noHit_factor_mem hr hθ0 hθ1 hs (Rg u) u V).2)

theorem noHit_zero (Rg : Fin n → Finset (Fin n)) (θ : ℝ) (J V : Finset (Fin n)) :
    noHit q r Rg θ 0 J V = ∏ u ∈ J, (1 - θ * ind u V) := by
  unfold noHit
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [semi_zero]; rfl

/-- The full process run for time `t` on `noHit` at time `s`, times one antitone function of a further region. -/
theorem semi_noHit_mul_le (hr : ∀ e, 0 ≤ r e) {θ s t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {Rg : Fin n → Finset (Fin n)} {J C : Finset (Fin n)} (hself : ∀ u ∈ J, u ∈ Rg u)
    (hdisj : (J : Set (Fin n)).PairwiseDisjoint Rg) (hC : ∀ u ∈ J, Disjoint (Rg u) C) {g : Fn n}
    (hg0 : 0 ≤ g) (hg : Antitone g) (hgdep : DepOn C g) :
    semi q r univ t (fun V => g V * noHit q r Rg θ s J V) ≤
      fun V => semi q r C t g V * noHit q r Rg θ (s + t) J V := by
  set Rg' : Option (Fin n) → Finset (Fin n) := fun o => o.elim C Rg with hRg'
  set G : Option (Fin n) → Fn n :=
    fun o => o.elim g (fun u V => 1 - θ * semi q r (Rg u) s (ind u) V) with hG
  have hpd : ((insertNone J : Finset (Option (Fin n))) : Set (Option (Fin n))).PairwiseDisjoint Rg' := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insertNone] at ha hb
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some b => exact (hC b (hb b rfl)).symm
    | some a =>
      cases b with
      | none => exact hC a (ha a rfl)
      | some b => exact hdisj (ha a rfl) (hb b rfl) fun h => hab (congrArg some h)
  have key := semi_prod_le (q := q) (r := r) (C := univ) (t := t) hr ht (insertNone J) Rg' G hpd
    (fun _ _ => subset_univ _)
    (fun o _ => by
      cases o with
      | none => exact hg0
      | some u => exact fun V => (noHit_factor_mem hr hθ0 hθ1 hs (Rg u) u V).1)
    (fun o _ => by
      cases o with
      | none => exact hg
      | some u =>
        intro V V' hVV'
        have := semi_monotone (q := q) (A := Rg u) hr hs (ind_monotone u) hVV'
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left this hθ0) 1)
    (fun o ho => by
      cases o with
      | none => exact hgdep
      | some u =>
        intro V V' hVV'
        have hu : u ∈ J := by simpa using ho
        have := semi_depOn (q := q) (r := r) (ind_depOn (hself u hu)) s V V' hVV'
        change 1 - θ * semi q r (Rg u) s (ind u) V = 1 - θ * semi q r (Rg u) s (ind u) V'
        rw [this])
  have hL : (fun V => ∏ o ∈ insertNone J, G o V) = fun V => g V * noHit q r Rg θ s J V := by
    funext V
    rw [Finset.prod_insertNone]
    rfl
  have hR : (fun V => ∏ o ∈ insertNone J, semi q r (Rg' o) t (G o) V) =
      fun V => semi q r C t g V * noHit q r Rg θ (s + t) J V := by
    funext V
    rw [Finset.prod_insertNone]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    have hfun : G (some u) = (fun _ => (1 : ℝ)) - θ • semi q r (Rg u) s (ind u) := rfl
    change semi q r (Rg u) t (G (some u)) V = 1 - θ * semi q r (Rg u) (s + t) (ind u) V
    rw [hfun, map_sub, map_smul, semi_const, add_comm s t, semi_add_apply]
    rfl
  rwa [hL, hR] at key

/-- `noHit` at time `s`, run for a further time `t`, is at most `noHit` at time `s + t`. -/
theorem semi_noHit_le (hr : ∀ e, 0 ≤ r e) {θ s t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {Rg : Fin n → Finset (Fin n)} {J : Finset (Fin n)} (hself : ∀ u ∈ J, u ∈ Rg u)
    (hdisj : (J : Set (Fin n)).PairwiseDisjoint Rg) :
    semi q r univ t (noHit q r Rg θ s J) ≤ noHit q r Rg θ (s + t) J := by
  have key := semi_noHit_mul_le (q := q) (C := ∅) (g := fun _ => (1 : ℝ)) hr hθ0 hθ1 hs ht hself hdisj
    (fun u _ => disjoint_empty_right _) (fun _ => zero_le_one) antitone_const (fun _ _ _ => rfl)
  simpa only [one_mul, semi_const] using key

/-! ## The two inductions -/

/-- One target `v` with `k` attempts, the targets of `J` still to be treated, remaining time `R`. -/
theorem block_inner (hr : ∀ e, 0 ≤ r e) {W U : Finset (Fin n)} {Rg : Fin n → Finset (Fin n)} {δ κ ℓ Smax θ : ℝ}
    (h : BlockHyp q r W U Rg δ κ ℓ Smax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hℓ : 0 ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {J : Finset (Fin n)} {v : Fin n} (hJ : J ⊆ U) (hv : v ∈ U) (hvJ : v ∉ J)
    {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (hk : R + k * ℓ ≤ Smax) :
    semi q r univ (k * ℓ) (noHit q r Rg θ R (insert v J)) ≤ fun V =>
      (1 - θ * δ * (ind v V + (1 - ind v V) * (1 - (1 - κ) ^ k))) * noHit q r Rg θ (R + k * ℓ) J V +
        ∑ i ∈ range k, noHit q r Rg 1 (i * ℓ) W V := by
  have hJWU : J ⊆ W ∪ U := hJ.trans subset_union_right
  have hvWU : v ∈ W ∪ U := mem_union_right _ hv
  have hinsWU : insert v J ⊆ W ∪ U := insert_subset hvWU hJWU
  have hself : ∀ u ∈ J, u ∈ Rg u := fun u hu => h.self_mem u (hJWU hu)
  have hdisj : (J : Set (Fin n)).PairwiseDisjoint Rg := h.disj.subset (coe_subset.2 hJWU)
  have hθδ0 : 0 ≤ θ * δ := mul_nonneg hθ0 hδ0
  have hθδ1 : θ * δ ≤ 1 := mul_le_one_of_mem hθ1 hδ0 hδ1
  -- the factor of `v` once `v` is active
  have hactive : ∀ s, 0 ≤ s → s ≤ Smax → ∀ V,
      noHit q r Rg θ s (insert v J) V ≤ (1 - θ * δ * ind v V) * noHit q r Rg θ s J V := by
    intro s hs hsS V
    unfold noHit
    rw [prod_insert hvJ]
    refine mul_le_mul_of_nonneg_right ?_ (noHit_nonneg hr hθ0 hθ1 hs Rg J V)
    have hδv : δ * ind v V ≤ semi q r (Rg v) s (ind v) V := by
      by_cases hvV : v ∈ V
      · have h1 := h.surv v hvWU s hs hsS
        have h2 := semi_monotone (q := q) (A := Rg v) hr hs (ind_monotone v) (singleton_subset_iff.2 hvV)
        simpa [ind, hvV] using h1.trans h2
      · simpa [ind, hvV] using semi_ind_nonneg (q := q) hr hs (Rg v) v V
    rw [mul_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hδv hθ0) 1
  induction k with
  | zero =>
    intro V
    have hR' : R ≤ Smax := by simpa using hk
    simp only [Nat.cast_zero, zero_mul, add_zero, semi_zero, pow_zero, sub_self, mul_zero,
      range_zero, sum_empty]
    exact hactive R hR hR' V
  | succ k ih =>
    intro V
    dsimp only
    have hkℓ : 0 ≤ (k : ℝ) * ℓ := mul_nonneg k.cast_nonneg hℓ
    have hsucc : ((k + 1 : ℕ) : ℝ) * ℓ = ℓ + k * ℓ := by push_cast; ring
    have hRk : 0 ≤ R + k * ℓ := add_nonneg hR hkℓ
    have htime : R + k * ℓ + ℓ = R + ((k + 1 : ℕ) : ℝ) * ℓ := by rw [hsucc]; ring
    have hRk1 : 0 ≤ R + ((k + 1 : ℕ) : ℝ) * ℓ := htime ▸ add_nonneg hRk hℓ
    have hk' : R + k * ℓ ≤ Smax := by linarith only [hk, htime, hℓ]
    have hsum0 : 0 ≤ ∑ i ∈ range (k + 1), noHit q r Rg 1 (i * ℓ) W V :=
      sum_nonneg fun i _ => noHit_nonneg hr zero_le_one le_rfl (mul_nonneg i.cast_nonneg hℓ) Rg W V
    by_cases hvV : v ∈ V
    · have h1 := semi_noHit_le (q := q) (t := ((k + 1 : ℕ) : ℝ) * ℓ) hr hθ0 hθ1 hR
        (mul_nonneg (Nat.cast_nonneg _) hℓ) (fun u hu => h.self_mem u (hinsWU hu))
        (h.disj.subset (coe_subset.2 hinsWU)) V
      have h2 := h1.trans (hactive _ hRk1 hk V)
      have hind : ind v V = 1 := ite_eq_left hvV
      rw [hind] at h2 ⊢
      simp only [sub_self, zero_mul, add_zero]
      exact h2.trans (le_add_of_nonneg_right hsum0)
    · set c : ℝ := 1 - (1 - κ) ^ k with hc
      have hpow0 : 0 ≤ (1 - κ) ^ k := pow_nonneg (sub_nonneg.2 hκ1) k
      have hpow1 : (1 - κ) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.2 hκ1) (sub_le_self _ hκ0)
      have hc0 : 0 ≤ c := sub_nonneg.2 hpow1
      have hc1 : c ≤ 1 := sub_le_self _ hpow0
      have hcsucc : 1 - (1 - κ) ^ (k + 1) = c + (1 - c) * κ := by rw [hc, pow_succ]; ring
      set C : Finset (Fin n) := univ \ J.biUnion Rg with hC
      have hJC : ∀ u ∈ J, Disjoint (Rg u) C := fun u hu =>
        disjoint_sdiff.mono_left (subset_biUnion_of_mem Rg hu)
      have hvC : v ∈ C := by
        rw [hC, mem_sdiff, mem_biUnion]
        refine ⟨mem_univ _, fun ⟨u, hu, hvu⟩ => ?_⟩
        have hne : v ≠ u := fun e => hvJ (e ▸ hu)
        exact disjoint_left.1 (h.disj hvWU (hJWU hu) hne) (h.self_mem v hvWU) hvu
      set g : Fn n := (fun _ => 1 - θ * δ * c) - (θ * δ * (1 - c)) • ind v with hg
      have hcoef : 0 ≤ θ * δ * (1 - c) := mul_nonneg hθδ0 (sub_nonneg.2 hc1)
      have hgapp : ∀ D, g D = 1 - θ * δ * c - θ * δ * (1 - c) * ind v D := fun D => rfl
      have hg0 : 0 ≤ g := fun D => by
        have h1 : ind v D ≤ 1 := by unfold ind; split_ifs <;> norm_num
        have h2 := mul_le_mul_of_nonneg_left h1 hcoef
        rw [Pi.zero_apply, hgapp]
        linarith only [h2, hθδ1]
      have hganti : Antitone g := fun D D' hDD' => by
        rw [hgapp, hgapp]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ind_monotone v hDD') hcoef) _
      have hgdep : DepOn C g := fun D D' hDD' => by
        rw [hgapp, hgapp, ind_depOn hvC D D' hDD']
      have hstep : semi q r univ (((k + 1 : ℕ) : ℝ) * ℓ) (noHit q r Rg θ R (insert v J)) ≤
          semi q r univ ℓ ((fun D => g D * noHit q r Rg θ (R + k * ℓ) J D +
            (1 - (1 - θ * δ * c)) * 0) + ∑ i ∈ range k, noHit q r Rg 1 (i * ℓ) W) := by
        rw [hsucc, semi_add_apply]
        refine semi_le_semi hr hℓ fun D => ?_
        refine (ih hk' D).trans (le_of_eq ?_)
        rw [Pi.add_apply, Finset.sum_apply, hgapp]
        ring
      have hmain := semi_noHit_mul_le (q := q) hr hθ0 hθ1 hRk hℓ hself hdisj hJC hg0 hganti hgdep V
      rw [htime] at hmain
      have htail : ∀ i ∈ range k, semi q r univ ℓ (noHit q r Rg 1 (i * ℓ) W) V ≤
          noHit q r Rg 1 (((i + 1 : ℕ) : ℝ) * ℓ) W V := by
        intro i _
        have h1 := semi_noHit_le (q := q) (s := i * ℓ) (t := ℓ) (J := W) (Rg := Rg) hr zero_le_one le_rfl
          (mul_nonneg i.cast_nonneg hℓ) hℓ (fun u hu => h.self_mem u (mem_union_left _ hu))
          (h.disj.subset (coe_subset.2 subset_union_left)) V
        have e : (i : ℝ) * ℓ + ℓ = ((i + 1 : ℕ) : ℝ) * ℓ := by push_cast; ring
        rwa [e] at h1
      simp only [mul_zero, add_zero] at hstep
      have h1 := hstep V
      rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply] at h1
      have h2 := h1.trans (add_le_add hmain (sum_le_sum htail))
      have hgS : semi q r C ℓ g V = 1 - θ * δ * c - θ * δ * (1 - c) * semi q r C ℓ (ind v) V := by
        rw [hg, map_sub, map_smul, semi_const]
        rfl
      have hΘ0 := noHit_nonneg (q := q) hr hθ0 hθ1 hRk1 Rg J V
      have hΘ1 := noHit_le_one (q := q) hr hθ0 hθ1 hRk1 Rg J V
      have hind : ind v V = 0 := ite_eq_right hvV
      rw [hind, sum_range_succ', hcsucc]
      simp only [zero_add, sub_zero, one_mul]
      have h0 : noHit q r Rg 1 (((0 : ℕ) : ℝ) * ℓ) W V = ∏ u ∈ W, (1 - 1 * ind u V) := by
        rw [Nat.cast_zero, zero_mul, noHit_zero]
      rw [h0]
      by_cases hW : ∃ u ∈ W, u ∈ V
      · obtain ⟨u, huW, huV⟩ := hW
        have hκS : κ ≤ semi q r C ℓ (ind v) V :=
          (h.reach u huW v hv J hJ hvJ).trans
            (semi_monotone (q := q) (A := C) hr hℓ (ind_monotone v) (singleton_subset_iff.2 huV))
        have hfac : semi q r C ℓ g V ≤ 1 - θ * δ * (c + (1 - c) * κ) := by
          rw [hgS]
          have := mul_le_mul_of_nonneg_left hκS hcoef
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right hfac hΘ0
        have h4 : 0 ≤ ∏ u ∈ W, (1 - 1 * ind u V) := prod_nonneg fun u _ => by
          unfold ind; split_ifs <;> norm_num
        linarith only [h2, h3, h4]
      · have hnone : ∏ u ∈ W, (1 - 1 * ind u V) = 1 := prod_eq_one fun u hu => by
          have : u ∉ V := fun huV => hW ⟨u, hu, huV⟩
          simp [ind, this]
        have hfac : semi q r C ℓ g V ≤ 1 - θ * δ * c := by
          rw [hgS]
          exact sub_le_self _ (mul_nonneg hcoef (semi_ind_nonneg hr hℓ C v V))
        have h3 := mul_le_mul_of_nonneg_right hfac hΘ0
        have hd0 : 0 ≤ (1 - c) * κ := mul_nonneg (sub_nonneg.2 hc1) hκ0
        have hd1 : (1 - c) * κ ≤ 1 := mul_le_one_of_mem (sub_le_self _ hc0) hκ0 hκ1
        have h4 : θ * δ * ((1 - c) * κ) * noHit q r Rg θ (R + ((k + 1 : ℕ) : ℝ) * ℓ) J V ≤ 1 :=
          mul_le_one_of_mem (mul_le_one_of_mem hθδ1 hd0 hd1) hΘ0 hΘ1
        rw [hnone]
        linarith only [h2, h3, h4]

/-- The targets of `P` have been treated, those of `U \ P` not yet. -/
theorem block_outer (hr : ∀ e, 0 ≤ r e) {W U : Finset (Fin n)} {Rg : Fin n → Finset (Fin n)} {δ κ ℓ Smax θ : ℝ}
    (h : BlockHyp q r W U Rg δ κ ℓ Smax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hℓ : 0 ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (m : ℕ) (hS : U.card * m * ℓ ≤ Smax) {P : Finset (Fin n)} (hP : P ⊆ U) :
    semi q r univ (P.card * m * ℓ) (noHit q r Rg θ 0 U) ≤ fun V =>
      (1 - θ * δ * (1 - (1 - κ) ^ m)) ^ P.card * noHit q r Rg θ (P.card * m * ℓ) (U \ P) V +
        ∑ i ∈ range (P.card * m), noHit q r Rg 1 (i * ℓ) W V := by
  have hpow0 : 0 ≤ (1 - κ) ^ m := pow_nonneg (sub_nonneg.2 hκ1) m
  have hpow1 : (1 - κ) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.2 hκ1) (sub_le_self _ hκ0)
  set a : ℝ := 1 - θ * δ * (1 - (1 - κ) ^ m) with ha
  have ha0 : 0 ≤ a :=
    sub_nonneg.2 (mul_le_one_of_mem (mul_le_one_of_mem hθ1 hδ0 hδ1) (sub_nonneg.2 hpow1) (sub_le_self _ hpow0))
  induction P using Finset.induction with
  | empty =>
    intro V
    simp only [card_empty, Nat.cast_zero, zero_mul, semi_zero, pow_zero, one_mul, sdiff_empty,
      range_zero, sum_empty, add_zero]
    exact le_rfl
  | insert v P hvP ih =>
    intro V
    dsimp only
    have hPU : P ⊆ U := (subset_insert _ _).trans hP
    have hvU : v ∈ U := hP (mem_insert_self _ _)
    set J : Finset (Fin n) := U \ insert v P with hJ
    have hJU : J ⊆ U := sdiff_subset
    have hvJ : v ∉ J := fun hv => (mem_sdiff.1 hv).2 (mem_insert_self _ _)
    have hUP : U \ P = insert v J := by
      ext x
      simp only [hJ, mem_insert, mem_sdiff, not_or]
      by_cases hx : x = v
      · subst hx; simp [hvU, hvP]
      · simp [hx]
    set R : ℝ := (P.card : ℝ) * m * ℓ with hR
    have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hℓ
    have hmℓ : 0 ≤ (m : ℝ) * ℓ := mul_nonneg m.cast_nonneg hℓ
    have htime : ((insert v P).card : ℝ) * m * ℓ = m * ℓ + R := by
      rw [card_insert_of_notMem hvP, hR]; push_cast; ring
    have htime' : ((insert v P).card : ℝ) * m * ℓ = R + m * ℓ := by rw [htime, add_comm]
    have hRm : R + m * ℓ ≤ Smax := by
      rw [← htime']
      refine le_trans ?_ hS
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hP)) m.cast_nonneg) hℓ
    have hcount : (insert v P).card * m = m + P.card * m := by
      rw [card_insert_of_notMem hvP]; ring
    have hstep : semi q r univ (m * ℓ + R) (noHit q r Rg θ 0 U) ≤
        semi q r univ (m * ℓ) (a ^ P.card • noHit q r Rg θ R (insert v J) +
          ∑ i ∈ range (P.card * m), noHit q r Rg 1 (i * ℓ) W) := by
      rw [semi_add_apply]
      refine semi_le_semi hr hmℓ fun D => ?_
      refine (ih hPU D).trans (le_of_eq ?_)
      rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hUP]
    have h1 := hstep V
    rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      ← htime] at h1
    have hin := block_inner hr h hδ0 hδ1 hκ0 hκ1 hℓ hθ0 hθ1 hJU hvU hvJ hR0 m hRm V
    rw [← htime'] at hin
    have hT0 : 0 ≤ ((insert v P).card : ℝ) * m * ℓ := htime' ▸ add_nonneg hR0 hmℓ
    have hΘ0 := noHit_nonneg (q := q) hr hθ0 hθ1 hT0 Rg J V
    have hfac : 1 - θ * δ * (ind v V + (1 - ind v V) * (1 - (1 - κ) ^ m)) ≤ a := by
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ0 hδ0)) 1
      unfold ind
      split_ifs
      · linarith only [hpow0]
      · linarith only
    have hin' : semi q r univ (m * ℓ) (noHit q r Rg θ R (insert v J)) V ≤
        a * noHit q r Rg θ ((insert v P).card * m * ℓ) J V + ∑ i ∈ range m, noHit q r Rg 1 (i * ℓ) W V :=
      hin.trans (add_le_add (mul_le_mul_of_nonneg_right hfac hΘ0) le_rfl)
    have htail : ∀ i ∈ range (P.card * m), semi q r univ (m * ℓ) (noHit q r Rg 1 (i * ℓ) W) V ≤
        noHit q r Rg 1 (((m + i : ℕ) : ℝ) * ℓ) W V := by
      intro i _
      have h2 := semi_noHit_le (q := q) (s := i * ℓ) (t := m * ℓ) (J := W) (Rg := Rg) hr zero_le_one le_rfl
        (mul_nonneg i.cast_nonneg hℓ) hmℓ (fun u hu => h.self_mem u (mem_union_left _ hu))
        (h.disj.subset (coe_subset.2 subset_union_left)) V
      have e : (i : ℝ) * ℓ + m * ℓ = ((m + i : ℕ) : ℝ) * ℓ := by push_cast; ring
      rwa [e] at h2
    -- the errors of the first `m` attempts do not exceed `a ^ P.card` times themselves
    have herr0 : 0 ≤ ∑ i ∈ range m, noHit q r Rg 1 (i * ℓ) W V :=
      sum_nonneg fun i _ => noHit_nonneg hr zero_le_one le_rfl (mul_nonneg i.cast_nonneg hℓ) Rg W V
    have ha1 : a ^ P.card ≤ 1 :=
      pow_le_one₀ ha0 (sub_le_self _ (mul_nonneg (mul_nonneg hθ0 hδ0) (sub_nonneg.2 hpow1)))
    have h3 := mul_le_mul_of_nonneg_left hin' (pow_nonneg ha0 P.card)
    have h4 := mul_le_of_le_one_left herr0 ha1
    have h5 := h1.trans (add_le_add le_rfl (sum_le_sum htail))
    rw [mul_add, ← mul_assoc, ← pow_succ] at h3
    rw [hcount, sum_range_add, card_insert_of_notMem hvP]
    rw [card_insert_of_notMem hvP] at h3 h5
    linarith only [h3, h4, h5]

theorem block_prod_le (hr : ∀ e, 0 ≤ r e) {W U : Finset (Fin n)} {Rg : Fin n → Finset (Fin n)} {δ κ ℓ Smax θ : ℝ}
    (h : BlockHyp q r W U Rg δ κ ℓ Smax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hℓ : 0 ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (m : ℕ) (hS : U.card * m * ℓ ≤ Smax) {V : Finset (Fin n)} (hWV : W ⊆ V) :
    semi q r univ (U.card * m * ℓ) (fun D => ∏ v ∈ U, (1 - θ * ind v D)) V ≤
      (1 - θ * δ * (1 - (1 - κ) ^ m)) ^ U.card + U.card * m * (1 - δ) ^ W.card := by
  have hF : (fun D => ∏ v ∈ U, (1 - θ * ind v D)) = noHit q r Rg θ 0 U :=
    funext fun D => (noHit_zero Rg θ U D).symm
  have h1 := block_outer hr h hδ0 hδ1 hκ0 hκ1 hℓ hθ0 hθ1 m hS (subset_refl U) V
  have h0 : noHit q r Rg θ (U.card * m * ℓ) ∅ V = 1 := rfl
  dsimp only at h1
  rw [sdiff_self, bot_eq_empty, h0, mul_one] at h1
  rw [hF]
  refine h1.trans (add_le_add le_rfl ?_)
  have herr : ∀ i ∈ range (U.card * m), noHit q r Rg 1 (i * ℓ) W V ≤ (1 - δ) ^ W.card := by
    intro i hi
    have hiℓ : 0 ≤ (i : ℝ) * ℓ := mul_nonneg i.cast_nonneg hℓ
    have hiS : (i : ℝ) * ℓ ≤ Smax := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hℓ) hS
      exact_mod_cast (mem_range.1 hi).le
    unfold noHit
    rw [← prod_const]
    refine prod_le_prod₀ (fun u _ => (noHit_factor_mem hr zero_le_one le_rfl hiℓ (Rg u) u V).1) fun u hu => ?_
    have hu' : u ∈ W ∪ U := mem_union_left _ hu
    have h2 := h.surv u hu' _ hiℓ hiS
    have h3 := semi_monotone (q := q) (A := Rg u) hr hiℓ (ind_monotone u) (singleton_subset_iff.2 (hWV hu))
    rw [one_mul]
    exact sub_le_sub_left (h2.trans h3) 1
  refine (sum_le_sum herr).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]

/-- At least `K` targets are active at the end, except with small probability. -/
theorem block_step (hr : ∀ e, 0 ≤ r e) {W U : Finset (Fin n)} {Rg : Fin n → Finset (Fin n)} {δ κ ℓ Smax θ : ℝ}
    (h : BlockHyp q r W U Rg δ κ ℓ Smax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hℓ : 0 ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m K : ℕ) (hS : U.card * m * ℓ ≤ Smax) {V : Finset (Fin n)} (hWV : W ⊆ V) :
    1 - ((1 - θ * δ * (1 - (1 - κ) ^ m)) ^ U.card + U.card * m * (1 - δ) ^ W.card) / (1 - θ) ^ K ≤
      semi q r univ (U.card * m * ℓ) (fun D => if K ≤ (D ∩ U).card then 1 else 0) V := by
  have hθ : 0 < 1 - θ := sub_pos.2 hθ1
  have hT : 0 ≤ (U.card : ℝ) * m * ℓ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hℓ
  have hprod : ∀ D : Finset (Fin n), ∏ v ∈ U, (1 - θ * ind v D) = (1 - θ) ^ (D ∩ U).card := by
    intro D
    have : ∀ v ∈ U, 1 - θ * ind v D = if v ∈ D then 1 - θ else 1 := fun v _ => by
      unfold ind; split_ifs <;> ring
    rw [prod_congr rfl this, prod_ite_mem, prod_const, inter_comm]
  have hle : (fun _ => (1 : ℝ)) - ((1 - θ) ^ K)⁻¹ • (fun D => ∏ v ∈ U, (1 - θ * ind v D)) ≤
      fun D => if K ≤ (D ∩ U).card then (1 : ℝ) else 0 := by
    intro D
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hprod D]
    dsimp only
    split_ifs with hK
    · exact sub_le_self _ (mul_nonneg (inv_nonneg.2 (pow_nonneg hθ.le _)) (pow_nonneg hθ.le _))
    · have h1 : (1 - θ) ^ K ≤ (1 - θ) ^ (D ∩ U).card :=
        pow_le_pow_of_le_one hθ.le (sub_le_self _ hθ0) (not_le.1 hK).le
      rw [sub_nonpos, inv_mul_eq_div, one_le_div (pow_pos hθ K)]
      exact h1
  have h1 := semi_le_semi (q := q) (A := univ) hr hT hle V
  rw [map_sub, map_smul, semi_const, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  refine le_trans (sub_le_sub_left ?_ 1) h1
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (block_prod_le hr h hδ0 hδ1 hκ0 hκ1 hℓ hθ0 hθ1.le m hS hWV)
    (inv_nonneg.2 (pow_nonneg hθ.le _))

/-- A single target. -/
theorem target_hit (hr : ∀ e, 0 ≤ r e) {W : Finset (Fin n)} {x : Fin n} {Rg : Fin n → Finset (Fin n)}
    {δ κ ℓ Smax : ℝ} (h : BlockHyp q r W {x} Rg δ κ ℓ Smax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hℓ : 0 ≤ ℓ) (m : ℕ) (hS : m * ℓ ≤ Smax) {V : Finset (Fin n)} (hWV : W ⊆ V) :
    δ * (1 - (1 - κ) ^ m) - m * (1 - δ) ^ W.card ≤ semi q r univ (m * ℓ) (ind x) V := by
  have h1 := block_prod_le (θ := 1) hr h hδ0 hδ1 hκ0 hκ1 hℓ zero_le_one le_rfl m
    (by rwa [card_singleton, Nat.cast_one, one_mul]) hWV
  have hF : (fun D => ∏ v ∈ ({x} : Finset (Fin n)), (1 - 1 * ind v D)) = (fun _ => (1 : ℝ)) - ind x := by
    funext D
    rw [prod_singleton, one_mul]
    rfl
  rw [hF, card_singleton, Nat.cast_one, one_mul, one_mul, pow_one, map_sub, semi_const, Pi.sub_apply] at h1
  linarith only [h1]

end StrongDesign.Local

end
