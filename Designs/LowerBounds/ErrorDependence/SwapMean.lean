import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.GateCount.Sign

/-!
# The mean sign of a set of sites stays away from its Haar value

Input `|0…0⟩` on two copies, then a fixed list `r` of Haar averaged two-site gates (latest gate first), then the swap of
the two copies of the sites in `B`. Its mean is `pull a r B` with `a = q/(q²+1)`
(`Designs/LowerBounds/GateCount/Sign.lean`), and under Haar it is `haarSwap n q |B|`
(`Designs/CutBounds/SwapOperators.lean`). This file bounds the difference from below.

## Proof

Both functions of `B` obey the rule `gateOp a e` for one gate on the edge `e`, the Haar one because a gate does not
change the Haar average (`gateOp_haarSwap`). So the difference `E_r` obeys it as well, it is nonnegative, and it takes
the same value on `B` and on its complement. For the empty list it is at least `1/3` on nonempty proper sets if `n ≥ 3`
(`haarSwap_le_two_thirds`). A gate `{x, y}` with `x ∈ B`, `y ∉ B` gives
`E_{e::r}(B) = a (E_r(B \ {x}) + E_r(B ∪ {y}))`, and one of the two terms may be dropped. For `v ∈ B` with `p` other
sites in `B`, drop `B ∪ {y}` if `x ≠ v`: one factor `a` and one site less. If `x = v`, drop `B \ {v}`: one factor `a`
and one site more, which costs another factor `a` later. If `B ∪ {y}` is the set of all sites, use instead that
`B \ {v}` has the complement `{v, y}`. This gives `E_r(B) ≥ (1/3) a^(2 t_v + p)` with `t_v` the number of gates at `v`.

## Main results

* `le_of_gateOp_recursion`: the induction, for any function with these properties.
* `pow_le_pull_sub`: `(1/3) a^(2 t_v + p) ≤ pull a r B − haarSwap n q |B|`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.GateCount

variable {n q : ℕ}

/-! ## The rule for one gate -/

theorem gateOp_sub (a : ℝ) (e : Edge n) (f g : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    gateOp a e f B - gateOp a e g B = gateOp a e (fun A => f A - g A) B := by
  simp only [gateOp]
  split_ifs <;> ring

theorem gateOp_compl (a : ℝ) (e : Edge n) {f : Finset (Fin n) → ℝ}
    (hf : ∀ A : Finset (Fin n), f Aᶜ = f A) (B : Finset (Fin n)) : gateOp a e f Bᶜ = gateOp a e f B := by
  have hiff : IsConflict Bᶜ e ↔ IsConflict B e := by
    simp only [IsConflict, mem_compl, not_not]
    tauto
  have h1 : Bᶜ \ {e.1.1, e.1.2} = (B ∪ {e.1.1, e.1.2})ᶜ := by ext; simp; tauto
  have h2 : Bᶜ ∪ {e.1.1, e.1.2} = (B \ {e.1.1, e.1.2})ᶜ := by ext; simp; tauto
  unfold gateOp
  by_cases h : IsConflict B e
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, h1, h2, hf (B ∪ {e.1.1, e.1.2}), hf (B \ {e.1.1, e.1.2})]
    ring
  · have h' : ¬IsConflict Bᶜ e := fun h' => h (hiff.1 h')
    rw [ite_eq_right h', ite_eq_right h, hf B]

/-- The means are the same for a set and its complement. -/
theorem pull_compl (a : ℝ) (r : List (Edge n)) (B : Finset (Fin n)) : pull a r Bᶜ = pull a r B := by
  induction r generalizing B with
  | nil => rfl
  | cons e r ih => exact gateOp_compl a e (f := pull a r) ih B

/-! ## The Haar means -/

theorem haarSwap_eq (hq : 1 ≤ q) {b : ℕ} (hb : b ≤ n) :
    haarSwap n q b = ((q : ℝ) ^ b + (q : ℝ) ^ (n - b)) / ((q : ℝ) ^ n + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h : (q : ℝ) ^ (n - b) = (q : ℝ) ^ n / (q : ℝ) ^ b := by rw [pow_sub₀ _ hq0 hb, div_eq_mul_inv]
  unfold haarSwap
  rw [h]

/-- The Haar mean is the same for a set and its complement. -/
theorem haarSwap_sub (hq : 1 ≤ q) {b : ℕ} (hb : b ≤ n) : haarSwap n q (n - b) = haarSwap n q b := by
  rw [haarSwap_eq hq (Nat.sub_le n b), haarSwap_eq hq hb, Nat.sub_sub_self hb, add_comm ((q : ℝ) ^ (n - b))]

/-- For `n ≥ 3` the Haar mean of the swap on a nonempty proper set is at most `2/3`. -/
theorem haarSwap_le_two_thirds (hq : 2 ≤ q) (hn : 3 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    haarSwap n q b ≤ 2 / 3 := by
  have key : ∀ u w : ℝ, 2 ≤ u → 2 ≤ w → (4 ≤ u ∨ 4 ≤ w) → (u + w) / (u * w + 1) ≤ 2 / 3 := by
    intro u w hu hw h
    have hu0 : 0 < u := by linarith only [hu]
    have hw0 : 0 < w := by linarith only [hw]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases h with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hw), hu, hw, h]
    · nlinarith only [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h), hu, hw, h]
  have hp2 : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ≤ (q : ℝ) ^ m := by
    intro m hm
    have h : 2 ≤ q ^ m := hq.trans (Nat.le_self_pow (by omega) q)
    exact_mod_cast h
  have hp4 : ∀ m : ℕ, 2 ≤ m → (4 : ℝ) ≤ (q : ℝ) ^ m := by
    intro m hm
    have h : 4 ≤ q ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
        _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
    exact_mod_cast h
  have hq1 : 1 ≤ q := by omega
  have hN : (q : ℝ) ^ n = (q : ℝ) ^ b * (q : ℝ) ^ (n - b) := by rw [← pow_add, Nat.add_sub_cancel' hbn.le]
  rw [haarSwap_eq hq1 hbn.le, hN]
  refine key _ _ (hp2 b hb) (hp2 (n - b) (by omega)) ?_
  by_cases h : 2 ≤ b
  · exact Or.inl (hp4 b h)
  · exact Or.inr (hp4 (n - b) (by omega))

/-- One gate does not change the Haar means. -/
theorem gateOp_haarSwap (hq : 2 ≤ q) (hn : 1 ≤ n) (e : Edge n) (B : Finset (Fin n)) :
    gateOp ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e (fun A => haarSwap n q A.card) B = haarSwap n q B.card := by
  have : NeZero q := ⟨by omega⟩
  have h : ∀ A : Finset (Fin n),
      (wallOp Aᶜ * haarCE 2 0 Unit (pure (zeroTwo n q))).trace.re = haarSwap n q A.card :=
    fun A => trace_wallOp_haarCE hq hn A _ (trace_pure _) (trace_wallOp_zero _)
  have h1 := trace_mul_gateCE_wallOp hq B e (haarCE 2 0 Unit (pure (zeroTwo n q)))
  rw [gateCE_haarCE] at h1
  simp only [h] at h1
  exact h1.symm

/-! ## The difference from the Haar means -/

/-- The difference of the means follows the rule for one gate. -/
theorem pull_cons_sub (hq : 2 ≤ q) (hn : 1 ≤ n) (e : Edge n) (r : List (Edge n)) (B : Finset (Fin n)) :
    pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (e :: r) B - haarSwap n q B.card =
      gateOp ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e
        (fun A => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r A - haarSwap n q A.card) B := by
  have h := gateOp_sub ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e (pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r)
    (fun A => haarSwap n q A.card) B
  rw [gateOp_haarSwap hq hn] at h
  exact h

/-- The mean after any list of gates is at least the Haar mean. -/
theorem haarSwap_le_pull (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) (B : Finset (Fin n)) :
    haarSwap n q B.card ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B := by
  induction r generalizing B with
  | nil =>
    have hB : B.card ≤ n := by simpa using card_le_univ B
    show haarSwap n q B.card ≤ 1
    exact haarSwap_le_one hq hB
  | cons e r ih =>
    refine sub_nonneg.1 ?_
    rw [pull_cons_sub hq hn, gateOp]
    have h : ∀ A : Finset (Fin n), 0 ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r A - haarSwap n q A.card :=
      fun A => sub_nonneg.2 (ih A)
    by_cases hc : IsConflict B e
    · rw [ite_eq_left hc]
      exact mul_nonneg (by positivity) (add_nonneg (h _) (h _))
    · rw [ite_eq_right hc]
      exact h B

/-- **The induction.** Let `E r B` follow the rule `gateOp a e` for one gate, `0 ≤ a ≤ 1`, let it be nonnegative and
equal on a set and its complement, and at least `c ≥ 0` on nonempty proper sets for the empty list. If `n ≥ 3`, then
`E r B ≥ c a^(2 t_v + p)` for every proper set `B` that consists of `v` and `p` other sites, where `t_v` is the number
of gates of `r` at `v`. -/
theorem le_of_gateOp_recursion {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hn : 3 ≤ n)
    (E : List (Edge n) → Finset (Fin n) → ℝ) (hnil : ∀ B : Finset (Fin n), B.Nonempty → B ≠ univ → c ≤ E [] B)
    (hcons : ∀ (e : Edge n) (r : List (Edge n)) (B : Finset (Fin n)), E (e :: r) B = gateOp a e (E r) B)
    (h0 : ∀ (r : List (Edge n)) (B : Finset (Fin n)), 0 ≤ E r B)
    (hcompl : ∀ (r : List (Edge n)) (B : Finset (Fin n)), E r Bᶜ = E r B) (v : Fin n) (r : List (Edge n)) :
    ∀ (p : ℕ) (B : Finset (Fin n)), v ∈ B → B ≠ univ → B.card = p + 1 → c * a ^ (2 * siteDeg r v + p) ≤ E r B := by
  have hpow : ∀ i j : ℕ, i ≤ j → c * a ^ j ≤ c * a ^ i := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha1 hij) hc
  induction r with
  | nil =>
    intro p B hv hB _
    refine le_trans ?_ (hnil B ⟨v, hv⟩ hB)
    have h := hpow 0 (2 * siteDeg ([] : List (Edge n)) v + p) (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h
  | cons e r ih =>
    intro p B hv hB hp
    rw [hcons, gateOp]
    split_ifs with hcon
    swap
    · refine le_trans (hpow (2 * siteDeg r v + p) _ ?_) (ih p B hv hB hp)
      rw [siteDeg_cons]
      omega
    have key : ∀ x y : Fin n, x ∈ B → y ∉ B → ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} →
        (∀ w, (w = e.1.1 ∨ w = e.1.2) ↔ (w = x ∨ w = y)) →
        c * a ^ (2 * siteDeg (e :: r) v + p) ≤ a * (E r (B \ {e.1.1, e.1.2}) + E r (B ∪ {e.1.1, e.1.2})) := by
      intro x y hx hy hpair hmem
      have e1 : B \ {e.1.1, e.1.2} = B.erase x := by
        rw [hpair]
        ext w
        simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
        constructor
        · tauto
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩
      have e2 : B ∪ {e.1.1, e.1.2} = insert y B := by
        rw [hpair]
        ext w
        simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (h | h | h)
          exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
        · tauto
      rw [e1, e2]
      have hvy : v ≠ y := fun h => hy (h ▸ hv)
      by_cases hvx : v = x
      · -- the gate acts on `v`
        have ht : siteDeg (e :: r) v = siteDeg r v + 1 := by
          rw [siteDeg_cons, ite_eq_left ((hmem v).2 (Or.inl hvx))]
        by_cases hu : insert y B = univ
        · -- `B \ {v}` is the complement of `{v, y}`
          have hco : B.erase x = ({v, y} : Finset (Fin n))ᶜ := by
            ext w
            simp only [mem_erase, mem_compl, mem_insert, mem_singleton, not_or]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨fun h => h1 (h.trans hvx), fun h => hy (h ▸ h2)⟩
            · rintro ⟨h1, h2⟩
              have hw : w ∈ insert y B := by
                rw [hu]
                exact mem_univ w
              exact ⟨fun h => h1 (h.trans hvx.symm), (mem_insert.1 hw).resolve_left h2⟩
          have hcard : ({v, y} : Finset (Fin n)).card = 1 + 1 := card_pair hvy
          have hne : ({v, y} : Finset (Fin n)) ≠ univ := by
            intro h
            have h1 := congrArg Finset.card h
            rw [hcard, card_univ, Fintype.card_fin] at h1
            omega
          have h1 : c * a ^ (2 * siteDeg r v + 1) ≤ E r (B.erase x) := by
            rw [hco, hcompl]
            exact ih 1 {v, y} (mem_insert_self v {y}) hne hcard
          calc c * a ^ (2 * siteDeg (e :: r) v + p) ≤ c * a ^ (2 * siteDeg r v + 1 + 1) :=
                hpow _ _ (by rw [ht]; omega)
            _ = a * (c * a ^ (2 * siteDeg r v + 1)) := by ring
            _ ≤ a * (E r (B.erase x) + E r (insert y B)) :=
                mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (h0 r _))) ha0
        · have h1 := ih (p + 1) (insert y B) (mem_insert_of_mem hv) hu (by rw [card_insert_of_notMem hy, hp])
          calc c * a ^ (2 * siteDeg (e :: r) v + p) = a * (c * a ^ (2 * siteDeg r v + (p + 1))) := by
                rw [ht]
                ring
            _ ≤ a * (E r (B.erase x) + E r (insert y B)) :=
                mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_left (h0 r _))) ha0
      · -- the gate does not act on `v`
        have ht : siteDeg (e :: r) v = siteDeg r v := by
          have hnot : ¬(v = e.1.1 ∨ v = e.1.2) := fun h => ((hmem v).1 h).elim hvx hvy
          rw [siteDeg_cons, ite_eq_right hnot, add_zero]
        have hvE : v ∈ B.erase x := mem_erase.2 ⟨hvx, hv⟩
        have hcE : (B.erase x).card = p := by rw [card_erase_of_mem hx, hp, Nat.add_sub_cancel]
        have hp0 : 0 < (B.erase x).card := card_pos.2 ⟨v, hvE⟩
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        have hne : B.erase x ≠ univ := by
          intro h
          have h2 : x ∈ B.erase x := by
            rw [h]
            exact mem_univ x
          exact (mem_erase.1 h2).1 rfl
        have h1 := ih m (B.erase x) hvE hne (hcE.trans hm)
        calc c * a ^ (2 * siteDeg (e :: r) v + p) = a * (c * a ^ (2 * siteDeg r v + m)) := by
              rw [ht, hm]
              ring
          _ ≤ a * (E r (B.erase x) + E r (insert y B)) :=
              mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (h0 r _))) ha0
    rcases hcon with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact key _ _ hx hy rfl fun _ => Iff.rfl
    · exact key _ _ hy hx (pair_comm _ _) fun _ => or_comm

/-- **The mean sign stays away from its Haar value.** Let `n ≥ 3` and let `B` be a proper set of sites that consists of
`v` and `p` other sites. After any list `r` of gates with `t_v` gates at `v` the mean of the swap on `B` exceeds the
Haar mean by at least `(1/3) a^(2 t_v + p)`, `a = q/(q²+1)`. -/
theorem pow_le_pull_sub (hq : 2 ≤ q) (hn : 3 ≤ n) (v : Fin n) (r : List (Edge n)) (p : ℕ) (B : Finset (Fin n))
    (hv : v ∈ B) (hB : B ≠ univ) (hp : B.card = p + 1) :
    1 / 3 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (2 * siteDeg r v + p) ≤
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B - haarSwap n q B.card := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have ha1 : (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hqr]
  have hnil : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ →
      (1 / 3 : ℝ) ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ([] : List (Edge n)) A - haarSwap n q A.card := by
    intro A hA hAu
    have hAn : A.card < n := by simpa using (card_lt_iff_ne_univ A).2 hAu
    have h := haarSwap_le_two_thirds hq hn hA.card_pos hAn
    show (1 / 3 : ℝ) ≤ 1 - haarSwap n q A.card
    linarith only [h]
  have hcompl : ∀ (l : List (Edge n)) (A : Finset (Fin n)),
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l Aᶜ - haarSwap n q Aᶜ.card =
        pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l A - haarSwap n q A.card := by
    intro l A
    have hA : A.card ≤ n := by simpa using card_le_univ A
    rw [pull_compl, card_compl, Fintype.card_fin, haarSwap_sub (by omega) hA]
  exact le_of_gateOp_recursion ha0 ha1 (by norm_num) hn
    (fun l A => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l A - haarSwap n q A.card) hnil
    (fun e l A => pull_cons_sub hq (by omega) e l A)
    (fun l A => sub_nonneg.2 (haarSwap_le_pull hq (by omega) l A)) hcompl v r p B hv hB hp

end StrongKDesign.GateCount

end
