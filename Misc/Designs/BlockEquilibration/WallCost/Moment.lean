import Misc.Designs.BlockEquilibration.WallCost.Basic
import Designs.TwoCopies.ConnectedBlocks.ClusterProcess

/-!
# Exponential moments of the partition process (Lemma 4, Corollary 4.1)

The adversarial value `advValue th f W t` is the Bellman value of the partition process of the note
(`wall_cost.md`, sections 0 and 5). A bound `E[f] ≤ g(p, B)` becomes `advValue th f B p ≤ g`, and is proved
by induction on the list `B`; the induction step is the supermartingale step of the note.

## Main results

* `expMoment` (Lemma 4): `E[(1+a)^{|p_end|-1}] ≤ (1+a)^{J-1} (1+aθ)^{|p|-J}`, `J = |p ∨ B|`.
* `lemmaC`: the first-order version `E[|p_end| - 1] ≤ (J-1) + θ(|p| - J)`.
* `windowMoment`, `windowMomentFrom` (Corollary 4.1): `K` disjoint windows give
  `(1 + aθ^K)^{n-2}` from singletons and `(1 + aθ^K)^{|p|-1}` from any start.
* `fixLeAdv` (first half of Proposition 7): fixed directions are one strategy of the adversary.

## Exported helper lemmas

`joinPair_eq_pairS`, `moveTo_eq_moveS`, `nParts_eq_numClasses`, `fixValue_eq_Fval`, `advValue_mono`,
`advValue_append`, `advValue_le_of_le_const`, `advValue_nonneg`, `joinList_eq_top_of_connected`,
`nParts_joinList_eq_one_of_connected`, `hasDisjointWindows_split`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Dictionary with the partition files -/

theorem joinPair_eq_pairS (a b : Fin n) : joinPair a b = pairS a b := rfl

theorem moveTo_eq_moveS (t : Setoid (Fin n)) (u v : Fin n) : moveTo t u v = moveS t u v := rfl

theorem nParts_eq_numClasses (t : Setoid (Fin n)) : nParts t = numClasses t := rfl

theorem fixValue_eq_Fval (th : ℝ) (D : List (Fin n × Fin n)) (t : Setoid (Fin n)) :
    fixValue th D t = Fval th D t := by
  induction D generalizing t with
  | nil => rfl
  | cons d D ih =>
    rw [fixValue, Fval, ih, ih]
    rfl

private theorem theta_nonneg' {q : ℝ} (hq : 1 < q) : 0 ≤ theta q :=
  div_nonneg (by linarith) (by positivity)

private theorem theta_le_one' {q : ℝ} (hq : 1 < q) : theta q ≤ 1 := by
  unfold theta
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (q - 1)]

private theorem pairS_comm' {V : Type*} (a b : V) : pairS a b = pairS b a := by
  have h1 : pairS b a b a := pairS_le.1 le_rfl
  have h2 : pairS a b a b := pairS_le.1 le_rfl
  exact le_antisymm (pairS_le.2 (Setoid.symm' _ h1)) (pairS_le.2 (Setoid.symm' _ h2))

private theorem moveS_bot' (u v : Fin n) : moveS (⊥ : Setoid (Fin n)) u v = ⊥ ⊔ pairS u v := by
  refine Setoid.ext fun x y => ?_
  rw [sup_pairS_rel]
  change relabel u v x = relabel u v y ↔ x = y ∨ (x = u ∧ v = y) ∨ (x = v ∧ u = y)
  by_cases hx : x = u <;> by_cases hy : y = u <;>
    simp [relabel, hx, hy] <;> grind

private theorem nParts_pos (hn : 1 ≤ n) (t : Setoid (Fin n)) : 1 ≤ nParts t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact numClasses_pos t

/-! ## Equations of `advValue` -/

private theorem adv_cons_of_rel {th : ℝ} {f : Setoid (Fin n) → ℝ} {e : Gate n} {W : List (Gate n)}
    {t : Setoid (Fin n)} (h : t e.fst e.snd) : advValue th f (e :: W) t = advValue th f W t := by
  simp [advValue, h]

private theorem adv_cons_of_not_rel {th : ℝ} {f : Setoid (Fin n) → ℝ} {e : Gate n} {W : List (Gate n)}
    {t : Setoid (Fin n)} (h : ¬ t e.fst e.snd) :
    advValue th f (e :: W) t =
      max (advValue th f W (t ⊔ joinPair e.fst e.snd))
        ((1 - th) * advValue th f W (t ⊔ joinPair e.fst e.snd) +
          th * max (advValue th f W (moveTo t e.fst e.snd)) (advValue th f W (moveTo t e.snd e.fst))) := by
  simp [advValue, h]

/-- Monotonicity of the adversarial value in the payoff. -/
theorem advValue_mono {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {f g : Setoid (Fin n) → ℝ}
    (h : ∀ t, f t ≤ g t) (W : List (Gate n)) (t : Setoid (Fin n)) :
    advValue th f W t ≤ advValue th g W t := by
  have h1' : 0 ≤ 1 - th := by linarith
  induction W generalizing t with
  | nil => exact h t
  | cons e W ih =>
    by_cases hr : t e.fst e.snd
    · rw [adv_cons_of_rel hr, adv_cons_of_rel hr]
      exact ih t
    · rw [adv_cons_of_not_rel hr, adv_cons_of_not_rel hr]
      refine max_le_max (ih _) ?_
      have a1 := ih (t ⊔ joinPair e.fst e.snd)
      have a2 := max_le_max (ih (moveTo t e.fst e.snd)) (ih (moveTo t e.snd e.fst))
      linarith only [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left a2 h0]

/-- Processing `L` and then `W` is processing `L` against the value function of `W`. -/
theorem advValue_append (th : ℝ) (f : Setoid (Fin n) → ℝ) (L W : List (Gate n)) (t : Setoid (Fin n)) :
    advValue th f (L ++ W) t = advValue th (advValue th f W) L t := by
  induction L generalizing t with
  | nil => rfl
  | cons e L ih =>
    by_cases hr : t e.fst e.snd
    · rw [List.cons_append, adv_cons_of_rel hr, adv_cons_of_rel hr, ih]
    · rw [List.cons_append, adv_cons_of_not_rel hr, adv_cons_of_not_rel hr]
      simp only [ih]

theorem advValue_le_of_le_const {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {f : Setoid (Fin n) → ℝ} {c : ℝ}
    (hf : ∀ t, f t ≤ c) (W : List (Gate n)) (t : Setoid (Fin n)) : advValue th f W t ≤ c := by
  have h1' : 0 ≤ 1 - th := by linarith
  induction W generalizing t with
  | nil => exact hf t
  | cons e W ih =>
    by_cases hr : t e.fst e.snd
    · rw [adv_cons_of_rel hr]
      exact ih t
    · rw [adv_cons_of_not_rel hr]
      refine max_le (ih _) ?_
      have a1 := ih (t ⊔ joinPair e.fst e.snd)
      have a2 := max_le (ih (moveTo t e.fst e.snd)) (ih (moveTo t e.snd e.fst))
      linarith only [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left a2 h0]

theorem advValue_nonneg {th : ℝ} {f : Setoid (Fin n) → ℝ} (hf : ∀ t, 0 ≤ f t) (W : List (Gate n))
    (t : Setoid (Fin n)) : 0 ≤ advValue th f W t := by
  induction W generalizing t with
  | nil => exact hf t
  | cons e W ih =>
    by_cases hr : t e.fst e.snd
    · rw [adv_cons_of_rel hr]
      exact ih t
    · rw [adv_cons_of_not_rel hr]
      exact le_max_of_le_left (ih _)

/-! ## `joinList` -/

private theorem joinList_cons (e : Gate n) (B : List (Gate n)) (t : Setoid (Fin n)) :
    joinList (e :: B) t = joinList B (t ⊔ pairS e.fst e.snd) := rfl

private theorem joinList_sup_pairS (R : List (Gate n)) (s : Setoid (Fin n)) (a b : Fin n) :
    joinList R (s ⊔ pairS a b) = joinList R s ⊔ pairS a b := by
  induction R generalizing s with
  | nil => rfl
  | cons e R ih =>
    simp only [joinList_cons]
    rw [sup_right_comm, ih]

private theorem joinList_mono (R : List (Gate n)) {s t : Setoid (Fin n)} (h : s ≤ t) :
    joinList R s ≤ joinList R t := by
  induction R generalizing s t with
  | nil => exact h
  | cons e R ih => exact ih (sup_le_sup_right h _)

private theorem le_joinList (R : List (Gate n)) (t : Setoid (Fin n)) : t ≤ joinList R t := by
  induction R generalizing t with
  | nil => exact le_rfl
  | cons e R ih => exact le_sup_left.trans (ih _)

private theorem joinList_cons_of_rel {e : Gate n} {B : List (Gate n)} {t : Setoid (Fin n)}
    (h : t e.fst e.snd) : joinList (e :: B) t = joinList B t := by
  rw [joinList_cons, sup_pairS_eq_self h]

private theorem nParts_joinList_le (R : List (Gate n)) (t : Setoid (Fin n)) :
    nParts (joinList R t) ≤ nParts t := numClasses_anti (le_joinList R t)

private theorem joinList_move_le (R : List (Gate n)) (t : Setoid (Fin n)) (u v : Fin n) :
    nParts (joinList R (moveS t u v)) ≤ nParts (joinList R (t ⊔ pairS u v)) + 1 := by
  obtain ⟨a, b, h⟩ := exists_moveS_sup_pairS t u v
  have := numClasses_le_sup_pairS_add_one (joinList R (moveS t u v)) a b
  rw [← joinList_sup_pairS, h] at this
  exact this

private theorem rel_of_mem_joinList {e : Gate n} :
    ∀ (B : List (Gate n)) (t : Setoid (Fin n)), e ∈ B → joinList B t e.fst e.snd
  | [], _, h => absurd h (by simp)
  | f :: B, t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_joinList B _ ((le_sup_right : pairS _ _ ≤ t ⊔ pairS _ _) (pairS_le.1 le_rfl))
    · exact rel_of_mem_joinList B _ h

/-- A connected gate graph joins everything. -/
theorem joinList_eq_top_of_connected {B : List (Gate n)} (h : (gateGraph B).Connected)
    (t : Setoid (Fin n)) : joinList B t = ⊤ := by
  have hadj : ∀ x y, (gateGraph B).Adj x y → joinList B t x y := by
    intro x y hxy
    simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hxy
    obtain ⟨⟨e, he, hz⟩, _⟩ := hxy
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rel_of_mem_joinList B t he
    · exact Setoid.symm' _ (rel_of_mem_joinList B t he)
  have key : ∀ x y, (gateGraph B).Reachable x y → joinList B t x y := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact Setoid.refl' _ _
    | cons ha _ ih => exact Setoid.trans' _ (hadj _ _ ha) ih
  exact eq_top_iff.2 fun x y _ => key x y (h.preconnected x y)

theorem nParts_joinList_eq_one_of_connected {B : List (Gate n)} (h : (gateGraph B).Connected)
    (t : Setoid (Fin n)) : nParts (joinList B t) = 1 := by
  have : Nonempty (Fin n) := h.nonempty
  rw [joinList_eq_top_of_connected h t]
  exact numClasses_top

/-! ## Lemma 4 -/

private def Fexp (b : ℝ) (t : Setoid (Fin n)) : ℝ := (1 + b) ^ (nParts t - 1)

private theorem num_aux {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) {j1 d1 J d : ℕ} (h1 : j1 ≤ J)
    (h2 : j1 + d1 ≤ J + d) : x ^ j1 * y ^ d1 ≤ x ^ J * y ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have e1 : y ^ d1 ≤ y ^ (d + m) := pow_le_pow_right₀ hy (by omega)
  have e2 : y ^ m ≤ x ^ m := pow_le_pow_left₀ hy0 hxy m
  calc x ^ j1 * y ^ d1 ≤ x ^ j1 * (y ^ d * x ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
        calc y ^ d1 ≤ y ^ (d + m) := e1
          _ = y ^ d * y ^ m := pow_add _ _ _
          _ ≤ y ^ d * x ^ m := mul_le_mul_of_nonneg_left e2 (pow_nonneg hy0 _)
    _ = x ^ (j1 + m) * y ^ d := by rw [pow_add]; ring

private theorem y_bounds {th a : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (ha : 0 ≤ a) :
    1 ≤ 1 + a * th ∧ 1 + a * th ≤ 1 + a :=
  ⟨by nlinarith [mul_nonneg ha h0], by nlinarith [mul_nonneg ha (sub_nonneg.2 h1)]⟩

private theorem exp_aux {th a : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (ha : 0 ≤ a) (hn : 1 ≤ n)
    (B : List (Gate n)) :
    ∀ (p : Setoid (Fin n)) (j d : ℕ), nParts (joinList B p) = j + 1 → nParts p = j + 1 + d →
      advValue th (Fexp a) B p ≤ (1 + a) ^ j * (1 + a * th) ^ d := by
  obtain ⟨hy1, hyx⟩ := y_bounds h0 h1 ha
  have hx0 : 0 ≤ 1 + a := by linarith
  have h1' : 0 ≤ 1 - th := by linarith
  induction B with
  | nil =>
    intro p j d hJ hP
    have hJ' : nParts p = j + 1 := hJ
    have hd : d = 0 := by omega
    subst hd
    show (1 + a) ^ (nParts p - 1) ≤ _
    rw [hJ']
    simp
  | cons e B ih =>
    intro p j d hJ hP
    by_cases hr : p e.fst e.snd
    · rw [adv_cons_of_rel hr]
      rw [joinList_cons_of_rel hr] at hJ
      exact ih p j d hJ hP
    · rw [adv_cons_of_not_rel hr]
      simp only [joinPair_eq_pairS, moveTo_eq_moveS]
      rw [joinList_cons] at hJ
      have hm : nParts (p ⊔ pairS e.fst e.snd) + 1 = nParts p :=
        numClasses_sup_pairS_of_not_rel hr
      have hle := nParts_joinList_le B (p ⊔ pairS e.fst e.snd)
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hM := ih _ j d' hJ (by omega)
      have key : ∀ u v : Fin n, p ⊔ pairS u v = p ⊔ pairS e.fst e.snd →
          advValue th (Fexp a) B (moveS p u v) ≤ (1 + a) ^ (j + 1) * (1 + a * th) ^ d' := by
        intro u v hpm
        have hJ1 := joinList_move_le B p u v
        rw [hpm] at hJ1
        have hpos := nParts_pos hn (joinList B (moveS p u v))
        have hle1 := nParts_joinList_le B (moveS p u v)
        have hle2 : nParts (moveS p u v) ≤ nParts p := numClasses_moveS_le p u v
        obtain ⟨j1, hj1⟩ : ∃ j1, nParts (joinList B (moveS p u v)) = j1 + 1 := ⟨nParts (joinList B (moveS p u v)) - 1, by omega⟩
        obtain ⟨d1, hd1⟩ : ∃ d1, nParts (moveS p u v) = j1 + 1 + d1 :=
          ⟨nParts (moveS p u v) - (j1 + 1), by omega⟩
        exact (ih _ j1 d1 hj1 hd1).trans (num_aux hy1 hyx (by omega) (by omega))
      have hm1 := key e.fst e.snd rfl
      have hm2 := key e.snd e.fst (by rw [pairS_comm'])
      have e1 : (1 + a) ^ (j + 1) * (1 + a * th) ^ d' =
          (1 + a) ^ j * (1 + a * th) ^ d' * (1 + a) := by ring
      have e2 : (1 + a) ^ j * (1 + a * th) ^ (d' + 1) =
          (1 + a) ^ j * (1 + a * th) ^ d' * (1 + a * th) := by ring
      have hM0 : 0 ≤ (1 + a) ^ j * (1 + a * th) ^ d' :=
        mul_nonneg (pow_nonneg hx0 _) (pow_nonneg (by linarith) _)
      rw [e1] at hm1 hm2
      rw [e2]
      generalize (1 + a) ^ j * (1 + a * th) ^ d' = M at hM hm1 hm2 hM0 ⊢
      refine max_le ?_ ?_
      · exact hM.trans (le_mul_of_one_le_right hM0 hy1)
      · have hmax := max_le hm1 hm2
        linarith only [mul_le_mul_of_nonneg_left hM h1', mul_le_mul_of_nonneg_left hmax h0]

theorem expMoment : ExpMoment := by
  intro n q a B p hn hq ha
  have h0 := theta_nonneg' hq
  have h1 := theta_le_one' hq
  have hJ1 := nParts_pos hn (joinList B p)
  have hJp := nParts_joinList_le B p
  exact exp_aux h0 h1 ha hn B p (nParts (joinList B p) - 1)
    (nParts p - nParts (joinList B p)) (by omega) (by omega)

/-! ## Lemma C -/

private theorem lemmaC_aux {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (B : List (Gate n)) :
    ∀ p : Setoid (Fin n), advValue th excess B p ≤
      ((nParts (joinList B p) : ℝ) - 1) + th * ((nParts p : ℝ) - nParts (joinList B p)) := by
  have h1' : 0 ≤ 1 - th := by linarith
  induction B with
  | nil =>
    intro p
    show (nParts p : ℝ) - 1 ≤ ((nParts p : ℝ) - 1) + th * ((nParts p : ℝ) - nParts p)
    simp
  | cons e B ih =>
    intro p
    by_cases hr : p e.fst e.snd
    · rw [adv_cons_of_rel hr, joinList_cons_of_rel hr]
      exact ih p
    · rw [adv_cons_of_not_rel hr]
      simp only [joinPair_eq_pairS, moveTo_eq_moveS]
      rw [joinList_cons]
      have hm : nParts (p ⊔ pairS e.fst e.snd) + 1 = nParts p :=
        numClasses_sup_pairS_of_not_rel hr
      have hmR : (nParts (p ⊔ pairS e.fst e.snd) : ℝ) = (nParts p : ℝ) - 1 := by
        have : ((nParts (p ⊔ pairS e.fst e.snd) + 1 : ℕ) : ℝ) = (nParts p : ℝ) := by
          exact_mod_cast hm
        push_cast at this
        linarith
      have hA := ih (p ⊔ pairS e.fst e.snd)
      rw [hmR] at hA
      obtain ⟨J, hJdef⟩ : ∃ J, nParts (joinList B (p ⊔ pairS e.fst e.snd)) = J := ⟨_, rfl⟩
      rw [hJdef] at hA ⊢
      have key : ∀ u v : Fin n, p ⊔ pairS u v = p ⊔ pairS e.fst e.snd →
          advValue th excess B (moveS p u v) ≤
            ((J : ℝ) - 1) + th * (((nParts p : ℝ) - 1) - J) + 1 := by
        intro u v hpm
        have hJ1 := joinList_move_le B p u v
        rw [hpm, hJdef] at hJ1
        have hle2 : nParts (moveS p u v) ≤ nParts p := numClasses_moveS_le p u v
        have hIH := ih (moveS p u v)
        have c1 : (nParts (joinList B (moveS p u v)) : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast hJ1
        have c2 : (nParts (moveS p u v) : ℝ) ≤ (nParts p : ℝ) := by exact_mod_cast hle2
        have f1 := mul_le_mul_of_nonneg_left (show (nParts (joinList B (moveS p u v)) : ℝ) - 1 ≤ J by
          linarith) h1'
        have f2 := mul_le_mul_of_nonneg_left c2 h0
        linarith only [hIH, f1, f2]
      have hm1 := key e.fst e.snd rfl
      have hm2 := key e.snd e.fst (by rw [pairS_comm'])
      have hmax := max_le hm1 hm2
      refine max_le ?_ ?_
      · linarith only [hA, h0]
      · linarith only [mul_le_mul_of_nonneg_left hA h1', mul_le_mul_of_nonneg_left hmax h0]

theorem lemmaC : LemmaC := by
  intro n q B p hn hq
  exact lemmaC_aux (theta_nonneg' hq) (theta_le_one' hq) B p

/-! ## Windows -/

private theorem isWindow_drop {L : List (Gate n)} {m c d : ℕ} (hmc : m ≤ c) (h : IsWindow L c d) :
    IsWindow (L.drop m) (c - m) (d - m) := by
  obtain ⟨hcd, hd, hc⟩ := h
  refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
  have e : ((L.drop m).drop (c - m)).take (d - m + 1 - (c - m)) = (L.drop c).take (d + 1 - c) := by
    rw [List.drop_drop]
    have h1 : m + (c - m) = c := by omega
    have h2 : d - m + 1 - (c - m) = d + 1 - c := by omega
    rw [h1, h2]
  rw [e]
  exact hc

/-- Positional windows give a recursive decomposition: the window with the smallest start is split off. -/
theorem hasDisjointWindows_split {L : List (Gate n)} {K : ℕ} (h : HasDisjointWindows L (K + 1)) :
    ∃ G B R : List (Gate n), L = G ++ B ++ R ∧ (gateGraph B).Connected ∧ HasDisjointWindows R K := by
  obtain ⟨w, hw, hdis⟩ := h
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image univ (fun k => (w k).1) ⟨0, mem_univ _⟩
  obtain ⟨hab, hb, hconn⟩ := hw k0
  have hlt : ∀ k, k ≠ k0 → (w k0).2 < (w k).1 := by
    intro k hk
    by_contra hc
    exact Finset.disjoint_left.mp (hdis k0 k (Ne.symm hk))
      (mem_Icc.2 ⟨hk0 k (mem_univ _), not_lt.1 hc⟩) (mem_Icc.2 ⟨le_rfl, (hw k).1⟩)
  refine ⟨L.take (w k0).1, (L.drop (w k0).1).take ((w k0).2 + 1 - (w k0).1), L.drop ((w k0).2 + 1),
    ?_, hconn, ?_⟩
  · have h1 : L.drop ((w k0).2 + 1) = (L.drop (w k0).1).drop ((w k0).2 + 1 - (w k0).1) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [List.append_assoc, h1, List.take_append_drop, List.take_append_drop]
  · refine ⟨fun k => ((w (k0.succAbove k)).1 - ((w k0).2 + 1), (w (k0.succAbove k)).2 - ((w k0).2 + 1)),
      fun k => ?_, fun k l hkl => ?_⟩
    · exact isWindow_drop (hlt _ (Fin.succAbove_ne k0 k)) (hw _)
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hk := hlt _ (Fin.succAbove_ne k0 k)
      have hl := hlt _ (Fin.succAbove_ne k0 l)
      have hk' := (hw (k0.succAbove k)).1
      have hl' := (hw (k0.succAbove l)).1
      have hne : k0.succAbove k ≠ k0.succAbove l := fun e => hkl (Fin.succAbove_right_injective e)
      simp only [Finset.mem_Icc] at hx1 hx2
      obtain ⟨h1, h2⟩ := hx1
      obtain ⟨h3, h4⟩ := hx2
      exact Finset.disjoint_left.mp (hdis _ _ hne) (mem_Icc.2 ⟨by omega, by omega⟩ :
        x + ((w k0).2 + 1) ∈ Icc _ _) (mem_Icc.2 ⟨by omega, by omega⟩)

private def WinRec : ℕ → List (Gate n) → Prop
  | 0, _ => True
  | K + 1, L => ∃ G B R, L = G ++ B ++ R ∧ (gateGraph B).Connected ∧ WinRec K R

private theorem winRec_of_hasDisjointWindows :
    ∀ (K : ℕ) (L : List (Gate n)), HasDisjointWindows L K → WinRec K L
  | 0, _, _ => trivial
  | K + 1, L, h => by
    obtain ⟨G, B, R, hL, hc, hR⟩ := hasDisjointWindows_split h
    exact ⟨G, B, R, hL, hc, winRec_of_hasDisjointWindows K R hR⟩

private theorem seg_le {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (G : List (Gate n)) (p : Setoid (Fin n)) : advValue th (Fexp c) G p ≤ Fexp c p := by
  obtain ⟨hy1, hyx⟩ := y_bounds h0 h1 hc
  have hJ1 := nParts_pos hn (joinList G p)
  have hJp := nParts_joinList_le G p
  refine (exp_aux h0 h1 hc hn G p (nParts (joinList G p) - 1)
    (nParts p - nParts (joinList G p)) (by omega) (by omega)).trans ?_
  have := num_aux (x := 1 + c) hy1 hyx (j1 := nParts (joinList G p) - 1)
    (d1 := nParts p - nParts (joinList G p)) (J := nParts p - 1) (d := 0) (by omega) (by omega)
  refine this.trans (le_of_eq ?_)
  simp [Fexp]

private theorem win_seg {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hc : 0 ≤ c) (hn : 1 ≤ n)
    {B : List (Gate n)} {p : Setoid (Fin n)} (hB : joinList B p = ⊤) :
    advValue th (Fexp c) B p ≤ Fexp (c * th) p := by
  have hJ : nParts (joinList B p) = 0 + 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hB]
    exact numClasses_top
  have hP := nParts_pos hn p
  refine (exp_aux h0 h1 hc hn B p 0 (nParts p - 1) hJ (by omega)).trans (le_of_eq ?_)
  simp [Fexp]

private theorem win_step {th b c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hn : 1 ≤ n) (hc : 0 ≤ c)
    {B R : List (Gate n)} {p : Setoid (Fin n)} (hB : joinList B p = ⊤)
    (hR : ∀ t, advValue th (Fexp b) R t ≤ Fexp c t) :
    advValue th (Fexp b) (B ++ R) p ≤ Fexp (c * th) p := by
  rw [advValue_append]
  exact (advValue_mono h0 h1 hR B p).trans (win_seg h0 h1 hc hn hB)

private theorem chain {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hn : 1 ≤ n) :
    ∀ (K : ℕ) (L : List (Gate n)) (b : ℝ), 0 ≤ b → WinRec K L →
      ∀ t, advValue th (Fexp b) L t ≤ Fexp (b * th ^ K) t := by
  intro K
  induction K with
  | zero =>
    intro L b hb _ t
    simpa using seg_le h0 h1 hb hn L t
  | succ K ih =>
    intro L b hb hL t
    obtain ⟨G, B, R, rfl, hconn, hR⟩ := hL
    have hRK := ih R b hb hR
    have hc : 0 ≤ b * th ^ K := mul_nonneg hb (pow_nonneg h0 K)
    have hstep : ∀ s, advValue th (Fexp b) (B ++ R) s ≤ Fexp (b * th ^ (K + 1)) s := by
      intro s
      have := win_step h0 h1 hn hc (joinList_eq_top_of_connected hconn s) hRK
      rwa [show b * th ^ K * th = b * th ^ (K + 1) by ring] at this
    rw [List.append_assoc, advValue_append]
    refine (advValue_mono h0 h1 hstep G t).trans (seg_le h0 h1 ?_ hn G t)
    exact mul_nonneg hb (pow_nonneg h0 _)

theorem windowMomentFrom : WindowMomentFrom := by
  intro n q a L K p hn hq ha hw
  exact chain (theta_nonneg' hq) (theta_le_one' hq) hn K L a ha
    (winRec_of_hasDisjointWindows K L hw) p

/-! ## First gate from singletons -/

private theorem first_gate (th : ℝ) (f : Setoid (Fin n) → ℝ) (e : Gate n) (L : List (Gate n)) :
    advValue th f (e :: L) ⊥ = advValue th f L (⊥ ⊔ pairS e.fst e.snd) := by
  have hr : ¬ (⊥ : Setoid (Fin n)) e.fst e.snd := by
    intro h
    exact e.ne h
  rw [adv_cons_of_not_rel hr]
  simp only [joinPair_eq_pairS, moveTo_eq_moveS, moveS_bot']
  rw [pairS_comm' e.snd e.fst, max_self]
  have : (1 - th) * advValue th f L (⊥ ⊔ pairS e.fst e.snd) +
      th * advValue th f L (⊥ ⊔ pairS e.fst e.snd) = advValue th f L (⊥ ⊔ pairS e.fst e.snd) := by
    ring
  rw [this, max_self]

private theorem nParts_first (e : Gate n) :
    nParts ((⊥ : Setoid (Fin n)) ⊔ pairS e.fst e.snd) + 1 = n := by
  have hr : ¬ (⊥ : Setoid (Fin n)) e.fst e.snd := fun h => e.ne h
  have := numClasses_sup_pairS_of_not_rel hr
  rw [numClasses_bot, Fintype.card_fin] at this
  exact this

theorem windowMoment : WindowMoment := by
  intro n q a L K hn hq ha hK hw
  have h0 := theta_nonneg' hq
  have h1 := theta_le_one' hq
  have hn1 : 1 ≤ n := by omega
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨G, B, R, rfl, hconn, hR⟩ := winRec_of_hasDisjointWindows (K' + 1) L hw
  have hRK := chain h0 h1 hn1 K' R a ha hR
  have hfin : ∀ e : Gate n, nParts ((⊥ : Setoid (Fin n)) ⊔ pairS e.fst e.snd) - 1 = n - 2 :=
    fun e => by have := nParts_first e; omega
  cases G with
  | cons e G' =>
    have hL : (e :: G') ++ B ++ R = e :: (G' ++ B ++ R) := rfl
    rw [hL, first_gate]
    have := chain h0 h1 hn1 (K' + 1) (G' ++ B ++ R) a ha ⟨G', B, R, rfl, hconn, hR⟩
      (⊥ ⊔ pairS e.fst e.snd)
    refine this.trans (le_of_eq ?_)
    change (1 + a * theta q ^ (K' + 1)) ^ (nParts ((⊥ : Setoid (Fin n)) ⊔ pairS e.fst e.snd) - 1) = _
    rw [hfin e]
  | nil =>
    cases B with
    | nil =>
      exfalso
      have h' : (⊥ : Setoid (Fin n)) = ⊤ := joinList_eq_top_of_connected hconn ⊥
      have hrel : (⊥ : Setoid (Fin n)) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [h']
        trivial
      have := Fin.mk.inj (show (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ from hrel)
      omega
    | cons e B' =>
      have hL : ([] ++ (e :: B') ++ R) = e :: (B' ++ R) := rfl
      rw [hL, first_gate]
      have hB' : joinList B' (⊥ ⊔ pairS e.fst e.snd) = ⊤ := by
        have := joinList_eq_top_of_connected hconn (⊥ : Setoid (Fin n))
        rwa [joinList_cons] at this
      have hc : 0 ≤ a * theta q ^ K' := mul_nonneg ha (pow_nonneg h0 _)
      have := win_step h0 h1 hn1 hc hB' hRK
      refine this.trans (le_of_eq ?_)
      change (1 + a * theta q ^ K' * theta q) ^
        (nParts ((⊥ : Setoid (Fin n)) ⊔ pairS e.fst e.snd) - 1) = _
      rw [hfin e, show a * theta q ^ K' * theta q = a * theta q ^ (K' + 1) by ring]

/-! ## Fixed directions are one adversary strategy -/

private theorem fix_le_adv_aux {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (W : List (Gate n)) :
    ∀ (D : List (Fin n × Fin n)) (p : Setoid (Fin n)), IsOrientation W D →
      fixValue th D p ≤ advValue th excess W p := by
  have h1' : 0 ≤ 1 - th := by linarith
  induction W with
  | nil =>
    intro D p hD
    cases hD
    exact le_rfl
  | cons e W ih =>
    intro D p hD
    cases hD with
    | cons hd hD' =>
      rename_i d D'
      by_cases hr : p e.fst e.snd
      · rw [adv_cons_of_rel hr]
        have hd' : p d.1 d.2 := by
          rcases hd with rfl | rfl
          · exact hr
          · exact Setoid.symm' _ hr
        rw [fixValue, joinPair_eq_pairS, moveTo_eq_moveS, sup_pairS_eq_self hd', moveS_eq_self hd']
        have := ih D' p hD'
        nlinarith only [this]
      · rw [adv_cons_of_not_rel hr]
        simp only [joinPair_eq_pairS, moveTo_eq_moveS]
        have hA := ih D' (p ⊔ pairS e.fst e.snd)
        rw [fixValue]
        simp only [joinPair_eq_pairS, moveTo_eq_moveS]
        rcases hd with rfl | rfl
        · have a1 := hA hD'
          have a2 := ih D' (moveS p e.fst e.snd) hD'
          refine le_max_of_le_right ?_
          have a3 : advValue th excess W (moveS p e.fst e.snd) ≤
              max (advValue th excess W (moveS p e.fst e.snd))
                (advValue th excess W (moveS p e.snd e.fst)) := le_max_left _ _
          linarith only [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left (a2.trans a3) h0]
        · have a1 := hA hD'
          rw [pairS_comm' e.snd e.fst] at *
          have a2 := ih D' (moveS p e.snd e.fst) hD'
          refine le_max_of_le_right ?_
          have a3 : advValue th excess W (moveS p e.snd e.fst) ≤
              max (advValue th excess W (moveS p e.fst e.snd))
                (advValue th excess W (moveS p e.snd e.fst)) := le_max_right _ _
          linarith only [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left (a2.trans a3) h0]

theorem fixLeAdv : FixLeAdv := by
  intro n q W D p hq hD
  exact fix_le_adv_aux (theta_nonneg' hq) (theta_le_one' hq) W D p hD

end BlockEquilibration
