import Misc.Designs.StrongDesign.Theorem4Graph
import Misc.Designs.StrongDesign.DepthStatement

/-!
# Theorem 4: drift, accounting and contraction of the deficit

Lemmas 5.2 to 5.5 of `Designs/TwoCopies/note/depth_proofs.md`, Section 5.

The supermartingale of Lemma 5.3 and the pathwise accounting of Lemma 5.4 are proved together as one induction over the
gate list (`ex_accounting`): if `M` is a family of pairwise disjoint conflicts at `V` occurring in `B`, and a
gate of `B` meeting `M_i` pays at least `u_i`, then `E D(run B V) ≤ D(V) - (γ/2) ∑ u_i`. Each gate that is a conflict
discharges the (at most two) members it meets, and the others stay conflicts.

## Main results (namespace `StrongDesign.Thm4`)

* `drift_conflict` (Lemma 5.2): at a conflict `e`, `E D_o(step) ≤ D_o - γ min(w_x, w_y)`.
* `ex_accounting` (Lemmas 5.3 and 5.4, abstract form).
* `contraction` (Lemma 5.5): for `o ∈ V` and a `G`-window `B`, `E D_o(run B V) ≤ (1 - ρ) D_o(V)`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm4

open StrongDesign.Coins

variable {n : ℕ}

/-! ## Constants -/

/-- `γ = (q² - lam)/(q² + 1)`. -/
def gam (q : ℕ) (lam : ℝ) : ℝ := ((q : ℝ) ^ 2 - lam) / ((q : ℝ) ^ 2 + 1)

/-- `κ = (1 - mu)/Δ`. -/
def kap (Δ : ℕ) (lam : ℝ) : ℝ := (1 - mu Δ lam) / Δ

/-- `ρ = γ κ / (2 lam)`. -/
def rho (q Δ : ℕ) (lam : ℝ) : ℝ := gam q lam * kap Δ lam / (2 * lam)

/-! ## The accounting lemma -/

/-- The two sites of a gate. -/
def ends (e : Edge n) : Finset (Fin n) := {e.1.1, e.1.2}

theorem mem_ends {e : Edge n} {x : Fin n} : x ∈ ends e ↔ x = e.1.1 ∨ x = e.1.2 := by
  simp [ends]

theorem ends_nonempty (e : Edge n) : (ends e).Nonempty := ⟨e.1.1, by simp [ends]⟩

theorem not_disjoint_self (e : Edge n) : ¬ Disjoint (ends e) (ends e) := by
  rw [disjoint_self]
  exact (ends_nonempty e).ne_empty

/-- A conflict at `V` remains a conflict at any set that agrees with `V` on the gate. -/
theorem isConflict_step_of_disjoint {V : Finset (Fin n)} {e e₀ : Edge n} (β : Bool)
    (hd : Disjoint (ends e) (ends e₀)) (hc : IsConflict V e) : IsConflict (step V e₀ β) e := by
  have h1 : e.1.1 ∈ step V e₀ β ↔ e.1.1 ∈ V := by
    refine mem_step_iff β (Or.inr ⟨?_, ?_⟩)
    · intro h; exact Finset.disjoint_left.1 hd (mem_ends.2 (Or.inl rfl)) (mem_ends.2 (Or.inl h))
    · intro h; exact Finset.disjoint_left.1 hd (mem_ends.2 (Or.inl rfl)) (mem_ends.2 (Or.inr h))
  have h2 : e.1.2 ∈ step V e₀ β ↔ e.1.2 ∈ V := by
    refine mem_step_iff β (Or.inr ⟨?_, ?_⟩)
    · intro h; exact Finset.disjoint_left.1 hd (mem_ends.2 (Or.inr rfl)) (mem_ends.2 (Or.inl h))
    · intro h; exact Finset.disjoint_left.1 hd (mem_ends.2 (Or.inr rfl)) (mem_ends.2 (Or.inr h))
  unfold IsConflict at hc ⊢
  rw [h1, h2]; exact hc

theorem card_meet_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (gt : ι → Edge n) (e₀ : Edge n)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ends (gt i)) (ends (gt j))) :
    (I.filter fun i => ¬ Disjoint (ends (gt i)) (ends e₀)).card ≤ 2 := by
  classical
  have hsub : (I.filter fun i => ¬ Disjoint (ends (gt i)) (ends e₀)) ⊆
      I.filter (fun i => e₀.1.1 ∈ ends (gt i)) ∪ I.filter (fun i => e₀.1.2 ∈ ends (gt i)) := by
    intro i hi
    rw [mem_filter, Finset.not_disjoint_iff] at hi
    obtain ⟨hiI, z, hz1, hz2⟩ := hi
    rw [mem_ends] at hz2
    rw [mem_union, mem_filter, mem_filter]
    rcases hz2 with rfl | rfl
    · exact Or.inl ⟨hiI, hz1⟩
    · exact Or.inr ⟨hiI, hz1⟩
  have hone : ∀ z : Fin n, (I.filter fun i => z ∈ ends (gt i)).card ≤ 1 := by
    intro z
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj a ha.1 b hb.1 hne) ha.2 hb.2
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hone _) (hone _)

/-- Lemmas 5.3 and 5.4 together. -/
theorem ex_accounting {q : ℕ} {D : Finset (Fin n) → ℝ} {fw : Edge n → ℝ} {γ : ℝ}
    (hfw : ∀ e, 0 ≤ fw e) (hγ : 0 ≤ γ) {ι : Type*} [DecidableEq ι] :
    ∀ (B : List (Edge n)),
      (∀ V (e : Edge n), e ∈ B → IsConflict V e →
        coefP q * D (step V e true) + (1 - coefP q) * D (step V e false) ≤ D V - γ * fw e) →
      ∀ (V : Finset (Fin n)) (I : Finset ι) (gt : ι → Edge n) (u : ι → ℝ),
        (∀ i ∈ I, gt i ∈ B) → (∀ i ∈ I, IsConflict V (gt i)) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ends (gt i)) (ends (gt j))) →
        (∀ i ∈ I, ∀ e' ∈ B, ¬ Disjoint (ends (gt i)) (ends e') → u i ≤ fw e') →
        ex q B V D ≤ D V - γ / 2 * ∑ i ∈ I, u i := by
  intro B
  induction B with
  | nil =>
    intro _ V I gt u hocc _ _ _
    have : I = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi; simpa using hocc i hi
    simp [this]
  | cons e₀ B ih =>
    intro hdrift V I gt u hocc hconf hdisj hmeet
    have hdrift' : ∀ V (e : Edge n), e ∈ B → IsConflict V e →
        coefP q * D (step V e true) + (1 - coefP q) * D (step V e false) ≤ D V - γ * fw e :=
      fun V e he => hdrift V e (List.mem_cons_of_mem _ he)
    by_cases hc : IsConflict V e₀
    · set I' := I.filter (fun i => Disjoint (ends (gt i)) (ends e₀)) with hI'
      have hI'sub : ∀ i ∈ I', i ∈ I ∧ Disjoint (ends (gt i)) (ends e₀) := fun i hi => mem_filter.1 hi
      have hnot : ∀ i ∈ I', gt i ≠ e₀ := by
        intro i hi h
        have := (hI'sub i hi).2
        rw [h] at this
        exact not_disjoint_self e₀ this
      have key : ∀ β : Bool, ex q B (step V e₀ β) D ≤ D (step V e₀ β) - γ / 2 * ∑ i ∈ I', u i := by
        intro β
        refine ih hdrift' (step V e₀ β) I' gt u ?_ ?_ ?_ ?_
        · intro i hi
          have := hocc i (hI'sub i hi).1
          rcases List.mem_cons.1 this with h | h
          · exact absurd h (hnot i hi)
          · exact h
        · intro i hi
          exact isConflict_step_of_disjoint β (hI'sub i hi).2 (hconf i (hI'sub i hi).1)
        · intro i hi j hj hij
          exact hdisj i (hI'sub i hi).1 j (hI'sub j hj).1 hij
        · intro i hi e' he' hm
          exact hmeet i (hI'sub i hi).1 e' (List.mem_cons_of_mem _ he') hm
      have hsplit := sum_filter_add_sum_filter_not I (fun i => Disjoint (ends (gt i)) (ends e₀)) u
      have hrest : ∑ i ∈ I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀)), u i ≤ 2 * fw e₀ := by
        have h1 : ∀ i ∈ I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀)), u i ≤ fw e₀ := by
          intro i hi
          rw [mem_filter] at hi
          exact hmeet i hi.1 e₀ (List.mem_cons_self) hi.2
        calc _ ≤ ∑ _i ∈ I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀)), fw e₀ := sum_le_sum h1
          _ = ((I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀))).card : ℝ) * fw e₀ := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 * fw e₀ := by
              refine mul_le_mul_of_nonneg_right ?_ (hfw e₀)
              exact_mod_cast card_meet_le I gt e₀ hdisj
      rw [ex_cons]
      have hd := hdrift V e₀ List.mem_cons_self hc
      have hp0 := coefP_nonneg q
      have hp1 := one_sub_coefP_nonneg q
      have h1 := mul_le_mul_of_nonneg_left (key true) hp0
      have h2 := mul_le_mul_of_nonneg_left (key false) hp1
      have h3 : γ / 2 * ∑ i ∈ I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀)), u i ≤ γ * fw e₀ := by
        nlinarith
      have h4 : ∑ i ∈ I, u i = ∑ i ∈ I', u i + ∑ i ∈ I.filter (fun i => ¬ Disjoint (ends (gt i)) (ends e₀)), u i :=
        hsplit.symm
      rw [h4]
      nlinarith
    · rw [ex_cons, step_of_not_conflict hc, step_of_not_conflict hc]
      have hne : ∀ i ∈ I, gt i ≠ e₀ := by
        intro i hi h
        exact hc (h ▸ hconf i hi)
      have := ih hdrift' V I gt u
        (fun i hi => by
          rcases List.mem_cons.1 (hocc i hi) with h | h
          · exact absurd h (hne i hi)
          · exact h)
        hconf hdisj (fun i hi e' he' hm => hmeet i hi e' (List.mem_cons_of_mem _ he') hm)
      calc _ = ex q B V D := by ring
        _ ≤ _ := this

/-! ## Lemma 5.2: drift of the deficit at one gate -/

theorem defic_insert {lam : ℝ} {G : SimpleGraph (Fin n)} {o b : Fin n} {V : Finset (Fin n)}
    (hb : b ∉ V) : defic lam G o (insert b V) = defic lam G o V - wgt lam G o b := by
  unfold defic
  rw [compl_insert, sum_erase_eq_sub (mem_compl.2 hb)]

theorem defic_erase {lam : ℝ} {G : SimpleGraph (Fin n)} {o a : Fin n} {V : Finset (Fin n)}
    (ha : a ∈ V) : defic lam G o (V.erase a) = defic lam G o V + wgt lam G o a := by
  unfold defic
  rw [compl_erase, sum_insert (by simpa using ha)]
  ring

/-- A conflict has one endpoint in `V` (`a`) and one outside (`b`). -/
theorem conflict_cases {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    ∃ a b, a ∈ V ∧ b ∉ V ∧ ((a = e.1.1 ∧ b = e.1.2) ∨ (a = e.1.2 ∧ b = e.1.1)) ∧
      step V e true = insert b V ∧ step V e false = V.erase a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨e.1.1, e.1.2, h1, h2, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [step_true (Or.inl ⟨h1, h2⟩), Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
    · rw [step_false (Or.inl ⟨h1, h2⟩), Finset.erase_right_comm,
        Finset.erase_eq_of_notMem h2]
  · refine ⟨e.1.2, e.1.1, h2, h1, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [step_true (Or.inr ⟨h1, h2⟩), Finset.insert_eq_of_mem (a := e.1.2) h2]
    · rw [step_false (Or.inr ⟨h1, h2⟩), Finset.erase_eq_of_notMem h1]

theorem drift_alg {Q lam wa wb : ℝ} (hQ : 0 < Q) (hl1 : 1 ≤ lam) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (h1 : wa ≤ lam * wb) (h2 : wb ≤ lam * wa) :
    Q / (Q + 1) * (-wb) + (1 - Q / (Q + 1)) * wa ≤ -((Q - lam) / (Q + 1) * min wa wb) := by
  have hQ1 : 0 < Q + 1 := by linarith
  have e1 : Q / (Q + 1) * (-wb) + (1 - Q / (Q + 1)) * wa = (wa - Q * wb) / (Q + 1) := by
    field_simp; ring
  have e2 : -((Q - lam) / (Q + 1) * min wa wb) = -((Q - lam) * min wa wb) / (Q + 1) := by
    field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ hQ1.le
  rcases le_total wa wb with h | h
  · rw [min_eq_left h]
    have k1 := mul_nonneg (sub_nonneg.2 hl1) hwa
    have k2 := mul_nonneg hQ.le (sub_nonneg.2 h)
    nlinarith [k1, k2]
  · rw [min_eq_right h]
    have k1 := mul_nonneg (sub_nonneg.2 hl1) hwb
    have k2 := mul_nonneg hQ.le hwb
    nlinarith [k1, k2, mul_nonneg (sub_nonneg.2 h) hwb]

/-- Weight of the cheaper endpoint of a gate. -/
def fwt (lam : ℝ) (G : SimpleGraph (Fin n)) (o : Fin n) (e : Edge n) : ℝ :=
  min (wgt lam G o e.1.1) (wgt lam G o e.1.2)

theorem fwt_nonneg {lam : ℝ} (hl : 0 < lam) {G : SimpleGraph (Fin n)} (o : Fin n) (e : Edge n) :
    0 ≤ fwt lam G o e :=
  le_min (wgt_pos hl o _).le (wgt_pos hl o _).le

/-- Lemma 5.2. -/
theorem drift_conflict {G : SimpleGraph (Fin n)} (hG : G.Connected) {q : ℕ} {lam : ℝ} (hl : 1 < lam)
    (hq : 2 ≤ q) {o : Fin n} {V : Finset (Fin n)} {e : Edge n}
    (hadj : G.Adj e.1.1 e.1.2) (hc : IsConflict V e) :
    coefP q * defic lam G o (step V e true) + (1 - coefP q) * defic lam G o (step V e false) ≤
      defic lam G o V - gam q lam * fwt lam G o e := by
  have hlpos : 0 < lam := by linarith
  obtain ⟨a, b, ha, hb, hab, ht, hf⟩ := conflict_cases hc
  rw [ht, hf, defic_insert hb, defic_erase ha]
  have hQ : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  have h1 : wgt lam G o a ≤ lam * wgt lam G o b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wgt_adj hG hl hadj
    · exact wgt_adj hG hl hadj.symm
  have h2 : wgt lam G o b ≤ lam * wgt lam G o a := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wgt_adj hG hl hadj.symm
    · exact wgt_adj hG hl hadj
  have hfw : fwt lam G o e = min (wgt lam G o a) (wgt lam G o b) := by
    unfold fwt
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact min_comm _ _
  have halg := drift_alg hQ hl.le (wgt_pos hlpos (G := G) o a).le (wgt_pos hlpos (G := G) o b).le h1 h2
  have hp : coefP q = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := rfl
  rw [hfw]; unfold gam
  rw [hp]
  nlinarith [halg]

/-! ## Lemma 5.5: contraction -/

theorem ends_eq_of_edgeSym {g : Edge n} {x y : Fin n} (h : edgeSym g = s(x, y)) :
    ends g = {x, y} := by
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [ends, h1, h2]
  · simp [ends, h1, h2, Finset.pair_comm]

theorem exists_gate {mult : ℕ} {G : SimpleGraph (Fin n)} {B : List (Edge n)}
    (hB : IsGWindow G mult B) {x y : Fin n} (h : G.Adj x y) :
    ∃ g ∈ B, edgeSym g = s(x, y) := by
  have := (hB.2 x y h).1
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos (lt_of_lt_of_le Nat.zero_lt_one this)
  rw [List.mem_filter] at hg
  exact ⟨g, hg.1, by simpa using hg.2⟩

theorem contraction {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {q Δ mult : ℕ}
    (hq : 2 ≤ q) (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) {lam : ℝ} (hl : 1 < lam)
    (hμ : (Δ : ℝ) - 1 < lam) (hlQ : lam ≤ (q : ℝ) ^ 2) {B : List (Edge n)} (hB : IsGWindow G mult B)
    {o : Fin n} {V : Finset (Fin n)} (ho : o ∈ V) :
    ex q B V (defic lam G o) ≤ (1 - rho q Δ lam) * defic lam G o V := by
  have hlpos : 0 < lam := by linarith
  obtain ⟨Mt, hMt, hinj, hsum⟩ := exists_matching hG hdeg hΔ hl hμ ho
  have hgate : ∀ x : Mt, ∃ g ∈ B, edgeSym g = s(x.1, par G o x.1) := by
    intro x
    exact exists_gate hB (par_spec hG (fun h => (hMt x.1 x.2).1 (by rw [h]; exact ho))).1.symm
  choose gt hgtB hgtS using hgate
  have hends : ∀ x : Mt, ends (gt x) = {x.1, par G o x.1} := fun x => ends_eq_of_edgeSym (hgtS x)
  have hgam : 0 ≤ gam q lam := by
    unfold gam
    exact div_nonneg (by linarith) (by positivity)
  have hdrift : ∀ V' (e : Edge n), e ∈ B → IsConflict V' e →
      coefP q * defic lam G o (step V' e true) + (1 - coefP q) * defic lam G o (step V' e false) ≤
        defic lam G o V' - gam q lam * fwt lam G o e :=
    fun V' e he hc => drift_conflict hG hl hq (hB.1 e he) hc
  have hacc := ex_accounting (q := q) (D := defic lam G o) (fw := fwt lam G o) (γ := gam q lam)
    (fun e => fwt_nonneg hlpos o e) hgam B hdrift V (Finset.univ : Finset Mt) gt
    (fun x => wgt lam G o x.1 / lam) (fun x _ => hgtB x) ?_ ?_ ?_
  · rw [sum_coe_sort Mt (fun x => wgt lam G o x / lam), ← sum_div] at hacc
    have hk : kap Δ lam * defic lam G o V ≤ ∑ x ∈ Mt, wgt lam G o x := hsum
    have hcalc : gam q lam / 2 * ((∑ x ∈ Mt, wgt lam G o x) / lam) ≥
        rho q Δ lam * defic lam G o V := by
      unfold rho
      have : gam q lam / 2 * ((∑ x ∈ Mt, wgt lam G o x) / lam) =
          gam q lam / (2 * lam) * ∑ x ∈ Mt, wgt lam G o x := by field_simp
      rw [this]
      have h2 : 0 ≤ gam q lam / (2 * lam) := by positivity
      calc gam q lam * kap Δ lam / (2 * lam) * defic lam G o V
          = gam q lam / (2 * lam) * (kap Δ lam * defic lam G o V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk h2
    linarith
  · -- conflicts
    intro x _
    have hx := hMt x.1 x.2
    have hge : edgeSym (gt x) = s(x.1, par G o x.1) := hgtS x
    unfold edgeSym at hge
    rcases Sym2.eq_iff.1 hge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [h1, h2]; exact ⟨hx.1, hx.2⟩
    · left; rw [h1, h2]; exact ⟨hx.2, hx.1⟩
  · -- disjointness
    intro x _ y _ hxy
    rw [hends x, hends y]
    have hx := hMt x.1 x.2
    have hy := hMt y.1 y.2
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hpp : par G o x.1 ≠ par G o y.1 := fun h => hxy' (hinj x.2 y.2 h)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · exact hxy' (h1.symm.trans h2)
    · have : x.1 = par G o y.1 := h1.symm.trans h2
      exact hx.1 (this ▸ hy.2)
    · have : par G o x.1 = y.1 := h1.symm.trans h2
      exact hy.1 (this ▸ hx.2)
    · exact hpp (h1.symm.trans h2)
  · intro x _ e' he' hm
    rw [hends x] at hm
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 hm
    have hadj := hB.1 e' he'
    have hxo : x.1 ≠ o := fun h => (hMt x.1 x.2).1 (by rw [h]; exact ho)
    have hxw := wgt_pos hlpos (G := G) o x.1
    have hwz : wgt lam G o x.1 ≤ wgt lam G o z := by
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact le_refl _
      · rw [wgt_par hG hl hxo]
        exact le_mul_of_one_le_left hxw.le hl.le
    have key : ∀ p, (p = z ∨ G.Adj z p) → wgt lam G o x.1 / lam ≤ wgt lam G o p := by
      intro p hp
      rcases hp with rfl | hp
      · exact (div_le_self hxw.le hl.le).trans hwz
      · rw [div_le_iff₀ hlpos]
        have := wgt_adj hG hl (o := o) hp
        nlinarith
    rw [mem_ends] at hz2
    unfold fwt
    rcases hz2 with h | h
    · exact le_min (key _ (Or.inl h.symm)) (key _ (Or.inr (h ▸ hadj)))
    · exact le_min (key _ (Or.inr (h ▸ hadj.symm))) (key _ (Or.inl h.symm))

end StrongDesign.Thm4
