import Designs.Strong.Additive.SecondMoments.Sweeps.DiamMass
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamStatement
import Designs.TwoCopies.VoterReduction.Coins

/-!
# One two-sweep block of the biased voter model

`B₀` fires every edge of `G` once, in `χ` layers. Over `B₀ ++ B₀` the weighted mass of zeros of the walk tree rooted
at `o` (`DiamMass.lean`) contracts in expectation by a factor that depends only on `q`, `Δ`, `χ`.

## Main results

* `ex_protect`: keeping the values of a set of sites through a gate list costs one coin per gate that meets the set.
* `bran_le_cost`: a disagreement under a parent with several children has, before the edge fires again, a proportional
  expected weight of disagreements with a favourable sign on neighbouring edges.
* `block_contract`: `E[Z after B₀ ++ B₀] ≤ ρ Z` whenever the ones have mass at least `β`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-! ## Expected running cost of a gate list -/

/-- Expected sum of `f (set before the gate) gate` over the gates of the list. -/
def cost (q : ℕ) (f : Finset (Fin n) → Edge n → ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: B, V => f V e + (coefP q * cost q f B (step V e true) + (1 - coefP q) * cost q f B (step V e false))

theorem avg_le_avg {x y x' y' : ℝ} (h : x ≤ x') (h' : y ≤ y') :
    coefP q * x + (1 - coefP q) * y ≤ coefP q * x' + (1 - coefP q) * y' :=
  add_le_add (mul_le_mul_of_nonneg_left h (coefP_nonneg q))
    (mul_le_mul_of_nonneg_left h' (one_sub_coefP_nonneg q))

theorem cost_mono {f g : Finset (Fin n) → Edge n → ℝ} {B : List (Edge n)} (h : ∀ V, ∀ e ∈ B, f V e ≤ g V e)
    (V : Finset (Fin n)) : cost q f B V ≤ cost q g B V := by
  induction B generalizing V with
  | nil => exact le_rfl
  | cons e B ih =>
    have h' : ∀ V, ∀ e' ∈ B, f V e' ≤ g V e' := fun V e' he' => h V e' (List.mem_cons_of_mem _ he')
    exact add_le_add (h V e List.mem_cons_self) (avg_le_avg (ih h' _) (ih h' _))

theorem cost_add (f g : Finset (Fin n) → Edge n → ℝ) (B : List (Edge n)) (V : Finset (Fin n)) :
    cost q (fun D e => f D e + g D e) B V = cost q f B V + cost q g B V := by
  induction B generalizing V with
  | nil => simp [cost]
  | cons e B ih => simp only [cost, ih]; ring

theorem cost_smul (c : ℝ) (f : Finset (Fin n) → Edge n → ℝ) (B : List (Edge n)) (V : Finset (Fin n)) :
    cost q (fun D e => c * f D e) B V = c * cost q f B V := by
  induction B generalizing V with
  | nil => simp [cost]
  | cons e B ih => simp only [cost, ih]; ring

theorem cost_nonneg {f : Finset (Fin n) → Edge n → ℝ} (h : ∀ V e, 0 ≤ f V e) (B : List (Edge n))
    (V : Finset (Fin n)) : 0 ≤ cost q f B V := by
  induction B generalizing V with
  | nil => exact le_rfl
  | cons e B ih =>
    exact add_nonneg (h _ _) (add_nonneg (mul_nonneg (coefP_nonneg q) (ih _))
      (mul_nonneg (one_sub_coefP_nonneg q) (ih _)))

theorem cost_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin n) → Edge n → ℝ) (B : List (Edge n))
    (V : Finset (Fin n)) : cost q (fun D e => ∑ i ∈ s, f i D e) B V = ∑ i ∈ s, cost q (f i) B V := by
  induction B generalizing V with
  | nil => simp [cost]
  | cons e B ih => simp only [cost, ih, mul_sum, sum_add_distrib]

theorem cost_append (f : Finset (Fin n) → Edge n → ℝ) (B B' : List (Edge n)) (V : Finset (Fin n)) :
    cost q f (B ++ B') V = cost q f B V + ex q B V (cost q f B') := by
  induction B generalizing V with
  | nil => simp [cost]
  | cons e B ih => simp only [List.cons_append, cost, ih, ex_cons]; ring

theorem cost_eq_sum (f : Finset (Fin n) → Edge n → ℝ) (B : List (Edge n)) (V : Finset (Fin n)) :
    cost q f B V = ∑ k : Fin B.length, ex q (B.take k) V (fun D => f D B[k]) := by
  induction B generalizing V with
  | nil => simp [cost]
  | cons e B ih =>
    change _ = ∑ k : Fin (B.length + 1), ex q ((e :: B).take k) V (fun D => f D (e :: B)[k])
    rw [Fin.sum_univ_succ]
    simp only [cost, ih, mul_sum, ← sum_add_distrib]
    congr 1

/-! ## Keeping the values of a set of sites -/

/-- The number of gates of `l` with an end in `T`. -/
def meets (T : Finset (Fin n)) (l : List (Edge n)) : ℕ :=
  (l.filter fun h => decide (h.1.1 ∈ T ∨ h.1.2 ∈ T)).length

theorem one_sub_le_coefP (hq : 2 ≤ q) : 1 - coefP q ≤ coefP q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : 1 / 2 ≤ coefP q := by
    unfold coefP
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  linarith

/-- A lower bound on `ex` through one of the two outputs of the first gate. -/
theorem weight_le_ex_cons (hq : 2 ≤ q) (e : Edge n) (l : List (Edge n)) (V : Finset (Fin n))
    {F : Finset (Fin n) → ℝ} (hF : ∀ D, 0 ≤ F D) (β : Bool) :
    (1 - coefP q) * ex q l (step V e β) F ≤ ex q (e :: l) V F := by
  have h1 := ex_nonneg q l (step V e true) hF
  have h2 := ex_nonneg q l (step V e false) hF
  have h3 := one_sub_coefP_nonneg q
  have h4 := one_sub_le_coefP hq
  rw [ex_cons]
  cases β
  · have := mul_nonneg (coefP_nonneg q) h1
    linarith
  · have := mul_le_mul_of_nonneg_right h4 h1
    have := mul_nonneg h3 h2
    linarith

/-- **Protected sites.** If no gate of `l` has both ends in `T` with different values, then with probability at least
`(1 − p) ^ (number of gates meeting T)` all sites of `T` keep their values. -/
theorem ex_protect (hq : 2 ≤ q) (T : Finset (Fin n)) (l : List (Edge n)) (V : Finset (Fin n))
    {F : Finset (Fin n) → ℝ} {c : ℝ} (hF : ∀ D, 0 ≤ F D)
    (hl : ∀ h ∈ l, h.1.1 ∈ T → h.1.2 ∈ T → (h.1.1 ∈ V ↔ h.1.2 ∈ V))
    (hgood : ∀ D, (∀ x ∈ T, x ∈ D ↔ x ∈ V) → c ≤ F D) : (1 - coefP q) ^ meets T l * c ≤ ex q l V F := by
  have hr := one_sub_coefP_nonneg q
  induction l generalizing V with
  | nil => simpa [meets] using hgood V fun _ _ => Iff.rfl
  | cons e l ih =>
    have next : ∀ β, (∀ x ∈ T, x ∈ step V e β ↔ x ∈ V) →
        (1 - coefP q) ^ meets T l * c ≤ ex q l (step V e β) F := by
      intro β hβ
      refine ih _ (fun h hh h1 h2 => ?_) (fun D hD => hgood D fun x hx => (hD x hx).trans (hβ x hx))
      rw [hβ _ h1, hβ _ h2]
      exact hl h (List.mem_cons_of_mem _ hh) h1 h2
    by_cases he : e.1.1 ∈ T ∨ e.1.2 ∈ T
    · have hβ : ∃ β, ∀ x ∈ T, x ∈ step V e β ↔ x ∈ V := by
        by_cases hcf : IsConflict V e
        · have key : ∀ w ∈ T, (w = e.1.1 ∨ w = e.1.2) → ∃ β, ∀ x ∈ T, x ∈ step V e β ↔ x ∈ V := by
            intro w hw hwe
            refine ⟨decide (w ∈ V), fun x hx => ?_⟩
            by_cases hxe : x = e.1.1 ∨ x = e.1.2
            · have hxw : x = w := by
                by_contra hne
                have hboth : e.1.1 ∈ T ∧ e.1.2 ∈ T := by
                  rcases hxe with rfl | rfl <;> rcases hwe with rfl | rfl <;>
                    first
                    | exact absurd rfl hne
                    | exact ⟨hx, hw⟩
                    | exact ⟨hw, hx⟩
                have := hl e List.mem_cons_self hboth.1 hboth.2
                unfold IsConflict at hcf
                tauto
              subst hxw
              by_cases hV : x ∈ V
              · simp only [hV, decide_true, iff_true, step_true hcf, mem_insert]
                rcases hxe with h | h <;> simp [h]
              · simp only [hV, decide_false, iff_false, step_false hcf, mem_erase]
                rcases hxe with h | h <;> simp [h]
            · exact mem_step_iff _ (Or.inr (not_or.1 hxe))
          rcases he with h | h
          exacts [key _ h (Or.inl rfl), key _ h (Or.inr rfl)]
        · exact ⟨true, fun x _ => mem_step_iff _ (Or.inl hcf)⟩
      obtain ⟨β, hβ⟩ := hβ
      have e1 : meets T (e :: l) = meets T l + 1 := by simp [meets, he]
      rw [e1, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (next β hβ) hr).trans (weight_le_ex_cons hq e l V hF β)
    · have hβ : ∀ β, ∀ x ∈ T, x ∈ step V e β ↔ x ∈ V := by
        intro β x hx
        refine mem_step_iff _ (Or.inr ⟨?_, ?_⟩)
        · rintro rfl; exact he (Or.inl hx)
        · rintro rfl; exact he (Or.inr hx)
      have e1 : meets T (e :: l) = meets T l := by simp [meets, he]
      rw [e1, ex_cons]
      have h := avg_le_avg (q := q) (next true (hβ true)) (next false (hβ false))
      linarith

/-! ## Disagreements on edges -/

/-- `φ` evaluated on the gate, oriented from its end in `V` to its end outside `V`; zero if the ends agree. -/
def conf (φ : Fin n → Fin n → ℝ) (V : Finset (Fin n)) (e : Edge n) : ℝ :=
  if e.1.1 ∈ V ∧ e.1.2 ∉ V then φ e.1.1 e.1.2 else if e.1.2 ∈ V ∧ e.1.1 ∉ V then φ e.1.2 e.1.1 else 0

/-- The two gates share a site. -/
def Touch (e f : Edge n) : Prop := ¬ GateDisjoint e f

instance (e f : Edge n) : Decidable (Touch e f) := by unfold Touch GateDisjoint; infer_instance

theorem touch_of_mem {e f : Edge n} {w : Fin n} (he : w ∈ edgeSym e) (hf : w ∈ edgeSym f) : Touch e f := by
  unfold edgeSym at he hf
  rw [Sym2.mem_iff] at he hf
  unfold Touch GateDisjoint
  rintro ⟨h1, h2, h3, h4⟩
  rcases he with rfl | rfl <;> rcases hf with h | h <;> contradiction

theorem ends_of_edgeSym {e : Edge n} {w z : Fin n} (h : edgeSym e = s(w, z)) :
    (e.1.1 = w ∧ e.1.2 = z) ∨ (e.1.1 = z ∧ e.1.2 = w) := by
  unfold edgeSym at h
  exact Sym2.eq_iff.1 h

theorem conf_eq (φ : Fin n → Fin n → ℝ) {V : Finset (Fin n)} {e : Edge n} {w z : Fin n}
    (h : edgeSym e = s(w, z)) (hw : w ∈ V) (hz : z ∉ V) : conf φ V e = φ w z := by
  unfold conf
  rcases ends_of_edgeSym h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_eq_left ⟨hw, hz⟩]
  · rw [h1, h2, ite_eq_right (fun h => hz h.1), ite_eq_left ⟨hw, hz⟩]

theorem conf_of_not_conflict (φ : Fin n → Fin n → ℝ) {V : Finset (Fin n)} {e : Edge n}
    (h : ¬ IsConflict V e) : conf φ V e = 0 := by
  unfold IsConflict at h
  unfold conf
  rw [ite_eq_right (fun h' => h (Or.inl h')), ite_eq_right (fun h' => h (Or.inr ⟨h'.2, h'.1⟩))]

theorem conflict_ends {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    ∃ w z, edgeSym e = s(w, z) ∧ w ∈ V ∧ z ∉ V := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, rfl, h1, h2⟩
  · exact ⟨_, _, Sym2.eq_swap, h2, h1⟩

theorem mem_step_of_ends {V : Finset (Fin n)} {e : Edge n} {y x : Fin n} (h : edgeSym e = s(y, x))
    (hy : y ∈ V) (hx : x ∉ V) (β : Bool) (v : Fin n) :
    v ∈ step V e β ↔ if v = y ∨ v = x then β = true else v ∈ V := by
  have hc : IsConflict V e := by
    unfold IsConflict
    rcases ends_of_edgeSym h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; exact ⟨hy, hx⟩)
    · exact Or.inr (by rw [h1, h2]; exact ⟨hx, hy⟩)
  cases β
  · rw [step_false hc]
    rcases ends_of_edgeSym h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [mem_erase] <;>
      split_ifs <;> grind
  · rw [step_true hc]
    rcases ends_of_edgeSym h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [mem_insert] <;>
      split_ifs <;> grind

/-- The indicator of a disagreement. -/
def ind (V : Finset (Fin n)) (e : Edge n) : ℝ := conf (fun _ _ => 1) V e

theorem ind_nonneg (V : Finset (Fin n)) (e : Edge n) : 0 ≤ ind V e := by
  unfold ind conf; split_ifs <;> norm_num

theorem ind_le_one (V : Finset (Fin n)) (e : Edge n) : ind V e ≤ 1 := by
  unfold ind conf; split_ifs <;> norm_num

theorem ind_congr {V V' : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ V' ↔ e.1.1 ∈ V)
    (h2 : e.1.2 ∈ V' ↔ e.1.2 ∈ V) : ind V' e = ind V e := by
  unfold ind conf; simp only [h1, h2]

/-- The indicator of a disagreement on a gate sharing a site with `h`. -/
def near (h : Edge n) (V : Finset (Fin n)) (e : Edge n) : ℝ := if Touch e h then ind V e else 0

theorem near_nonneg (h : Edge n) (V : Finset (Fin n)) (e : Edge n) : 0 ≤ near h V e := by
  unfold near; split_ifs
  exacts [ind_nonneg _ _, le_rfl]

/-- One gate changes the disagreement of `h` only if it is a disagreeing gate next to `h`. -/
theorem ind_step (h : Edge n) (V : Finset (Fin n)) (e : Edge n) (β : Bool) :
    ind (step V e β) h ≤ ind V h + near h V e ∧ ind V h ≤ ind (step V e β) h + near h V e := by
  have h0 := near_nonneg h V e
  by_cases hc : IsConflict V e
  swap
  · rw [step_of_not_conflict hc]; constructor <;> linarith
  by_cases ht : Touch e h
  · have h1 : near h V e = 1 := by
      obtain ⟨w, z, hs, hw, hz⟩ := conflict_ends hc
      rw [near, ite_eq_left ht, ind, conf_eq _ hs hw hz]
    have := ind_le_one V h
    have := ind_le_one (step V e β) h
    have := ind_nonneg V h
    have := ind_nonneg (step V e β) h
    constructor <;> linarith
  · rw [Touch, not_not] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have e1 : ind (step V e β) h = ind V h :=
      ind_congr (mem_step_iff _ (Or.inr ⟨h1.symm, h3.symm⟩)) (mem_step_iff _ (Or.inr ⟨h2.symm, h4.symm⟩))
    rw [e1]; constructor <;> linarith

theorem ex_ind_le (h : Edge n) (M : List (Edge n)) (V : Finset (Fin n)) :
    ex q M V (fun D => ind D h) ≤ ind V h + cost q (near h) M V := by
  induction M generalizing V with
  | nil => simp [cost]
  | cons e M ih =>
    have h1 := avg_le_avg (q := q) ((ih (step V e true)).trans (add_le_add (ind_step h V e true).1 le_rfl))
      ((ih (step V e false)).trans (add_le_add (ind_step h V e false).1 le_rfl))
    rw [ex_cons]; simp only [cost]
    linarith

theorem ind_le_ex (h : Edge n) (M : List (Edge n)) (V : Finset (Fin n)) :
    ind V h ≤ ex q M V (fun D => ind D h) + cost q (near h) M V := by
  induction M generalizing V with
  | nil => simp [cost]
  | cons e M ih =>
    have h1 := avg_le_avg (q := q)
      ((ind_step h V e true).2.trans (add_le_add (ih (step V e true)) le_rfl))
      ((ind_step h V e false).2.trans (add_le_add (ih (step V e false)) le_rfl))
    rw [ex_cons]; simp only [cost]
    linarith

/-- After `h` has fired its ends agree. -/
theorem ind_step_self (h : Edge n) (V : Finset (Fin n)) (β : Bool) : ind (step V h β) h = 0 := by
  by_cases hc : IsConflict V h
  swap
  · rw [step_of_not_conflict hc]; exact conf_of_not_conflict _ hc
  refine conf_of_not_conflict _ ?_
  unfold IsConflict
  cases β
  · rw [step_false hc]; simp [mem_erase]
  · rw [step_true hc]; simp

/-- A disagreement of `h` after it has fired comes from a later disagreement on a neighbouring gate. -/
theorem ex_ind_after (h : Edge n) (M : List (Edge n)) (V : Finset (Fin n)) :
    ex q (h :: M) V (fun D => ind D h) ≤ ex q [h] V (cost q (near h) M) := by
  have h1 := avg_le_avg (q := q) (ex_ind_le (q := q) h M (step V h true))
    (ex_ind_le (q := q) h M (step V h false))
  rw [ind_step_self, ind_step_self, zero_add, zero_add] at h1
  rwa [ex_cons, ex_cons]

/-! ## Gate lists without repeated edges -/

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ}

/-- Every gate is an edge of `G`, and no edge is used twice. -/
def Simple (G : SimpleGraph (Fin n)) (l : List (Edge n)) : Prop :=
  (∀ e ∈ l, G.Adj e.1.1 e.1.2) ∧ (l.map edgeSym).Nodup

omit [DecidableRel G.Adj] in
theorem Simple.sublist {l l' : List (Edge n)} (h : Simple G l') (hl : l.Sublist l') : Simple G l :=
  ⟨fun e he => h.1 e (hl.subset he), h.2.sublist (hl.map _)⟩

theorem meets_le (hdeg : ∀ v, G.degree v ≤ Δ) {l : List (Edge n)} (h : Simple G l) (T : Finset (Fin n)) :
    meets T l ≤ T.card * Δ := by
  have hnd : l.Nodup := List.Nodup.of_map _ h.2
  set S : Finset (Edge n) := l.toFinset.filter fun e => e.1.1 ∈ T ∨ e.1.2 ∈ T with hS
  have hm : meets T l = S.card := by
    rw [hS, meets, ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
    simp
  have hsub : S ⊆ T.biUnion fun v => l.toFinset.filter fun e => v ∈ edgeSym e := by
    intro e he
    rw [hS, mem_filter] at he
    rw [mem_biUnion]
    rcases he.2 with hv | hv
    · exact ⟨_, hv, mem_filter.2 ⟨he.1, Sym2.mem_mk_left _ _⟩⟩
    · exact ⟨_, hv, mem_filter.2 ⟨he.1, Sym2.mem_mk_right _ _⟩⟩
  rw [hm]
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun v _ => ?_)
  refine le_trans ?_ (hdeg v)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (l.toFinset.filter fun e => v ∈ edgeSym e).image edgeSym ⊆
      (G.neighborFinset v).image fun w => s(v, w) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    rw [mem_filter, List.mem_toFinset] at he
    have hadj := h.1 e he.1
    rw [mem_image]
    rcases Sym2.mem_iff.1 (show v ∈ s(e.1.1, e.1.2) from he.2) with rfl | rfl
    · exact ⟨e.1.2, by simpa using hadj, rfl⟩
    · exact ⟨e.1.1, by simpa using hadj.symm, Sym2.eq_swap⟩
  have hinj : Set.InjOn edgeSym (l.toFinset.filter fun e => v ∈ edgeSym e : Set (Edge n)) := by
    intro a ha b hb hab
    simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at ha hb
    exact List.inj_on_of_nodup_map h.2 ha.1 hb.1 hab
  calc _ = ((l.toFinset.filter fun e => v ∈ edgeSym e).image edgeSym).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hmap
    _ ≤ _ := card_image_le

theorem card_touch_le (hdeg : ∀ v, G.degree v ≤ Δ) {B : List (Edge n)} (h : Simple G B) (e : Edge n) :
    (univ.filter fun k : Fin B.length => Touch B[k] e).card ≤ 2 * Δ := by
  have hnd : B.Nodup := List.Nodup.of_map _ h.2
  have h1 : (univ.filter fun k : Fin B.length => Touch B[k] e).card ≤ meets {e.1.1, e.1.2} B := by
    rw [meets, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine card_le_card_of_injOn (fun k => B[k]) (fun k hk => ?_) (fun a _ b _ hab => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk
      rw [mem_coe, List.mem_toFinset, List.mem_filter]
      refine ⟨List.getElem_mem _, decide_eq_true ?_⟩
      unfold Touch GateDisjoint at hk
      simp only [mem_insert, mem_singleton]
      tauto
    · exact Fin.ext ((hnd.getElem_inj_iff).1 hab)
  refine h1.trans ((meets_le hdeg h _).trans (Nat.mul_le_mul_right _ ?_))
  exact card_le_two

end Graph

/-! ## Witnesses for the unfavourable disagreements -/

section Witness

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {a : ℝ} {o : Fin n}

/-- Weight of the favourable disagreements on a gate. -/
def gp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (V : Finset (Fin n)) (e : Edge n) : ℝ :=
  conf (fun x y => par G a o x y - bran G a o x y + par G a o y x) V e

/-- Weight of the unfavourable disagreements on a gate. -/
def gm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (V : Finset (Fin n)) (e : Edge n) : ℝ :=
  conf (bran G a o) V e

/-- Favourable weight on the gates next to `e`. -/
def gpn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (e : Edge n) (V : Finset (Fin n))
    (h : Edge n) : ℝ := if Touch e h then gp G a o V h else 0

theorem gp_nonneg (ha : 2 ≤ a) (V : Finset (Fin n)) (e : Edge n) : 0 ≤ gp G a o V e := by
  have h : ∀ x y, 0 ≤ par G a o x y - bran G a o x y + par G a o y x := fun x y =>
    add_nonneg (sub_nonneg.2 (bran_le_par ha x y)) (par_nonneg ha y x)
  unfold gp conf; split_ifs
  exacts [h _ _, h _ _, le_rfl]

theorem gm_nonneg (ha : 2 ≤ a) (V : Finset (Fin n)) (e : Edge n) : 0 ≤ gm G a o V e := by
  unfold gm conf; split_ifs
  exacts [bran_nonneg ha _ _, bran_nonneg ha _ _, le_rfl]

theorem gpn_nonneg (ha : 2 ≤ a) (e : Edge n) (V : Finset (Fin n)) (h : Edge n) : 0 ≤ gpn G a o e V h := by
  unfold gpn; split_ifs
  exacts [gp_nonneg ha _ _, le_rfl]

/-- The first gate of `f :: l` alone already contributes its favourable weight. -/
theorem par_le_cost (ha : 2 ≤ a) {e f : Edge n} (l : List (Edge n)) {D : Finset (Fin n)} {w z : Fin n}
    (hf : edgeSym f = s(w, z)) (hw : w ∈ D) (hz : z ∉ D) (ht : Touch e f) :
    par G a o z w ≤ cost q (gpn G a o e) (f :: l) D ∧
      par G a o w z - bran G a o w z + par G a o z w ≤ cost q (gpn G a o e) (f :: l) D := by
  have h1 : gpn G a o e D f = par G a o w z - bran G a o w z + par G a o z w := by
    rw [gpn, ite_eq_left ht, gp, conf_eq _ hf hw hz]
  have h2 : par G a o w z - bran G a o w z + par G a o z w ≤ cost q (gpn G a o e) (f :: l) D := by
    have h3 := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) l (step D f true)
    have h4 := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) l (step D f false)
    have := mul_nonneg (coefP_nonneg q) h3
    have := mul_nonneg (one_sub_coefP_nonneg q) h4
    simp only [cost, h1]
    linarith
  exact ⟨(le_add_of_nonneg_left (sub_nonneg.2 (bran_le_par ha w z))).trans h2, h2⟩

theorem ex_le_cost_split (ha : 2 ≤ a) (e : Edge n) (l₁ l₂ : List (Edge n)) (V : Finset (Fin n)) :
    ex q l₁ V (cost q (gpn G a o e) l₂) ≤ cost q (gpn G a o e) (l₁ ++ l₂) V := by
  rw [cost_append]
  exact le_add_of_nonneg_left (cost_nonneg (gpn_nonneg ha e) _ _)

/-- Protect `T` through `l₁`, then collect at the gates `l₂`. -/
theorem protect_cost (hq : 2 ≤ q) (ha : 2 ≤ a) (hdeg : ∀ v, G.degree v ≤ Δ) (e : Edge n)
    {l₁ l₂ : List (Edge n)} (hs : Simple G l₁) (T : Finset (Fin n)) {m : ℕ} (hm : T.card ≤ m)
    (V : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ h ∈ l₁, h.1.1 ∈ T → h.1.2 ∈ T → (h.1.1 ∈ V ↔ h.1.2 ∈ V))
    (hgood : ∀ D, (∀ x ∈ T, x ∈ D ↔ x ∈ V) → c ≤ cost q (gpn G a o e) l₂ D) :
    (1 - coefP q) ^ (m * Δ) * c ≤ cost q (gpn G a o e) (l₁ ++ l₂) V := by
  refine le_trans ?_ (ex_le_cost_split ha e l₁ l₂ V)
  refine le_trans ?_ (ex_protect hq T l₁ V (fun D => cost_nonneg (gpn_nonneg ha e) _ _) hl hgood)
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (one_sub_coefP_nonneg q)
    (sub_le_self _ (coefP_nonneg q)) ?_) hc
  exact (meets_le hdeg hs T).trans (Nat.mul_le_mul_right _ hm)

/-- In a list without repeated edges, the gates of a part that avoids the edge `s(u, v)` never have both ends in a set
all of whose internal pairs are agreeing or excluded. -/
theorem edgeSym_of_mem_pair {h : Edge n} {T : Finset (Fin n)} (h1 : h.1.1 ∈ T) (h2 : h.1.2 ∈ T) {x y z : Fin n}
    (hT : T ⊆ {x, y, z}) : edgeSym h = s(x, y) ∨ edgeSym h = s(y, z) ∨ edgeSym h = s(x, z) := by
  have hne := h.2
  have m1 := hT h1
  have m2 := hT h2
  simp only [mem_insert, mem_singleton] at m1 m2
  unfold edgeSym
  rcases m1 with m1 | m1 | m1 <;> rcases m2 with m2 | m2 | m2 <;> rw [m1, m2] at hne ⊢ <;>
    first
    | exact absurd rfl hne
    | simp [Sym2.eq_swap]

variable (ha : 2 ≤ a) {Q : ℝ} (hQ : (Δ : ℝ) - 1 ≤ Q) (hQ2 : 2 ≤ Q) (hQa : Q < a)
  (hdeg : ∀ v, G.degree v ≤ Δ) (haQ : a ≤ Q + 2)
include ha hQ hQ2 hQa hdeg haQ

omit hQ haQ in
/-- One choice of the third site `z`: the parents at `y` whose children include `x` and `z`. -/
theorem witness_one (hq : 2 ≤ q) {e : Edge n} {R : List (Edge n)} (hs : Simple G (e :: R))
    (hcov : ∀ u v, G.Adj u v → s(u, v) ∈ (e :: R).map edgeSym) {V : Finset (Fin n)} {y x z : Fin n}
    (hxy : edgeSym e = s(y, x)) (hy : y ∈ V) (hx : x ∉ V) (hyz : G.Adj y z) (hzx : z ≠ x) {N : ℝ} (hN0 : 0 ≤ N)
    (hN1 : N ≤ par G a o y z) (hN2 : N ≤ par G a o y x) (hN3 : N ≤ a * par G a o z x) :
    (1 - coefP q) ^ (5 * Δ + 2) * N ≤ a * cost q (gpn G a o e) (e :: (R ++ [e])) V := by
  have hr0 := one_sub_coefP_nonneg q
  have hr1 : 1 - coefP q ≤ 1 := sub_le_self _ (coefP_nonneg q)
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hyx : y ≠ x := by rintro rfl; exact hx hy
  have hzy : z ≠ y := hyz.ne'
  have hsR : Simple G R := hs.sublist (List.sublist_cons_self _ _)
  have heR : s(y, x) ∉ R.map edgeSym := by
    have := hs.2
    rw [List.map_cons, List.nodup_cons, hxy] at this
    exact this.1
  -- the gate on `yz`
  have hyzR : s(y, z) ∈ R.map edgeSym := by
    have h := hcov y z hyz
    rw [List.map_cons, List.mem_cons, hxy] at h
    refine h.resolve_left fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩
    exacts [hzx h, hyx h]
  obtain ⟨f, hfR, hf⟩ := List.mem_map.1 hyzR
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hfR
  have hf1 : s(y, z) ∉ l₁.map edgeSym := by
    have := hsR.2
    rw [List.map_append, List.map_cons, hf] at this
    exact fun h => (List.nodup_append.1 this).2.2 _ h _ List.mem_cons_self rfl
  have hs1 : Simple G l₁ := hsR.sublist (List.sublist_append_left _ _)
  have hxl1 : s(y, x) ∉ l₁.map edgeSym := fun h => heR (by
    rw [List.map_append]; exact List.mem_append_left _ h)
  have htf : Touch e f := touch_of_mem (w := y) (by rw [hxy]; exact Sym2.mem_mk_left _ _)
    (by rw [hf]; exact Sym2.mem_mk_left _ _)
  have hstep := mem_step_of_ends hxy hy hx
  -- it suffices to collect after the gate `e`, with one of its two outputs
  have first : ∀ β, (1 - coefP q) ^ (5 * Δ + 1) * N ≤
        a * cost q (gpn G a o e) (l₁ ++ f :: l₂ ++ [e]) (step V e β) →
      (1 - coefP q) ^ (5 * Δ + 2) * N ≤ a * cost q (gpn G a o e) (e :: (l₁ ++ f :: l₂ ++ [e])) V := by
    intro β h
    have hnn := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) (l₁ ++ f :: l₂ ++ [e])
    have h1 : (1 - coefP q) * cost q (gpn G a o e) (l₁ ++ f :: l₂ ++ [e]) (step V e β) ≤
        cost q (gpn G a o e) (e :: (l₁ ++ f :: l₂ ++ [e])) V := by
      have h2 := gpn_nonneg (G := G) (o := o) ha e V e
      have h3 := mul_le_mul_of_nonneg_right (one_sub_le_coefP hq) (hnn (step V e true))
      have h4 := mul_nonneg hr0 (hnn (step V e false))
      have h5 := mul_nonneg (coefP_nonneg q) (hnn (step V e true))
      rw [cost]
      cases β <;> linarith
    calc (1 - coefP q) ^ (5 * Δ + 2) * N = (1 - coefP q) * ((1 - coefP q) ^ (5 * Δ + 1) * N) := by ring
      _ ≤ (1 - coefP q) * (a * cost q (gpn G a o e) (l₁ ++ f :: l₂ ++ [e]) (step V e β)) :=
          mul_le_mul_of_nonneg_left h hr0
      _ = a * ((1 - coefP q) * cost q (gpn G a o e) (l₁ ++ f :: l₂ ++ [e]) (step V e β)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have weaken : ∀ k, k ≤ 5 * Δ + 1 → ∀ C : ℝ, (1 - coefP q) ^ k * N ≤ C →
      (1 - coefP q) ^ (5 * Δ + 1) * N ≤ C := fun k hk C h =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hk) hN0) h
  have scale : ∀ C : ℝ, 0 ≤ C → C ≤ a * C := fun C hC => le_mul_of_one_le_left hC ha1
  have assoc : l₁ ++ f :: l₂ ++ [e] = l₁ ++ (f :: (l₂ ++ [e])) := by simp
  by_cases hz : z ∈ V
  · -- `z` is one: clear `xy` and wait for the gate on `yz`
    refine first false ?_
    have hy' : y ∉ step V e false := by rw [hstep]; simp
    have hz' : z ∈ step V e false := by rw [hstep, ite_eq_right (by tauto)]; exact hz
    have hf' : edgeSym f = s(z, y) := hf.trans Sym2.eq_swap
    have h := protect_cost (q := q) (o := o) hq ha hdeg e (l₁ := l₁) (l₂ := f :: (l₂ ++ [e])) hs1 {y, z}
      (m := 2) card_le_two (step V e false) hN0
      (fun h hh h1 h2 => by
        refine absurd (List.mem_map_of_mem (f := edgeSym) hh) ?_
        have : edgeSym h = s(y, z) := by
          have hne := h.2
          simp only [mem_insert, mem_singleton] at h1 h2
          unfold edgeSym
          rcases h1 with m1 | m1 <;> rcases h2 with m2 | m2 <;> rw [m1, m2] at hne ⊢ <;>
            first
            | exact absurd rfl hne
            | simp [Sym2.eq_swap]
        rw [this]; exact hf1)
      (fun D hD => by
        have h1 : z ∈ D := (hD z (by simp)).2 hz'
        have h2 : y ∉ D := fun h => hy' ((hD y (by simp)).1 h)
        exact hN1.trans (par_le_cost ha (l₂ ++ [e]) hf' h1 h2 htf).1)
    rw [← assoc] at h
    exact (weaken _ (by omega) _ h).trans (scale _ (cost_nonneg (gpn_nonneg ha e) _ _))
  refine first true ?_
  have hy' : y ∈ step V e true := by rw [hstep]; simp
  have hx' : x ∈ step V e true := by rw [hstep]; simp
  have hz' : z ∉ step V e true := by rw [hstep, ite_eq_right (by tauto)]; exact hz
  have hcard : ({x, y, z} : Finset (Fin n)).card ≤ 3 := card_le_three
  by_cases hxz : s(x, z) ∈ l₁.map edgeSym
  · -- the edge `xz` fires first: collect there, from the copy of `z` below `y`
    obtain ⟨h, hh1, hh⟩ := List.mem_map.1 hxz
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hh1
    have hm : s(x, z) ∉ m₁.map edgeSym := by
      have := hs1.2
      rw [List.map_append, List.map_cons, hh] at this
      exact fun h => (List.nodup_append.1 this).2.2 _ h _ List.mem_cons_self rfl
    have hth : Touch e h := touch_of_mem (w := x) (by rw [hxy]; exact Sym2.mem_mk_right _ _)
      (by rw [hh]; exact Sym2.mem_mk_left _ _)
    have hp := protect_cost (q := q) (o := o) hq ha hdeg e (l₁ := m₁) (l₂ := h :: (m₂ ++ f :: (l₂ ++ [e])))
      (hs1.sublist (List.sublist_append_left _ _)) {x, y, z} (m := 3) hcard (step V e true)
      (c := par G a o z x) (par_nonneg ha _ _)
      (fun g hg h1 h2 => by
        refine absurd (List.mem_map_of_mem (f := edgeSym) hg) ?_
        rcases edgeSym_of_mem_pair h1 h2 (Finset.Subset.refl _) with k | k | k <;> rw [k]
        · rw [Sym2.eq_swap]
          exact fun h => hxl1 (by rw [List.map_append]; exact List.mem_append_left _ h)
        · exact fun h => hf1 (by rw [List.map_append]; exact List.mem_append_left _ h)
        · exact hm)
      (fun D hD => by
        have h1 : x ∈ D := (hD x (by simp)).2 hx'
        have h2 : z ∉ D := fun h => hz' ((hD z (by simp)).1 h)
        exact (par_le_cost ha _ hh h1 h2 hth).1)
    have e2 : m₁ ++ h :: m₂ ++ f :: l₂ ++ [e] = m₁ ++ (h :: (m₂ ++ f :: (l₂ ++ [e]))) := by simp
    rw [← e2] at hp
    have h3 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ a by linarith)
    refine weaken (3 * Δ) (by omega) _ (le_trans ?_ h3)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hN3 (pow_nonneg hr0 _)
  · -- wait for `yz`, clear it, and collect when `xy` fires again
    have hp2 : ∀ D, (∀ v ∈ ({x, y, z} : Finset (Fin n)), v ∈ D ↔ v ∈ step V e true) →
        (1 - coefP q) ^ (2 * Δ + 1) * N ≤ cost q (gpn G a o e) (f :: (l₂ ++ [e])) D := by
      intro D hD
      have h1 : x ∈ D := (hD x (by simp)).2 hx'
      have h2 : y ∈ D := (hD y (by simp)).2 hy'
      have h3 : z ∉ D := fun h => hz' ((hD z (by simp)).1 h)
      have hstep2 := mem_step_of_ends hf h2 h3
      have hx2 : x ∈ step D f false := by
        rw [hstep2, ite_eq_right (by rintro (h | h); exacts [hyx h.symm, hzx h.symm])]; exact h1
      have hy2 : y ∉ step D f false := by rw [hstep2]; simp
      have hs2 : Simple G l₂ := hsR.sublist ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
      have hl2 : s(y, x) ∉ l₂.map edgeSym := fun h => heR (by
        rw [List.map_append, List.map_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have h := protect_cost (q := q) (o := o) hq ha hdeg e (l₁ := l₂) (l₂ := [e]) hs2 {y, x}
        (m := 2) card_le_two (step D f false) hN0
        (fun g hg k1 k2 => by
          refine absurd (List.mem_map_of_mem (f := edgeSym) hg) ?_
          have : edgeSym g = s(y, x) := by
            have hne := g.2
            simp only [mem_insert, mem_singleton] at k1 k2
            unfold edgeSym
            rcases k1 with m1 | m1 <;> rcases k2 with m2 | m2 <;> rw [m1, m2] at hne ⊢ <;>
              first
              | exact absurd rfl hne
              | simp [Sym2.eq_swap]
          rw [this]; exact hl2)
        (fun E hE => by
          have k1 : x ∈ E := (hE x (by simp)).2 hx2
          have k2 : y ∉ E := fun h => hy2 ((hE y (by simp)).1 h)
          have ht : Touch e e := touch_of_mem (w := y) (by rw [hxy]; exact Sym2.mem_mk_left _ _)
            (by rw [hxy]; exact Sym2.mem_mk_left _ _)
          exact hN2.trans (par_le_cost ha [] (hxy.trans Sym2.eq_swap) k1 k2 ht).1)
      have hnn := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) (l₂ ++ [e])
      have h4 : (1 - coefP q) * cost q (gpn G a o e) (l₂ ++ [e]) (step D f false) ≤
          cost q (gpn G a o e) (f :: (l₂ ++ [e])) D := by
        have h5 := gpn_nonneg (G := G) (o := o) ha e D f
        have h6 := mul_nonneg (coefP_nonneg q) (hnn (step D f true))
        rw [cost]; linarith
      calc (1 - coefP q) ^ (2 * Δ + 1) * N = (1 - coefP q) * ((1 - coefP q) ^ (2 * Δ) * N) := by ring
        _ ≤ (1 - coefP q) * cost q (gpn G a o e) (l₂ ++ [e]) (step D f false) :=
            mul_le_mul_of_nonneg_left h hr0
        _ ≤ _ := h4
    have h := protect_cost (q := q) (o := o) hq ha hdeg e (l₁ := l₁) (l₂ := f :: (l₂ ++ [e])) hs1 {x, y, z}
      (m := 3) hcard (step V e true) (mul_nonneg (pow_nonneg hr0 _) hN0)
      (fun g hg h1 h2 => by
        refine absurd (List.mem_map_of_mem (f := edgeSym) hg) ?_
        rcases edgeSym_of_mem_pair h1 h2 (Finset.Subset.refl _) with k | k | k <;> rw [k]
        · rw [Sym2.eq_swap]; exact hxl1
        · exact hf1
        · exact hxz)
      hp2
    rw [← assoc, ← mul_assoc, ← pow_add] at h
    have e3 : 3 * Δ + (2 * Δ + 1) = 5 * Δ + 1 := by ring
    rw [e3] at h
    exact h.trans (scale _ (cost_nonneg (gpn_nonneg ha e) _ _))

/-- **Unfavourable disagreements are followed by favourable ones** before the edge fires again. -/
theorem bran_le_cost (hq : 2 ≤ q) {e : Edge n} {R : List (Edge n)} (hs : Simple G (e :: R))
    (hcov : ∀ u v, G.Adj u v → s(u, v) ∈ (e :: R).map edgeSym) (V : Finset (Fin n)) :
    (1 - coefP q) ^ (5 * Δ + 2) * gm G a o V e ≤ Δ * a * cost q (gpn G a o e) (e :: (R ++ [e])) V := by
  have hr0 := one_sub_coefP_nonneg q
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hC := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) (e :: (R ++ [e])) V
  have hrhs : (0 : ℝ) ≤ Δ * a * cost q (gpn G a o e) (e :: (R ++ [e])) V :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0) hC
  by_cases hcf : IsConflict V e
  swap
  · rw [gm, conf_of_not_conflict _ hcf, mul_zero]; exact hrhs
  obtain ⟨y, x, hxy, hy, hx⟩ := conflict_ends hcf
  rw [gm, conf_eq _ hxy hy hx]
  have hyx : G.Adj y x := by
    have h := hs.1 e List.mem_cons_self
    rcases ends_of_edgeSym hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at h
    · rw [h1, h2] at h; exact h.symm
  have hμ := fun p => mu_nonneg (G := G) (o := o) ha p
  set S := (G.neighborFinset y).erase x with hS
  set N : Fin n → ℝ := fun z => (if y = o then 1 else 0) + ∑ t ∈ S.erase z, mu G a o (t, y) with hN
  have hN0 : ∀ z, 0 ≤ N z := fun z => add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun t _ => hμ _)
  have hone : ∀ z ∈ S, (1 - coefP q) ^ (5 * Δ + 2) * N z ≤ a * cost q (gpn G a o e) (e :: (R ++ [e])) V := by
    intro z hz
    rw [hS, mem_erase, SimpleGraph.mem_neighborFinset] at hz
    have hsub : ∀ w, w = z ∨ w = x → ∑ t ∈ S.erase z, mu G a o (t, y) ≤
        ∑ t ∈ (G.neighborFinset y).erase w, mu G a o (t, y) := by
      intro w hw
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => hμ _)
      rw [hS, mem_erase, mem_erase] at ht
      rw [mem_erase]
      rcases hw with rfl | rfl
      exacts [⟨ht.1, ht.2.2⟩, ⟨ht.2.1, ht.2.2⟩]
    have hN1 : N z ≤ par G a o y z := add_le_add le_rfl (hsub z (Or.inl rfl))
    have hN2 : N z ≤ par G a o y x := add_le_add le_rfl (hsub x (Or.inr rfl))
    have hN3 : N z ≤ a * par G a o z x := by
      refine hN1.trans ((par_le_mu ha hQ hQ2 hQa hdeg haQ hz.2).trans (mul_le_mul_of_nonneg_left ?_ ha0))
      unfold par
      have hm : y ∈ (G.neighborFinset z).erase x := by
        rw [mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hyx.ne, hz.2.symm⟩
      exact (single_le_sum (f := fun t => mu G a o (t, z)) (fun t _ => hμ _) hm).trans
        (le_add_of_nonneg_left (by split_ifs <;> norm_num))
    exact witness_one ha hQ2 hQa hdeg hq hs hcov hxy hy hx hz.2 hz.1 (hN0 z) hN1 hN2 hN3
  have hb : bran G a o y x ≤ ∑ z ∈ S, N z := by
    have hsum : ∑ z ∈ S, N z = (S.card : ℝ) * (if y = o then 1 else 0) +
        ((S.card : ℝ) - 1) * ∑ t ∈ S, mu G a o (t, y) := by
      rw [hN, sum_add_distrib, sum_const, nsmul_eq_mul]
      congr 1
      rw [sum_congr rfl fun z hz => sum_erase_eq_sub (f := fun t => mu G a o (t, y)) hz, sum_sub_distrib,
        sum_const, nsmul_eq_mul]
      ring
    have hcard : S.card = G.degree y - 1 := by
      rw [hS, card_erase_of_mem (by simpa using hyx), SimpleGraph.card_neighborFinset_eq_degree]
    have hA : 0 ≤ ∑ t ∈ S, mu G a o (t, y) := sum_nonneg fun t _ => hμ _
    have hpos : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).2 ⟨x, hyx⟩
    rw [hsum]
    unfold bran
    rw [← hS]
    by_cases h3 : 3 ≤ G.degree y
    · have hc : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
      rw [ite_eq_left h3]
      refine add_le_add ?_ (le_mul_of_one_le_left hA (by linarith))
      by_cases h : y = o
      · rw [ite_eq_left h, mul_one]
        split_ifs
        exacts [by linarith, by linarith]
      · rw [ite_eq_right h, ite_eq_right (fun k => h k.1), mul_zero]
    · rw [ite_eq_right h3, add_zero]
      by_cases h : y = o ∧ 2 ≤ G.degree o
      · rw [ite_eq_left h, ite_eq_left h.1, mul_one]
        have h2 : 2 ≤ G.degree y := by rw [h.1]; exact h.2
        have hc : S.card = 1 := by omega
        rw [hc]; simp
      · rw [ite_eq_right h]
        have h1 : (1 : ℝ) ≤ S.card ∨ S.card = 0 := by
          rcases Nat.eq_zero_or_pos S.card with h | h
          exacts [Or.inr h, Or.inl (by exact_mod_cast h)]
        rcases h1 with h1 | h1
        · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num))
            (mul_nonneg (by linarith) hA)
        · rw [card_eq_zero] at h1
          simp [h1]
  have hcardS : (S.card : ℝ) ≤ Δ := by
    have : S.card ≤ Δ := by
      refine (card_erase_le).trans ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg y
    exact_mod_cast this
  calc (1 - coefP q) ^ (5 * Δ + 2) * bran G a o y x ≤ (1 - coefP q) ^ (5 * Δ + 2) * ∑ z ∈ S, N z :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 _)
    _ = ∑ z ∈ S, (1 - coefP q) ^ (5 * Δ + 2) * N z := mul_sum _ _ _
    _ ≤ ∑ _z ∈ S, a * cost q (gpn G a o e) (e :: (R ++ [e])) V := sum_le_sum hone
    _ = (S.card : ℝ) * (a * cost q (gpn G a o e) (e :: (R ++ [e])) V) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Δ * (a * cost q (gpn G a o e) (e :: (R ++ [e])) V) :=
        mul_le_mul_of_nonneg_right hcardS (mul_nonneg ha0 hC)
    _ = _ := by ring

end Witness

end StrongKDesign.Diam

end
