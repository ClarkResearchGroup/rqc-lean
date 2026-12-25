import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.Matchings

/-!
# Products of links before and after a sweep

The setting is that of `Definition.lean`: a family `E` of projections for sets of sites. A gate is a set of sites, a
circuit is a list of gates, and `opL E l` is the product of the projections in firing order (the head of `l` acts
first).

**Backward light cones.** For a set `A` of sites, `cone A l` is the set of sites reached from `A` when the circuit is read
backwards. The gates that meet the cone when they are read are retained (`ret A l`); the others (`om A l`) can be moved to
the end, where they act trivially on `A`: `opL E l = opL E (om A l) * opL E (ret A l)`.

**One link.** Suppose that the retained part `R` satisfies `R† (1 - E {s, s'}) R ≤ K (1 - R† R)`. If the cones of all links
of a list are disjoint and `ζ K ≤ 1`, then `S† ∏ (1 + ζ (1 - E {s, s'})) S ≤ 1`, by induction on the number of links.

**Colours.** For a general matching, let the links be coloured with `2 ^ a` colours such that links of the same colour have
disjoint cones. The inequality `G₀ G₁ ≤ (G₀² + G₁²) / 2` for commuting self-adjoint operators removes one binary digit of
the colour and squares the factor `1 + w`. So `(1 + w) ^ (2 ^ a) ≤ 1 + ζ` is enough.

## Main results

* `opL_eq`: the factorisation of a circuit at a set of sites.
* `conj_lkProd_le_one_single`: disjoint cones.
* `conj_lkProd_le_one`: coloured links.
* `conj_wBlk_le_one`: **`S† W S ≤ 1` for the exponential weight** of two chains of blocks.
-/

noncomputable section

namespace StrongKDesign

namespace IntervalProj

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} [DecidableEq V]

/-! ## Cones -/

/-- The backward light cone of `A` in the circuit `l`. -/
def cone (A : Finset V) : List (Finset V) → Finset V
  | [] => A
  | e :: l => if Disjoint e (cone A l) then cone A l else cone A l ∪ e

/-- The gates retained by the backward light cone. -/
def ret (A : Finset V) : List (Finset V) → List (Finset V)
  | [] => []
  | e :: l => if Disjoint e (cone A l) then ret A l else e :: ret A l

/-- The gates outside the backward light cone. -/
def om (A : Finset V) : List (Finset V) → List (Finset V)
  | [] => []
  | e :: l => if Disjoint e (cone A l) then e :: om A l else om A l

theorem cone_subset_cons (A e : Finset V) (l : List (Finset V)) : cone A l ⊆ cone A (e :: l) := by
  unfold cone
  split_ifs
  · cases l <;> exact subset_rfl
  · cases l <;> exact Finset.subset_union_left

theorem subset_cone (A : Finset V) : ∀ l : List (Finset V), A ⊆ cone A l
  | [] => subset_rfl
  | e :: l => (subset_cone A l).trans (cone_subset_cons A e l)

theorem ret_subset_cone (A : Finset V) : ∀ l : List (Finset V), ∀ e ∈ ret A l, e ⊆ cone A l
  | [], e, he => by simp [ret] at he
  | f :: l, e, he => by
    by_cases h : Disjoint f (cone A l)
    · simp only [ret, h, ite_true] at he
      exact (ret_subset_cone A l e he).trans (cone_subset_cons A f l)
    · simp only [ret, h, ite_false, List.mem_cons] at he
      rcases he with rfl | he
      · simp only [cone, h, ite_false]
        exact Finset.subset_union_right
      · exact (ret_subset_cone A l e he).trans (cone_subset_cons A f l)

theorem ret_sublist (A : Finset V) : ∀ l : List (Finset V), (ret A l).Sublist l
  | [] => List.Sublist.refl _
  | f :: l => by
    by_cases h : Disjoint f (cone A l)
    · simp only [ret, h, ite_true]
      exact (ret_sublist A l).cons f
    · simp only [ret, h, ite_false]
      exact (ret_sublist A l).cons_cons f

theorem mem_ret (A : Finset V) : ∀ l : List (Finset V), ∀ e ∈ l, ¬ Disjoint e A → e ∈ ret A l
  | f :: l, e, he, hd => by
    by_cases h : Disjoint f (cone A l)
    · simp only [ret, h, ite_true]
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd (Finset.disjoint_of_subset_right (subset_cone A l) h) hd
      · exact mem_ret A l e he hd
    · simp only [ret, h, ite_false, List.mem_cons]
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (mem_ret A l e he hd)

theorem om_disjoint (A : Finset V) : ∀ l : List (Finset V), ∀ e ∈ om A l, Disjoint e A
  | [], e, he => by simp [om] at he
  | f :: l, e, he => by
    by_cases h : Disjoint f (cone A l)
    · simp only [om, h, ite_true, List.mem_cons] at he
      rcases he with rfl | he
      · exact Finset.disjoint_of_subset_right (subset_cone A l) h
      · exact om_disjoint A l e he
    · simp only [om, h, ite_false] at he
      exact om_disjoint A l e he

/-- Links with disjoint cones do not see each other's retained gates. -/
theorem cone_om (A B : Finset V) : ∀ l : List (Finset V), Disjoint (cone A l) (cone B l) →
    cone B (om A l) = cone B l ∧ ret B (om A l) = ret B l
  | [], _ => ⟨rfl, rfl⟩
  | e :: l, hd => by
    have hd' : Disjoint (cone A l) (cone B l) :=
      Finset.disjoint_of_subset_left (cone_subset_cons A e l)
        (Finset.disjoint_of_subset_right (cone_subset_cons B e l) hd)
    obtain ⟨h1, h2⟩ := cone_om A B l hd'
    by_cases h : Disjoint e (cone A l)
    · simp only [om, h, ite_true, cone, ret, h1, h2, and_self]
    · have he : Disjoint e (cone B l) := by
        have hs : e ⊆ cone A (e :: l) := by
          simp only [cone, h, ite_false]
          exact Finset.subset_union_right
        exact Finset.disjoint_of_subset_left hs (Finset.disjoint_of_subset_right (cone_subset_cons B e l) hd)
      simp only [om, h, ite_false, cone, ret, he, ite_true, h1, h2, and_self]

variable (E : Finset V → 𝒜)

/-- The circuit as an operator; the head of the list acts first. -/
def opL : List (Finset V) → 𝒜
  | [] => 1
  | e :: l => opL l * E e

variable {E}

omit [DecidableEq V] in
theorem commute_opL {X : 𝒜} : ∀ l : List (Finset V), (∀ e ∈ l, Commute X (E e)) → Commute X (opL E l)
  | [], _ => Commute.one_right X
  | e :: l, h => (commute_opL l fun e' he' => h e' (List.mem_cons_of_mem _ he')).mul_right (h e List.mem_cons_self)

/-- **The factorisation of a circuit** into the part outside the cone and the retained part, which acts first. -/
theorem opL_eq (hE : TwirlFam E) (A : Finset V) : ∀ l : List (Finset V),
    opL E l = opL E (om A l) * opL E (ret A l)
  | [] => (mul_one 1).symm
  | e :: l => by
    have ih := opL_eq hE A l
    by_cases h : Disjoint e (cone A l)
    · simp only [ret, om, h, ite_true, opL]
      rw [ih, mul_assoc, mul_assoc]
      refine congrArg _ (commute_opL _ fun f hf => ?_).symm.eq
      exact hE.comm (Finset.disjoint_of_subset_right (ret_subset_cone A l f hf) h)
    · simp only [ret, om, h, ite_false, opL]
      rw [ih, mul_assoc]

/-! ## Links -/

/-- The two sites of a link. -/
def pr (e : V × V) : Finset V := {e.1, e.2}

theorem lk_loc (hE : TwirlFam E) (e : V × V) : Loc E (pr e) (lk E e.1 e.2) := loc_one_sub hE _

theorem lk_comm (hE : TwirlFam E) {e f : V × V} (h : Disjoint (pr e) (pr f)) :
    Commute (lk E e.1 e.2) (lk E f.1 f.2) := (Commute.one_right _).sub_right (lk_loc hE e _ h)

theorem lk_proj (hE : TwirlFam E) (e : V × V) : IsStarProjection (lk E e.1 e.2) := (hE.proj _).one_sub

theorem lkFac_comm (hE : TwirlFam E) (c d : ℝ) {e f : V × V} (h : Disjoint (pr e) (pr f)) :
    Commute (1 + c • lk E e.1 e.2) (1 + d • lk E f.1 f.2) :=
  (Commute.one_left _).add_left (((Commute.one_right _).add_right ((lk_comm hE h).smul_right d)).smul_left c)

theorem lkProd_cons (w : ℝ) (e : V × V) (es : List (V × V)) :
    lkProd E w (e :: es) = (1 + w • lk E e.1 e.2) * lkProd E w es := by simp [lkProd]

theorem commute_lkProd {X : 𝒜} (w : ℝ) : ∀ es : List (V × V), (∀ e ∈ es, Commute X (1 + w • lk E e.1 e.2)) →
    Commute X (lkProd E w es)
  | [], _ => Commute.one_right X
  | e :: es, h => by
    rw [lkProd_cons]
    exact (h e List.mem_cons_self).mul_right
      (commute_lkProd w es fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem star_lkFac (hE : TwirlFam E) (w : ℝ) (e : V × V) : star (1 + w • lk E e.1 e.2) = 1 + w • lk E e.1 e.2 := by
  rw [star_add, star_one, star_smul, (lk_proj hE e).isSelfAdjoint.star_eq]
  simp

theorem star_lkProd (hE : TwirlFam E) (w : ℝ) : ∀ es : List (V × V),
    es.Pairwise (fun e f => Disjoint (pr e) (pr f)) → star (lkProd E w es) = lkProd E w es
  | [], _ => by simp [lkProd]
  | e :: es, h => by
    rw [List.pairwise_cons] at h
    rw [lkProd_cons, star_mul, star_lkProd hE w es h.2, star_lkFac hE]
    exact (commute_lkProd w es fun f hf => lkFac_comm hE w w (h.1 f hf)).symm.eq

/-- The square of a product of links. -/
theorem lkProd_sq (hE : TwirlFam E) (w : ℝ) : ∀ es : List (V × V),
    es.Pairwise (fun e f => Disjoint (pr e) (pr f)) →
      lkProd E w es * lkProd E w es = lkProd E (2 * w + w ^ 2) es
  | [], _ => by simp [lkProd]
  | e :: es, h => by
    rw [List.pairwise_cons] at h
    have hc := commute_lkProd w es fun f hf => lkFac_comm hE w w (h.1 f hf)
    have hq := (lk_proj hE e).isIdempotentElem.eq
    rw [lkProd_cons, lkProd_cons, ← lkProd_sq hE w es h.2, mul_assoc, ← mul_assoc (lkProd E w es), ← hc.eq,
      ← mul_assoc, ← mul_assoc, mul_assoc]
    congr 1
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hq]
    module

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- The bound for one link and the part of the circuit that is retained by the cone of `A`. -/
def LinkLe (E : Finset V → 𝒜) (K : ℝ) (l : List (Finset V)) (A : Finset V) (e : V × V) : Prop :=
  star (opL E (ret A l)) * lk E e.1 e.2 * opL E (ret A l) ≤ K • (1 - star (opL E (ret A l)) * opL E (ret A l))

omit [DecidableEq V] in
theorem opL_contract (hE : TwirlFam E) : ∀ l : List (Finset V), star (opL E l) * opL E l ≤ 1
  | [] => by simp [opL]
  | e :: l => by
    have h1 := star_left_conjugate_le_conjugate (opL_contract hE l) (E e)
    have h2 := (hE.proj e).le_one
    calc star (opL E (e :: l)) * opL E (e :: l) = star (E e) * (star (opL E l) * opL E l) * E e := by
          simp only [opL, star_mul, mul_assoc]
      _ ≤ star (E e) * 1 * E e := h1
      _ = E e := by rw [mul_one, (hE.proj e).isSelfAdjoint.star_eq, (hE.proj e).isIdempotentElem.eq]
      _ ≤ 1 := h2

/-- **Links with disjoint cones.** -/
theorem conj_lkProd_le_one_single (hE : TwirlFam E) {K ζ : ℝ} (hζ : 0 ≤ ζ) (hK : ζ * K ≤ 1)
    (seg : V × V → Finset V) (hseg : ∀ e, pr e ⊆ seg e) :
    ∀ (es : List (V × V)) (l : List (Finset V)),
      es.Pairwise (fun e f => Disjoint (cone (seg e) l) (cone (seg f) l)) → (∀ e ∈ es, LinkLe E K l (seg e) e) →
        star (opL E l) * lkProd E ζ es * opL E l ≤ 1
  | [], l, _, _ => by
    simp only [lkProd, List.map_nil, List.prod_nil, mul_one]
    exact opL_contract hE l
  | e :: es, l, hp, hl => by
    rw [List.pairwise_cons] at hp
    have hsub : ∀ f, pr f ⊆ cone (seg f) l := fun f => (hseg f).trans (subset_cone _ l)
    have hdis : ∀ f ∈ es, Disjoint (pr e) (pr f) := fun f hf =>
      Finset.disjoint_of_subset_left (hsub e) (Finset.disjoint_of_subset_right (hsub f) (hp.1 f hf))
    have ih := conj_lkProd_le_one_single hE hζ hK seg hseg es (om (seg e) l)
      (hp.2.imp_of_mem fun {a b} ha hb hab => by
        rw [(cone_om _ _ l (hp.1 a ha)).1, (cone_om _ _ l (hp.1 b hb)).1]
        exact hab)
      (fun f hf => by
        have := hl f (List.mem_cons_of_mem _ hf)
        unfold LinkLe at this ⊢
        rwa [(cone_om _ _ l (hp.1 f hf)).2])
    set O := opL E (om (seg e) l) with hO
    set R := opL E (ret (seg e) l) with hR
    set c : ℝ := Real.sqrt (1 + ζ) - 1 with hc
    have hc2 : 2 * c + c ^ 2 = ζ := by
      have := Real.sq_sqrt (show 0 ≤ 1 + ζ by positivity)
      rw [hc]
      nlinarith
    set r : 𝒜 := 1 + c • lk E e.1 e.2 with hr
    have hrs : star r = r := star_lkFac hE c e
    have hrr : r * r = 1 + ζ • lk E e.1 e.2 := by
      have := lkProd_sq hE c [e] (List.pairwise_singleton _ _)
      rw [hc2] at this
      simpa [lkProd] using this
    have hrO : Commute r O := by
      refine commute_opL _ fun f hf => ?_
      refine (Commute.one_left _).add_left (Commute.smul_left ?_ c)
      refine lk_loc hE e f ?_
      exact (Finset.disjoint_of_subset_right (hseg e) (om_disjoint _ l f hf)).symm
    have hrP : Commute r (lkProd E ζ es) := commute_lkProd ζ es fun f hf => lkFac_comm hE c ζ (hdis f hf)
    have hrOs : Commute (star O) r := by
      have := hrO.star_star
      rw [hrs] at this
      exact this.symm
    have e1 : star (opL E l) * lkProd E ζ (e :: es) * opL E l =
        star (r * R) * (star O * lkProd E ζ es * O) * (r * R) := by
      rw [opL_eq hE (seg e) l, ← hO, ← hR, lkProd_cons, ← hrr, star_mul, star_mul, hrs]
      calc star R * star O * (r * r * lkProd E ζ es) * (O * R)
          = star R * (star O * r) * (r * lkProd E ζ es) * O * R := by simp only [mul_assoc]
        _ = star R * r * star O * lkProd E ζ es * (r * O) * R := by
            rw [hrOs.eq, hrP.eq]
            simp only [mul_assoc]
        _ = star R * r * (star O * lkProd E ζ es * O) * (r * R) := by
            rw [hrO.eq]
            simp only [mul_assoc]
    have e2 : star (r * R) * 1 * (r * R) = star R * R + ζ • (star R * lk E e.1 e.2 * R) := by
      rw [mul_one, star_mul, hrs]
      calc star R * r * (r * R) = star R * (r * r) * R := by simp only [mul_assoc]
        _ = _ := by rw [hrr, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc]
    have h0 : 0 ≤ 1 - star R * R := sub_nonneg.2 (opL_contract hE _)
    have h1 : ζ • (star R * lk E e.1 e.2 * R) ≤ 1 - star R * R := by
      refine (smul_le_smul_of_nonneg_left (hl e List.mem_cons_self) hζ).trans ?_
      rw [smul_smul]
      calc (ζ * K) • (1 - star R * R) ≤ (1 : ℝ) • (1 - star R * R) := smul_le_smul_of_nonneg_right hK h0
        _ = _ := one_smul _ _
    calc star (opL E l) * lkProd E ζ (e :: es) * opL E l
        = star (r * R) * (star O * lkProd E ζ es * O) * (r * R) := e1
      _ ≤ star (r * R) * 1 * (r * R) := star_left_conjugate_le_conjugate ih _
      _ = star R * R + ζ • (star R * lk E e.1 e.2 * R) := e2
      _ ≤ star R * R + (1 - star R * R) := add_le_add_right h1 _
      _ = 1 := by abel

theorem mul_le_half_sq {a b : 𝒜} (ha : star a = a) (hb : star b = b) (h : Commute a b) :
    a * b ≤ (1 / 2 : ℝ) • (a * a) + (1 / 2 : ℝ) • (b * b) := by
  have h0 := star_mul_self_nonneg (a - b)
  rw [star_sub, ha, hb, sub_mul, mul_sub, mul_sub, ← h.eq] at h0
  rw [← sub_nonneg]
  refine (smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h0).trans (le_of_eq ?_)
  module

/-- **Coloured links.** Links of the same colour have disjoint cones, and there are `2 ^ a` colours. -/
theorem conj_lkProd_le_one (hE : TwirlFam E) {K ζ : ℝ} (hK0 : 0 ≤ K) (hK : ζ * K ≤ 1)
    (seg : V × V → Finset V) (hseg : ∀ e, pr e ⊆ seg e) (l : List (Finset V)) :
    ∀ (a : ℕ) (w : ℝ) (col : V × V → ℕ) (es : List (V × V)), 0 ≤ w → (1 + w) ^ 2 ^ a ≤ 1 + ζ →
      (∀ e ∈ es, col e < 2 ^ a) → es.Pairwise (fun e f => Disjoint (pr e) (pr f)) →
      es.Pairwise (fun e f => col e = col f → Disjoint (cone (seg e) l) (cone (seg f) l)) →
      (∀ e ∈ es, LinkLe E K l (seg e) e) → star (opL E l) * lkProd E w es * opL E l ≤ 1
  | 0, w, col, es, hw, hwζ, hcol, _, hcone, hl => by
    simp only [pow_zero, pow_one] at hwζ hcol
    refine conj_lkProd_le_one_single hE hw ?_ seg hseg es l ?_ hl
    · exact (mul_le_mul_of_nonneg_right (by linarith) hK0).trans hK
    · refine hcone.imp_of_mem fun {a b} ha hb hab => hab ?_
      have := hcol a ha
      have := hcol b hb
      omega
  | a + 1, w, col, es, hw, hwζ, hcol, hdis, hcone, hl => by
    set p : V × V → Bool := fun e => decide (col e < 2 ^ a) with hp
    set es₀ := es.filter p with hes₀
    set es₁ := es.filter (fun e => !p e) with hes₁
    have hw' : 0 ≤ 2 * w + w ^ 2 := by positivity
    have hwζ' : (1 + (2 * w + w ^ 2)) ^ 2 ^ a ≤ 1 + ζ := by
      refine le_trans (le_of_eq ?_) hwζ
      rw [show 1 + (2 * w + w ^ 2) = (1 + w) ^ 2 by ring, ← pow_mul]
      congr 1
      ring
    have d0 : es₀.Pairwise (fun e f => Disjoint (pr e) (pr f)) := hdis.filter _
    have d1 : es₁.Pairwise (fun e f => Disjoint (pr e) (pr f)) := hdis.filter _
    have h0 := conj_lkProd_le_one hE hK0 hK seg hseg l a (2 * w + w ^ 2) col es₀ hw' hwζ'
      (fun e he => by simpa [p] using (List.mem_filter.1 he).2) d0 (hcone.filter _)
      (fun e he => hl e (List.mem_filter.1 he).1)
    have h1 := conj_lkProd_le_one hE hK0 hK seg hseg l a (2 * w + w ^ 2) (fun e => col e - 2 ^ a) es₁ hw' hwζ'
      (fun e he => by
        have h := hcol e (List.mem_filter.1 he).1
        rw [pow_succ] at h
        have : 0 < 2 ^ a := by positivity
        show col e - 2 ^ a < 2 ^ a
        omega) d1
      ((hcone.filter _).imp_of_mem fun {e f} he hf h hef => h (by
        have h1 := (List.mem_filter.1 he).2
        have h2 := (List.mem_filter.1 hf).2
        simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h1 h2
        omega))
      (fun e he => hl e (List.mem_filter.1 he).1)
    have hsymm : Std.Symm (fun e f : V × V => Disjoint (pr e) (pr f)) := ⟨fun _ _ h => h.symm⟩
    have hperm : (es₀ ++ es₁).Perm es := List.filter_append_perm p es
    have hd' : (es₀ ++ es₁).Pairwise (fun e f => Disjoint (pr e) (pr f)) :=
      (hperm.pairwise_iff fun {_ _} h => h.symm).2 hdis
    have hprod : lkProd E w es = lkProd E w es₀ * lkProd E w es₁ := by
      have h2 : lkProd E w (es₀ ++ es₁) = lkProd E w es₀ * lkProd E w es₁ := by simp [lkProd]
      rw [← h2]
      refine ((hperm.map _).prod_eq' ?_).symm
      rw [List.pairwise_map]
      exact hd'.imp fun h => lkFac_comm hE w w h
    have hc : Commute (lkProd E w es₀) (lkProd E w es₁) := by
      refine commute_lkProd w es₁ fun f hf => (commute_lkProd w es₀ fun e he => ?_).symm
      exact lkFac_comm hE w w ((List.pairwise_append.1 hd').2.2 e he f hf).symm
    have h2 := mul_le_half_sq (star_lkProd hE w es₀ d0) (star_lkProd hE w es₁ d1) hc
    rw [lkProd_sq hE w es₀ d0, lkProd_sq hE w es₁ d1, ← hprod] at h2
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h3 := add_le_add (smul_le_smul_of_nonneg_left h0 half) (smul_le_smul_of_nonneg_left h1 half)
    refine (star_left_conjugate_le_conjugate h2 (opL E l)).trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)))
    · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    · rw [← add_smul]
      norm_num

/-! ## The weight -/

/-- The pairs of consecutive sites of a list. -/
def links : List V → List (V × V)
  | [] => []
  | [_] => []
  | s :: s' :: l => (s, s') :: links (s' :: l)

omit [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
theorem extMatch_spec : ∀ {l : List V} {es fs : List (V × V)}, ExtMatch l es fs → l.Nodup →
    ∃ ms, fs = es ++ ms ∧ ms.Pairwise (fun e f => Disjoint (pr e) (pr f)) ∧
      (∀ e ∈ ms, e ∈ links l ∧ e.1 ∈ l ∧ e.2 ∈ l)
  | _, _, _, .done es, _ => ⟨[], by simp, .nil, by simp⟩
  | _, _, _, .last s es, _ => ⟨[], by simp, .nil, by simp⟩
  | _, _, _, .skip h, hn => by
    obtain ⟨ms, h1, h2, h3⟩ := extMatch_spec h (List.nodup_cons.1 hn).2
    refine ⟨ms, h1, h2, fun e he => ?_⟩
    obtain ⟨a, b, c⟩ := h3 e he
    exact ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, List.mem_cons_of_mem _ c⟩
  | _, _, _, .use (s := s) (s' := s') (l := l) h, hn => by
    have hn' := (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2
    obtain ⟨ms, h1, h2, h3⟩ := extMatch_spec h hn'
    refine ⟨(s, s') :: ms, by simp [h1], List.pairwise_cons.2 ⟨fun e he => ?_, h2⟩, fun e he => ?_⟩
    · obtain ⟨_, b, c⟩ := h3 e he
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      simp only [pr, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) (hx | hx)
      · exact hn.1.2 (hx ▸ b)
      · exact hn.1.2 (hx ▸ c)
      · exact hn.2.1 (hx ▸ b)
      · exact hn.2.1 (hx ▸ c)
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨List.mem_cons_self, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨a, b, c⟩ := h3 e he
        refine ⟨List.mem_cons_of_mem _ ?_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ c)⟩
        cases l with
        | nil => simp [links] at a
        | cons t l => exact List.mem_cons_of_mem _ a

omit [DecidableEq V] [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
theorem ySite_one_eq (w : ℝ) (T : 𝒜) [DecidableEq V] (l : List V) :
    lkProd E w [] * ySite E w T l = ySite E w T l := by simp [lkProd]

/-- **`S† W S ≤ 1` for the exponential weight** `W = wBlk (1 + α) (wBlk (1 + α) 1 bs₂) bs₁` of two chains of blocks.
The links of the two chains are coloured with `2 ^ a` colours such that links of the same colour have disjoint cones in the
circuit `l`; `LinkLe` is the bound for one link. The number `α` satisfies `(1 + 32 α / γ) ^ (2 ^ a) ≤ 1 + ζ`, `ζ K ≤ 1`. -/
theorem conj_wBlk_le_one (hE : TwirlFam E) {good : Finset V → Prop} (hglue : GlueHyp E good) {γ : ℝ} (hγ : 0 < γ)
    (hgap : GapHyp E γ) {K ζ α : ℝ} (hK0 : 0 ≤ K) (hK : ζ * K ≤ 1) (hα : 0 ≤ α)
    (seg : V × V → Finset V) (hseg : ∀ e, pr e ⊆ seg e) (l : List (Finset V)) (a : ℕ) (col : V × V → ℕ)
    (hαζ : (1 + 32 * α / γ) ^ 2 ^ a ≤ 1 + ζ)
    (bs₁ bs₂ : List (List V)) (hb₁ : BlksOK good bs₁) (hb₂ : BlksOK good bs₂)
    (hs₂ : bs₂.flatten.Nodup) (hs₁ : SiteOK bs₂.flatten.toFinset bs₁.flatten)
    (hcol : ∀ e ∈ links bs₁.flatten ++ links bs₂.flatten, col e < 2 ^ a)
    (hcone : ∀ e ∈ links bs₁.flatten ++ links bs₂.flatten, ∀ f ∈ links bs₁.flatten ++ links bs₂.flatten,
      Disjoint (pr e) (pr f) → col e = col f → Disjoint (cone (seg e) l) (cone (seg f) l))
    (hl : ∀ e ∈ links bs₁.flatten ++ links bs₂.flatten, LinkLe E K l (seg e) e) :
    star (opL E l) * wBlk E (1 + α) (wBlk E (1 + α) 1 (bs₂.map List.toFinset)) (bs₁.map List.toFinset) * opL E l ≤
      1 := by
  set w : ℝ := 4 * α / γ with hw
  have hw0 : 0 ≤ w := by positivity
  have hwγ : 4 * α = w * γ := by rw [hw]; field_simp
  have h4α : 0 ≤ 4 * α := by positivity
  set v : ℝ := 4 * (2 * w) with hv
  have hvα : 32 * α / γ = v := by rw [hv, hw]; ring
  have hv0 : 0 ≤ v := by positivity
  rw [hvα] at hαζ
  have hs₂' : SiteOK ∅ bs₂.flatten := ⟨hs₂, Finset.disjoint_empty_right _⟩
  have l1 : Loc E ∅ (1 : 𝒜) := Loc.one
  have h1nn : (0 : 𝒜) ≤ 1 := zero_le_one
  -- the second chain
  have c2 : wBlk E (1 + α) 1 (bs₂.map List.toFinset) ≤ ySite E v 1 bs₂.flatten :=
    ((wBlk_le_zBlk hE hglue hα l1 l1 h1nn le_rfl (blkChain_of _ hb₂ hs₂')).trans
      (zBlk_le_zSite hE hw0 h4α hwγ hgap l1 h1nn _ hb₂ hs₂')).trans
      (zSite_le_ySite hE (by positivity) l1 h1nn _ hs₂')
  have hz2 : (0 : 𝒜) ≤ ySite E v 1 bs₂.flatten :=
    (zSite_nonneg hE (by positivity) l1 h1nn _ hs₂').trans (zSite_le_ySite hE (z := 2 * w) (by positivity) l1 h1nn _ hs₂')
  have ly : Loc E bs₂.flatten.toFinset (ySite E v 1 bs₂.flatten) := by
    have := ySite_loc hE (w := v) l1 bs₂.flatten
    rwa [Finset.union_empty] at this
  have lw : Loc E bs₂.flatten.toFinset (wBlk E (1 + α) 1 (bs₂.map List.toFinset)) := by
    have := wBlk_loc hE (β := 1 + α) l1 (bs₂.map List.toFinset)
    rwa [un_blocks, Finset.union_empty] at this
  -- the first chain
  have c1 : wBlk E (1 + α) (wBlk E (1 + α) 1 (bs₂.map List.toFinset)) (bs₁.map List.toFinset) ≤
      ySite E v (ySite E v 1 bs₂.flatten) bs₁.flatten :=
    ((wBlk_le_zBlk hE hglue hα lw ly hz2 c2 (blkChain_of _ hb₁ hs₁)).trans
      (zBlk_le_zSite hE hw0 h4α hwγ hgap ly hz2 _ hb₁ hs₁)).trans
      (zSite_le_ySite hE (by positivity) ly hz2 _ hs₁)
  refine (star_left_conjugate_le_conjugate c1 (opL E l)).trans ?_
  have key := conj_ySite_le_one (E := E) (w := v) (T := ySite E v 1 bs₂.flatten) (S := opL E l) bs₁.flatten []
    (fun fs hf => conj_ySite_le_one bs₂.flatten fs fun gs hg => by
      obtain ⟨ms, hms, p1, p2⟩ := extMatch_spec hf hs₁.1
      rw [List.nil_append] at hms
      subst hms
      obtain ⟨ms', rfl, p3, p4⟩ := extMatch_spec hg hs₂
      rw [mul_one]
      have hmem : ∀ e ∈ fs ++ ms', e ∈ links bs₁.flatten ++ links bs₂.flatten := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact List.mem_append_left _ (p2 e he).1
        · exact List.mem_append_right _ (p4 e he).1
      have hdis : (fs ++ ms').Pairwise (fun e f => Disjoint (pr e) (pr f)) := by
        refine List.pairwise_append.2 ⟨p1, p3, fun e he f hf => ?_⟩
        obtain ⟨_, a1, a2⟩ := p2 e he
        obtain ⟨_, b1, b2⟩ := p4 f hf
        refine Finset.disjoint_of_subset_left ?_ (Finset.disjoint_of_subset_right ?_ hs₁.2)
        · intro x hx
          simp only [pr, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact List.mem_toFinset.2 ‹_›
        · intro x hx
          simp only [pr, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact List.mem_toFinset.2 ‹_›
      refine conj_lkProd_le_one hE hK0 hK seg hseg l a v col (fs ++ ms') hv0 hαζ
        (fun e he => hcol e (hmem e he)) hdis ?_ (fun e he => hl e (hmem e he))
      exact hdis.imp_of_mem fun {e f} he hf hd => hcone e (hmem e he) f (hmem f hf) hd)
  rwa [ySite_one_eq] at key

end IntervalProj

end StrongKDesign

end
