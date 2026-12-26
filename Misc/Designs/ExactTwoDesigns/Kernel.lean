import Misc.Designs.ExactTwoDesigns.Braid

/-!
# The kernel of the exact 2-design circuit

The gates of `exactGates` act on functions of a set `S` of sites by the kernel `exactKer`. This file shows that one more
Haar gate on any bond does not change this kernel, and that this fixes the kernel.

* `cutAvg_mul_self`, `cutAvg_comm`, `cutAvg_braid`: the kernels `E i = cutAvg q (pathEdge n i)` of Haar gates satisfy
  the relations of a Temperley-Lieb algebra.
* `bondR_braid`: the combinations `bondR n q i z w` of `1` and `E i` satisfy the Yang-Baxter equation.
* `exactKer_succ`: up to a factor, `exactKer n q s` is the same for even and odd `s`. The gates of `exactGates` are
  values of `bondR`, and the parameters are those of a half twist, so this is `braidAlt_eq_succ`.
* `cutAvg_exactKer`: `E i * exactKer n q s = exactKer n q s` for every bond `i`.
* `exactKer_empty`, `exactKer_univ`: `exactKer` keeps the values at `∅` and `univ`.
* `eq_of_cutAvg_fixed`: a function fixed by all `E i` is determined by its values at `∅` and `univ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- Functions of a set of sites. -/
abbrev CutFun (n : ℕ) := Finset (Fin n) → ℂ

/-! ## The kernel of a Haar gate -/

theorem cutAvg_apply (e : Edge n) (h : CutFun n) (S : Finset (Fin n)) :
    cutAvg q e h S = if IsConflict S e then
      ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) • (h (S ∪ {e.1.1, e.1.2}) + h (S \ {e.1.1, e.1.2})) else h S := rfl

theorem cutAvg_of_conflict (h : CutFun n) {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    cutAvg q e h S = ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) • (h (S ∪ {e.1.1, e.1.2}) + h (S \ {e.1.1, e.1.2})) := by
  rw [cutAvg_apply, ite_eq_left he]

theorem cutAvg_of_not_conflict (h : CutFun n) {S : Finset (Fin n)} {e : Edge n} (he : ¬ IsConflict S e) :
    cutAvg q e h S = h S := by
  rw [cutAvg_apply, ite_eq_right he]

theorem not_isConflict_union_ends (S : Finset (Fin n)) (e : Edge n) : ¬ IsConflict (S ∪ {e.1.1, e.1.2}) e := by
  simp [IsConflict]

theorem not_isConflict_sdiff_ends (S : Finset (Fin n)) (e : Edge n) : ¬ IsConflict (S \ {e.1.1, e.1.2}) e := by
  simp [IsConflict]

theorem cutAvg_mul_self (e : Edge n) : cutAvg q e * cutAvg q e = cutAvg q e := by
  refine LinearMap.ext fun h => funext fun S => ?_
  rw [Module.End.mul_apply]
  by_cases he : IsConflict S e
  · rw [cutAvg_of_conflict _ he, cutAvg_of_not_conflict _ (not_isConflict_union_ends S e),
      cutAvg_of_not_conflict _ (not_isConflict_sdiff_ends S e), cutAvg_of_conflict _ he]
  · rw [cutAvg_of_not_conflict _ he]

theorem isConflict_union_iff {S A : Finset (Fin n)} {f : Edge n} (h1 : f.1.1 ∉ A) (h2 : f.1.2 ∉ A) :
    IsConflict (S ∪ A) f ↔ IsConflict S f := by
  have m1 : f.1.1 ∈ S ∪ A ↔ f.1.1 ∈ S := by rw [Finset.mem_union]; exact or_iff_left h1
  have m2 : f.1.2 ∈ S ∪ A ↔ f.1.2 ∈ S := by rw [Finset.mem_union]; exact or_iff_left h2
  unfold IsConflict
  rw [m1, m2]

theorem isConflict_sdiff_iff {S A : Finset (Fin n)} {f : Edge n} (h1 : f.1.1 ∉ A) (h2 : f.1.2 ∉ A) :
    IsConflict (S \ A) f ↔ IsConflict S f := by
  have m1 : f.1.1 ∈ S \ A ↔ f.1.1 ∈ S := by rw [Finset.mem_sdiff]; exact and_iff_left h1
  have m2 : f.1.2 ∈ S \ A ↔ f.1.2 ∈ S := by rw [Finset.mem_sdiff]; exact and_iff_left h2
  unfold IsConflict
  rw [m1, m2]

/-- Kernels of Haar gates on disjoint pairs of sites commute. -/
theorem cutAvg_comm_of_disjoint {e f : Edge n}
    (hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({f.1.1, f.1.2} : Finset (Fin n))) :
    cutAvg q e * cutAvg q f = cutAvg q f * cutAvg q e := by
  have hA : ∀ x, x ∈ ({e.1.1, e.1.2} : Finset (Fin n)) → x ∉ ({f.1.1, f.1.2} : Finset (Fin n)) :=
    fun x h => Finset.disjoint_left.1 hd h
  have a1 : f.1.1 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) := fun h => hA _ h (Finset.mem_insert_self _ _)
  have a2 : f.1.2 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) :=
    fun h => hA _ h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have b1 : e.1.1 ∉ ({f.1.1, f.1.2} : Finset (Fin n)) := hA _ (Finset.mem_insert_self _ _)
  have b2 : e.1.2 ∉ ({f.1.1, f.1.2} : Finset (Fin n)) :=
    hA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine LinearMap.ext fun h => funext fun S => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases h1 : IsConflict S e <;> by_cases h2 : IsConflict S f
  · have e1 : S ∪ {e.1.1, e.1.2} ∪ {f.1.1, f.1.2} = S ∪ {f.1.1, f.1.2} ∪ {e.1.1, e.1.2} :=
      Finset.union_right_comm _ _ _
    have e2 : (S ∪ {e.1.1, e.1.2}) \ {f.1.1, f.1.2} = S \ {f.1.1, f.1.2} ∪ {e.1.1, e.1.2} := by
      ext x
      have hx := hA x
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have e3 : S \ {e.1.1, e.1.2} ∪ {f.1.1, f.1.2} = (S ∪ {f.1.1, f.1.2}) \ {e.1.1, e.1.2} := by
      ext x
      have hx := hA x
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have e4 : (S \ {e.1.1, e.1.2}) \ {f.1.1, f.1.2} = (S \ {f.1.1, f.1.2}) \ {e.1.1, e.1.2} := by
      ext x
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      tauto
    rw [cutAvg_of_conflict _ h1, cutAvg_of_conflict _ ((isConflict_union_iff a1 a2).2 h2),
      cutAvg_of_conflict _ ((isConflict_sdiff_iff a1 a2).2 h2), cutAvg_of_conflict _ h2,
      cutAvg_of_conflict _ ((isConflict_union_iff b1 b2).2 h1),
      cutAvg_of_conflict _ ((isConflict_sdiff_iff b1 b2).2 h1), e1, e2, e3, e4]
    simp only [Complex.real_smul]
    ring
  · rw [cutAvg_of_conflict _ h1, cutAvg_of_not_conflict _ (mt (isConflict_union_iff a1 a2).1 h2),
      cutAvg_of_not_conflict _ (mt (isConflict_sdiff_iff a1 a2).1 h2), cutAvg_of_not_conflict _ h2,
      cutAvg_of_conflict _ h1]
  · rw [cutAvg_of_not_conflict _ h1, cutAvg_of_conflict _ h2, cutAvg_of_conflict _ h2,
      cutAvg_of_not_conflict _ (mt (isConflict_union_iff b1 b2).1 h1),
      cutAvg_of_not_conflict _ (mt (isConflict_sdiff_iff b1 b2).1 h1)]
  · rw [cutAvg_of_not_conflict _ h1, cutAvg_of_not_conflict _ h2, cutAvg_of_not_conflict _ h2,
      cutAvg_of_not_conflict _ h1]

theorem mem_pathEdge_ends {i : Fin (n - 1)} {x : Fin n} :
    x ∈ ({(pathEdge n i).1.1, (pathEdge n i).1.2} : Finset (Fin n)) ↔ x.1 = i.1 ∨ x.1 = i.1 + 1 := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact or_congr Fin.ext_iff Fin.ext_iff

theorem cutAvg_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
    cutAvg q (pathEdge n i) * cutAvg q (pathEdge n j) = cutAvg q (pathEdge n j) * cutAvg q (pathEdge n i) := by
  refine cutAvg_comm_of_disjoint (Finset.disjoint_left.2 fun x hx hy => ?_)
  have h1 := mem_pathEdge_ends.1 hx
  have h2 := mem_pathEdge_ends.1 hy
  omega

/-! ## Three sites -/

/-- `S` with its part in `{x, y, z}` replaced by the sites whose label among `a, b, d` is `true`. -/
def triSet (S : Finset (Fin n)) (x y z : Fin n) (a b d : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun w =>
    (w = x ∧ a = true) ∨ (w = y ∧ b = true) ∨ (w = z ∧ d = true) ∨ (w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ∈ S)

theorem mem_triSet {S : Finset (Fin n)} {x y z : Fin n} {a b d : Bool} {w : Fin n} : w ∈ triSet S x y z a b d ↔
    (w = x ∧ a = true) ∨ (w = y ∧ b = true) ∨ (w = z ∧ d = true) ∨ (w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ∈ S) := by
  unfold triSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

theorem triSet_symm (S : Finset (Fin n)) (x y z : Fin n) (a b d : Bool) :
    triSet S x y z a b d = triSet S z y x d b a := by
  ext w
  rw [mem_triSet, mem_triSet]
  constructor
  · rintro (h | h | h | ⟨h1, h2, h3, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨h3, h2, h1, h⟩))
  · rintro (h | h | h | ⟨h1, h2, h3, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨h3, h2, h1, h⟩))

theorem eq_triSet (S : Finset (Fin n)) (x y z : Fin n) :
    S = triSet S x y z (decide (x ∈ S)) (decide (y ∈ S)) (decide (z ∈ S)) := by
  ext w
  simp only [mem_triSet, decide_eq_true_eq]
  constructor
  · intro hw
    by_cases h1 : w = x
    · exact Or.inl ⟨h1, h1 ▸ hw⟩
    by_cases h2 : w = y
    · exact Or.inr (Or.inl ⟨h2, h2 ▸ hw⟩)
    by_cases h3 : w = z
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h3 ▸ hw⟩))
    exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hw⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, h⟩)
    · rw [h1]; exact h2
    · rw [h1]; exact h2
    · rw [h1]; exact h2
    · exact h

section TriSet

variable {S : Finset (Fin n)} {x y z : Fin n}

theorem mem_triSet_fst (hxy : x ≠ y) (hxz : x ≠ z) {a b d : Bool} : x ∈ triSet S x y z a b d ↔ a = true := by
  rw [mem_triSet]
  simp [hxy, hxz]

theorem mem_triSet_snd (hxy : x ≠ y) (hyz : y ≠ z) {a b d : Bool} : y ∈ triSet S x y z a b d ↔ b = true := by
  rw [mem_triSet]
  simp [hxy.symm, hyz]

theorem triSet_union (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b d : Bool) :
    triSet S x y z a b d ∪ {x, y} = triSet S x y z true true d := by
  ext w
  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : w = x
  · rw [h1]
    exact iff_of_true (Or.inr (Or.inl rfl)) ((mem_triSet_fst hxy hxz).2 rfl)
  by_cases h2 : w = y
  · rw [h2]
    exact iff_of_true (Or.inr (Or.inr rfl)) ((mem_triSet_snd hxy hyz).2 rfl)
  have h3 : w ∈ triSet S x y z a b d ↔ w ∈ triSet S x y z true true d := by
    rw [mem_triSet, mem_triSet]
    simp [h1, h2]
  tauto

theorem triSet_sdiff (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b d : Bool) :
    triSet S x y z a b d \ {x, y} = triSet S x y z false false d := by
  ext w
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : w = x
  · rw [h1]
    exact iff_of_false (fun h => h.2 (Or.inl rfl)) fun h => Bool.false_ne_true ((mem_triSet_fst hxy hxz).1 h)
  by_cases h2 : w = y
  · rw [h2]
    exact iff_of_false (fun h => h.2 (Or.inr rfl)) fun h => Bool.false_ne_true ((mem_triSet_snd hxy hyz).1 h)
  have h3 : w ∈ triSet S x y z a b d ↔ w ∈ triSet S x y z false false d := by
    rw [mem_triSet, mem_triSet]
    simp [h1, h2]
  tauto

/-- The kernel of a Haar gate on the first two of three sites. -/
theorem cutAvg_triSet {e : Edge n} (he : (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x)) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ} (hr : r = (q : ℝ) / ((q : ℝ) ^ 2 + 1)) (h : CutFun n) (d : Bool) :
    (∀ a, cutAvg q e h (triSet S x y z a a d) = h (triSet S x y z a a d)) ∧
      cutAvg q e h (triSet S x y z true false d) =
        r • (h (triSet S x y z true true d) + h (triSet S x y z false false d)) ∧
      cutAvg q e h (triSet S x y z false true d) =
        r • (h (triSet S x y z true true d) + h (triSet S x y z false false d)) := by
  have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      exact Finset.pair_comm y x
  have hconf : ∀ V : Finset (Fin n), IsConflict V e ↔ (x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V) := by
    intro V
    have h0 : IsConflict V e ↔ (e.1.1 ∈ V ∧ e.1.2 ∉ V) ∨ (e.1.1 ∉ V ∧ e.1.2 ∈ V) := Iff.rfl
    refine h0.trans ?_
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      tauto
  have mx : ∀ a b, x ∈ triSet S x y z a b d ↔ a = true := fun a b => mem_triSet_fst hxy hxz
  have my : ∀ a b, y ∈ triSet S x y z a b d ↔ b = true := fun a b => mem_triSet_snd hxy hyz
  refine ⟨fun a => cutAvg_of_not_conflict h ?_, ?_, ?_⟩
  · rw [hconf, mx, my]
    tauto
  · have hc : IsConflict (triSet S x y z true false d) e :=
      (hconf _).2 (Or.inl ⟨(mx _ _).2 rfl, fun h' => Bool.false_ne_true ((my _ _).1 h')⟩)
    rw [cutAvg_of_conflict h hc, hpair, triSet_union hxy hxz hyz, triSet_sdiff hxy hxz hyz, hr]
  · have hc : IsConflict (triSet S x y z false true d) e :=
      (hconf _).2 (Or.inr ⟨fun h' => Bool.false_ne_true ((mx _ _).1 h'), (my _ _).2 rfl⟩)
    rw [cutAvg_of_conflict h hc, hpair, triSet_union hxy hxz hyz, triSet_sdiff hxy hxz hyz, hr]

end TriSet

/-- The braid relation, up to linear terms, for two bonds with one site in common. -/
theorem cutAvg_braid_aux {e f : Edge n} {x y z : Fin n} (he : e.1.1 = x ∧ e.1.2 = y) (hf : f.1.1 = y ∧ f.1.2 = z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c : ℝ) (hc : c = ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) :
    cutAvg q e * cutAvg q f * cutAvg q e - c • cutAvg q e =
      cutAvg q f * cutAvg q e * cutAvg q f - c • cutAvg q f := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (q : ℝ) / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hr] at hc
  refine LinearMap.ext fun h => funext fun S => ?_
  change cutAvg q e (cutAvg q f (cutAvg q e h)) S - c • cutAvg q e h S =
    cutAvg q f (cutAvg q e (cutAvg q f h)) S - c • cutAvg q f h S
  have k1 := fun (g : CutFun n) (d : Bool) => cutAvg_triSet (S := S) (Or.inl he) hxy hxz hyz hr g d
  have k2 := fun (g : CutFun n) (a : Bool) =>
    cutAvg_triSet (S := S) (x := z) (y := y) (z := x) (Or.inr hf) hyz.symm hxz.symm hxy.symm hr g a
  have s1 : ∀ (g : CutFun n) (a d : Bool),
      cutAvg q e g (triSet S x y z a a d) = g (triSet S x y z a a d) := fun g a d => (k1 g d).1 a
  have t1 : ∀ (g : CutFun n) (d : Bool), cutAvg q e g (triSet S x y z true false d) =
      r • (g (triSet S x y z true true d) + g (triSet S x y z false false d)) := fun g d => (k1 g d).2.1
  have u1 : ∀ (g : CutFun n) (d : Bool), cutAvg q e g (triSet S x y z false true d) =
      r • (g (triSet S x y z true true d) + g (triSet S x y z false false d)) := fun g d => (k1 g d).2.2
  have s2 : ∀ (g : CutFun n) (a b : Bool),
      cutAvg q f g (triSet S x y z a b b) = g (triSet S x y z a b b) := by
    intro g a b
    rw [triSet_symm S x y z a b b]
    exact (k2 g a).1 b
  have t2 : ∀ (g : CutFun n) (a : Bool), cutAvg q f g (triSet S x y z a true false) =
      r • (g (triSet S x y z a true true) + g (triSet S x y z a false false)) := by
    intro g a
    rw [triSet_symm S x y z a true false, triSet_symm S x y z a true true, triSet_symm S x y z a false false]
    exact (k2 g a).2.2
  have u2 : ∀ (g : CutFun n) (a : Bool), cutAvg q f g (triSet S x y z a false true) =
      r • (g (triSet S x y z a true true) + g (triSet S x y z a false false)) := by
    intro g a
    rw [triSet_symm S x y z a false true, triSet_symm S x y z a true true, triSet_symm S x y z a false false]
    exact (k2 g a).2.1
  have key : ∀ a b d : Bool,
      cutAvg q e (cutAvg q f (cutAvg q e h)) (triSet S x y z a b d) - c • cutAvg q e h (triSet S x y z a b d) =
        cutAvg q f (cutAvg q e (cutAvg q f h)) (triSet S x y z a b d) -
          c • cutAvg q f h (triSet S x y z a b d) := by
    intro a b d
    rw [hc]
    cases a <;> cases b <;> cases d <;>
      simp only [s1, t1, u1, s2, t2, u2, Complex.real_smul, Complex.ofReal_pow] <;> ring
  rw [eq_triSet S x y z]
  exact key _ _ _

theorem cutAvg_braid (i : ℕ) (hi : i + 1 < n - 1) (c : ℝ) (hc : c = ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) :
    cutAvg q (pathEdge n ⟨i, by omega⟩) * cutAvg q (pathEdge n ⟨i + 1, hi⟩) * cutAvg q (pathEdge n ⟨i, by omega⟩) -
        c • cutAvg q (pathEdge n ⟨i, by omega⟩) =
      cutAvg q (pathEdge n ⟨i + 1, hi⟩) * cutAvg q (pathEdge n ⟨i, by omega⟩) * cutAvg q (pathEdge n ⟨i + 1, hi⟩) -
        c • cutAvg q (pathEdge n ⟨i + 1, hi⟩) := by
  have h0 : i < n := by omega
  have h1 : i + 1 < n := by omega
  have h2 : i + 1 + 1 < n := by omega
  have hne : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b → (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
    fun _ _ hab h => hab (congrArg Fin.val h)
  exact cutAvg_braid_aux (x := ⟨i, h0⟩) (y := ⟨i + 1, h1⟩) (z := ⟨i + 1 + 1, h2⟩) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (hne h0 h1 (by omega)) (hne h0 h2 (by omega)) (hne h1 h2 (by omega)) c hc

/-! ## The Yang-Baxter equation in an algebra -/

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem mul_three_affine (e f g : A) (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (a₁ • e + b₁ • (1 : A)) * (a₂ • f + b₂ • (1 : A)) * (a₃ • g + b₃ • (1 : A)) =
      (a₁ * a₂ * a₃) • (e * f * g) + (a₁ * a₂ * b₃) • (e * f) + (a₁ * b₂ * a₃) • (e * g) + (a₁ * b₂ * b₃) • e +
        (b₁ * a₂ * a₃) • (f * g) + (b₁ * a₂ * b₃) • f + (b₁ * b₂ * a₃) • g + (b₁ * b₂ * b₃) • (1 : A) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
  module

theorem yang_baxter_aux {e f : A} {c a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (he : e * e = e) (hf : f * f = f)
    (h : e * f * e - c • e = f * e * f - c • f)
    (hs : a₁ * a₂ * a₃ * c + a₁ * b₂ * a₃ + a₁ * b₂ * b₃ + b₁ * b₂ * a₃ - b₁ * a₂ * b₃ = 0) :
    (a₁ • e + b₁ • (1 : A)) * (a₂ • f + b₂ • (1 : A)) * (a₃ • e + b₃ • (1 : A)) =
      (a₃ • f + b₃ • (1 : A)) * (a₂ • e + b₂ • (1 : A)) * (a₁ • f + b₁ • (1 : A)) := by
  have h' : e * f * e = f * e * f - c • f + c • e := by rw [← h, sub_add_cancel]
  rw [mul_three_affine e f e, mul_three_affine f e f, he, hf, h']
  refine sub_eq_zero.1 (Eq.trans
    (b := (a₁ * a₂ * a₃ * c + a₁ * b₂ * a₃ + a₁ * b₂ * b₃ + b₁ * b₂ * a₃ - b₁ * a₂ * b₃) • (e - f)) ?_ ?_)
  · module
  · rw [hs, zero_smul]

theorem yang_baxter_scalar (Q a b d c : ℝ) (hc : c * (Q + 1) ^ 2 = Q) :
    (b - a) * (Q + 1) * ((d - a) * (Q + 1)) * ((d - b) * (Q + 1)) * c +
        (b - a) * (Q + 1) * (Q * a - d) * ((d - b) * (Q + 1)) + (b - a) * (Q + 1) * (Q * a - d) * (Q * b - d) +
        (Q * a - b) * (Q * a - d) * ((d - b) * (Q + 1)) - (Q * a - b) * ((d - a) * (Q + 1)) * (Q * b - d) = 0 := by
  linear_combination ((b - a) * (d - a) * (d - b) * (Q + 1)) * hc

theorem commute_affine {e f : A} (h : Commute e f) (a b c d : ℝ) :
    Commute (a • e + b • (1 : A)) (c • f + d • (1 : A)) := by
  have h1 : Commute (a • e + b • (1 : A)) f := (h.smul_left a).add_left ((Commute.one_left f).smul_left b)
  have h2 : Commute (a • e + b • (1 : A)) (1 : A) := Commute.one_right _
  exact (h1.smul_right c).add_right (h2.smul_right d)

theorem commute_affine_right {e f : A} (h : Commute e f) (a b : ℝ) : Commute e (a • (1 : A) + b • f) :=
  ((Commute.one_right e).smul_right a).add_right (h.smul_right b)

end Algebra

/-! ## Gates with parameters -/

/-- `cutAvg` for the bond `(i, i + 1)`, and `1` if there is no such bond. -/
def bondAvg (n q i : ℕ) : Module.End ℝ (CutFun n) :=
  if h : i < n - 1 then cutAvg q (pathEdge n ⟨i, h⟩) else 1

theorem bondAvg_of_lt {i : ℕ} (h : i < n - 1) : bondAvg n q i = cutAvg q (pathEdge n ⟨i, h⟩) := dite_eq_left h

/-- The solution of the Yang-Baxter equation on the bond `(i, i + 1)`, with the parameters `z, w`. -/
def bondR (n q i : ℕ) (z w : ℝ) : Module.End ℝ (CutFun n) :=
  ((w - z) * ((q : ℝ) ^ 2 + 1)) • bondAvg n q i + ((q : ℝ) ^ 2 * z - w) • (1 : Module.End ℝ (CutFun n))

/-- `gateKer` for the bond `(i, i + 1)`. -/
def bondKer (n q : ℕ) (b : ℝ) (i : ℕ) : Module.End ℝ (CutFun n) :=
  (1 - ((q : ℝ) ^ 2 + 1) * b) • (1 : Module.End ℝ (CutFun n)) + (((q : ℝ) ^ 2 + 1) * b) • bondAvg n q i

theorem gateKer_eq_bondKer (b : ℝ) (i : Fin (n - 1)) : gateKer q b (pathEdge n i) = bondKer n q b i.1 := by
  have h : bondAvg n q i.1 = cutAvg q (pathEdge n i) := bondAvg_of_lt i.2
  unfold gateKer bondKer
  rw [h]

theorem bondAvg_mul_self {i : ℕ} (hi : i < n - 1) : bondAvg n q i * bondAvg n q i = bondAvg n q i := by
  rw [bondAvg_of_lt hi]
  exact cutAvg_mul_self _

theorem bondAvg_commute {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n - 1) :
    Commute (bondAvg n q i) (bondAvg n q j) := by
  have hi : i < n - 1 := by omega
  rw [bondAvg_of_lt hi, bondAvg_of_lt hj]
  exact cutAvg_comm (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij

theorem bondR_commute {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n - 1) (z w z' w' : ℝ) :
    bondR n q i z w * bondR n q j z' w' = bondR n q j z' w' * bondR n q i z w := by
  unfold bondR
  exact (commute_affine (bondAvg_commute hij hj) _ _ _ _).eq

/-- **The Yang-Baxter equation.** -/
theorem bondR_braid {i : ℕ} (hi : i + 1 < n - 1) (a b d : ℝ) :
    bondR n q i a b * bondR n q (i + 1) a d * bondR n q i b d =
      bondR n q (i + 1) b d * bondR n q i a d * bondR n q (i + 1) a b := by
  have hi' : i < n - 1 := by omega
  have hk : ((q : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  have hc : ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 * ((q : ℝ) ^ 2 + 1) ^ 2 = (q : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hk)
  have hb : bondAvg n q i * bondAvg n q (i + 1) * bondAvg n q i -
        (((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) • bondAvg n q i =
      bondAvg n q (i + 1) * bondAvg n q i * bondAvg n q (i + 1) -
        (((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) • bondAvg n q (i + 1) := by
    rw [bondAvg_of_lt hi', bondAvg_of_lt hi]
    exact cutAvg_braid i hi _ rfl
  unfold bondR
  exact yang_baxter_aux (bondAvg_mul_self hi') (bondAvg_mul_self hi) hb
    (yang_baxter_scalar ((q : ℝ) ^ 2) a b d _ hc)

theorem one_lt_natCast_pow (hq : 2 ≤ q) {k : ℕ} (hk : k ≠ 0) : (1 : ℝ) < (q : ℝ) ^ k := by
  have h : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact one_lt_pow₀ h hk

/-- For parameters with the ratio `q^(2 u)`, `bondR` is a multiple of the kernel of a dressed gate. -/
theorem bondR_eq_smul (hq : 2 ≤ q) (u i : ℕ) (z : ℝ) :
    bondR n q i z ((q : ℝ) ^ (2 * u) * z) =
      (((q : ℝ) ^ (2 * u + 2) - 1) * z) • bondKer n q (swapWeight q u) i := by
  have hD : (q : ℝ) ^ (2 * u + 2) - 1 ≠ 0 := (sub_pos.2 (one_lt_natCast_pow hq (by omega))).ne'
  have hb : swapWeight q u * ((q : ℝ) ^ (2 * u + 2) - 1) = (q : ℝ) ^ (2 * u) - 1 := div_mul_cancel₀ _ hD
  have e1 : ((q : ℝ) ^ (2 * u) * z - z) * ((q : ℝ) ^ 2 + 1) =
      ((q : ℝ) ^ (2 * u + 2) - 1) * z * (((q : ℝ) ^ 2 + 1) * swapWeight q u) := by
    linear_combination (-(z * ((q : ℝ) ^ 2 + 1))) * hb
  have e2 : (q : ℝ) ^ 2 * z - (q : ℝ) ^ (2 * u) * z =
      ((q : ℝ) ^ (2 * u + 2) - 1) * z * (1 - ((q : ℝ) ^ 2 + 1) * swapWeight q u) := by
    linear_combination (z * ((q : ℝ) ^ 2 + 1)) * hb
  unfold bondR bondKer
  rw [e1, e2, smul_add, smul_smul, smul_smul]
  exact add_comm _ _

/-- A dressed gate with `u = 1` has the kernel of a Haar gate. -/
theorem bondKer_one (hq : 2 ≤ q) (i : ℕ) : bondKer n q (swapWeight q 1) i = bondAvg n q i := by
  have hD : (q : ℝ) ^ (2 * 1 + 2) - 1 ≠ 0 := (sub_pos.2 (one_lt_natCast_pow hq (by omega))).ne'
  have hb : swapWeight q 1 * ((q : ℝ) ^ (2 * 1 + 2) - 1) = (q : ℝ) ^ (2 * 1) - 1 := div_mul_cancel₀ _ hD
  have h : ((q : ℝ) ^ 2 + 1) * swapWeight q 1 = 1 := by
    refine mul_right_cancel₀ hD ?_
    linear_combination ((q : ℝ) ^ 2 + 1) * hb
  unfold bondKer
  rw [h, sub_self, zero_smul, one_smul, zero_add]

/-! ## Gates that exchange their parameters -/

/-- The exchange of `i` and `i + 1`. -/
def adjSwap (i w : ℕ) : ℕ := if w = i then i + 1 else if w = i + 1 then i else w

theorem adjSwap_braid (i w : ℕ) :
    adjSwap i (adjSwap (i + 1) (adjSwap i w)) = adjSwap (i + 1) (adjSwap i (adjSwap (i + 1) w)) := by
  unfold adjSwap
  split_ifs <;> omega

theorem adjSwap_comm {i j : ℕ} (h : i + 2 ≤ j) (w : ℕ) : adjSwap i (adjSwap j w) = adjSwap j (adjSwap i w) := by
  unfold adjSwap
  split_ifs <;> omega

/-- Functions of a set of sites that depend on one parameter for each site. -/
abbrev ParFun (n : ℕ) := (ℕ → ℝ) → CutFun n

/-- The gate on the bond `(i, i + 1)` with the parameters of its two sites, which it exchanges. -/
def twistOp (n q i : ℕ) : Function.End (ParFun n) :=
  fun f y => bondR n q i (y i) (y (i + 1)) (f (y ∘ adjSwap i))

theorem twistOp_braid {i : ℕ} (hi : i + 1 < n - 1) :
    twistOp n q i * twistOp n q (i + 1) * twistOp n q i =
      twistOp n q (i + 1) * twistOp n q i * twistOp n q (i + 1) := by
  refine funext fun f => funext fun y => ?_
  change bondR n q i (y i) (y (i + 1))
      (bondR n q (i + 1) ((y ∘ adjSwap i) (i + 1)) ((y ∘ adjSwap i) (i + 1 + 1))
        (bondR n q i (((y ∘ adjSwap i) ∘ adjSwap (i + 1)) i) (((y ∘ adjSwap i) ∘ adjSwap (i + 1)) (i + 1))
          (f (((y ∘ adjSwap i) ∘ adjSwap (i + 1)) ∘ adjSwap i)))) =
    bondR n q (i + 1) (y (i + 1)) (y (i + 1 + 1))
      (bondR n q i ((y ∘ adjSwap (i + 1)) i) ((y ∘ adjSwap (i + 1)) (i + 1))
        (bondR n q (i + 1) (((y ∘ adjSwap (i + 1)) ∘ adjSwap i) (i + 1))
          (((y ∘ adjSwap (i + 1)) ∘ adjSwap i) (i + 1 + 1))
          (f (((y ∘ adjSwap (i + 1)) ∘ adjSwap i) ∘ adjSwap (i + 1)))))
  have p1 : adjSwap i (i + 1) = i := by unfold adjSwap; split_ifs <;> omega
  have p2 : adjSwap i (i + 1 + 1) = i + 1 + 1 := by unfold adjSwap; split_ifs <;> omega
  have p3 : adjSwap i (adjSwap (i + 1) i) = i + 1 := by unfold adjSwap; split_ifs <;> omega
  have p4 : adjSwap i (adjSwap (i + 1) (i + 1)) = i + 1 + 1 := by unfold adjSwap; split_ifs <;> omega
  have p5 : adjSwap (i + 1) i = i := by unfold adjSwap; split_ifs <;> omega
  have p6 : adjSwap (i + 1) (i + 1) = i + 1 + 1 := by unfold adjSwap; split_ifs <;> omega
  have p7 : adjSwap (i + 1) (adjSwap i (i + 1)) = i := by unfold adjSwap; split_ifs <;> omega
  have p8 : adjSwap (i + 1) (adjSwap i (i + 1 + 1)) = i + 1 := by unfold adjSwap; split_ifs <;> omega
  have a1 : (y ∘ adjSwap i) (i + 1) = y i := congrArg y p1
  have a2 : (y ∘ adjSwap i) (i + 1 + 1) = y (i + 1 + 1) := congrArg y p2
  have a3 : ((y ∘ adjSwap i) ∘ adjSwap (i + 1)) i = y (i + 1) := congrArg y p3
  have a4 : ((y ∘ adjSwap i) ∘ adjSwap (i + 1)) (i + 1) = y (i + 1 + 1) := congrArg y p4
  have a5 : (y ∘ adjSwap (i + 1)) i = y i := congrArg y p5
  have a6 : (y ∘ adjSwap (i + 1)) (i + 1) = y (i + 1 + 1) := congrArg y p6
  have a7 : ((y ∘ adjSwap (i + 1)) ∘ adjSwap i) (i + 1) = y i := congrArg y p7
  have a8 : ((y ∘ adjSwap (i + 1)) ∘ adjSwap i) (i + 1 + 1) = y (i + 1) := congrArg y p8
  have hy : ((y ∘ adjSwap i) ∘ adjSwap (i + 1)) ∘ adjSwap i =
      ((y ∘ adjSwap (i + 1)) ∘ adjSwap i) ∘ adjSwap (i + 1) :=
    funext fun w => congrArg y (adjSwap_braid i w)
  rw [a1, a2, a3, a4, a5, a6, a7, a8, hy]
  exact LinearMap.congr_fun (bondR_braid (q := q) hi (y i) (y (i + 1)) (y (i + 1 + 1))) _

theorem twistOp_comm {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n - 1) :
    twistOp n q i * twistOp n q j = twistOp n q j * twistOp n q i := by
  refine funext fun f => funext fun y => ?_
  change bondR n q i (y i) (y (i + 1))
      (bondR n q j ((y ∘ adjSwap i) j) ((y ∘ adjSwap i) (j + 1)) (f ((y ∘ adjSwap i) ∘ adjSwap j))) =
    bondR n q j (y j) (y (j + 1))
      (bondR n q i ((y ∘ adjSwap j) i) ((y ∘ adjSwap j) (i + 1)) (f ((y ∘ adjSwap j) ∘ adjSwap i)))
  have p1 : adjSwap i j = j := by unfold adjSwap; split_ifs <;> omega
  have p2 : adjSwap i (j + 1) = j + 1 := by unfold adjSwap; split_ifs <;> omega
  have p3 : adjSwap j i = i := by unfold adjSwap; split_ifs <;> omega
  have p4 : adjSwap j (i + 1) = i + 1 := by unfold adjSwap; split_ifs <;> omega
  have a1 : (y ∘ adjSwap i) j = y j := congrArg y p1
  have a2 : (y ∘ adjSwap i) (j + 1) = y (j + 1) := congrArg y p2
  have a3 : (y ∘ adjSwap j) i = y i := congrArg y p3
  have a4 : (y ∘ adjSwap j) (i + 1) = y (i + 1) := congrArg y p4
  have hy : (y ∘ adjSwap i) ∘ adjSwap j = (y ∘ adjSwap j) ∘ adjSwap i :=
    funext fun w => congrArg y (adjSwap_comm hij w)
  rw [a1, a2, a3, a4, hy]
  exact LinearMap.congr_fun (bondR_commute (q := q) hij hj (y i) (y (i + 1)) (y j) (y (j + 1))) _

/-! ## One layer -/

/-- The sites after the exchange on all bonds `(i, i + 1)` with `i < k` and `i % 2 = r % 2`. -/
def layerSwap (r k w : ℕ) : ℕ :=
  if w % 2 = r % 2 then (if w < k then w + 1 else w) else (if 1 ≤ w ∧ w ≤ k then w - 1 else w)

/-- The gates of one layer, all with the parameters `y`. -/
def bondLayer (n q r : ℕ) (y : ℕ → ℝ) (i : ℕ) : Module.End ℝ (CutFun n) :=
  if i % 2 = r % 2 then bondR n q i (y i) (y (i + 1)) else 1

theorem wordSeg_twistOp_apply (r k : ℕ) (y : ℕ → ℝ) : ∀ f : ParFun n,
    (wordSeg (parPart (twistOp n q) r) 0 k : Function.End (ParFun n)) f y =
      (wordSeg (bondLayer n q r y) 0 k : Module.End ℝ (CutFun n)) (f (y ∘ layerSwap r k)) := by
  induction k with
  | zero =>
    intro f
    have h : y ∘ layerSwap r 0 = y := by
      refine funext fun w => congrArg y ?_
      unfold layerSwap
      split_ifs <;> omega
    rw [h]
    rfl
  | succ k ih =>
    intro f
    by_cases hk : k % 2 = r % 2
    · have l1 : (wordSeg (parPart (twistOp n q) r) 0 (k + 1) : Function.End (ParFun n)) =
          wordSeg (parPart (twistOp n q) r) 0 k * twistOp n q k := by
        have h : parPart (twistOp n q) r k = twistOp n q k := ite_eq_left hk
        rw [wordSeg_succ, zero_add, h]
      have l2 : (wordSeg (bondLayer n q r y) 0 (k + 1) : Module.End ℝ (CutFun n)) =
          wordSeg (bondLayer n q r y) 0 k * bondR n q k (y k) (y (k + 1)) := by
        have h : bondLayer n q r y k = bondR n q k (y k) (y (k + 1)) := ite_eq_left hk
        rw [wordSeg_succ, zero_add, h]
      have p1 : layerSwap r k k = k := by unfold layerSwap; split_ifs <;> omega
      have p2 : layerSwap r k (k + 1) = k + 1 := by unfold layerSwap; split_ifs <;> omega
      have p3 : ∀ w, layerSwap r k (adjSwap k w) = layerSwap r (k + 1) w := by
        intro w
        unfold layerSwap adjSwap
        split_ifs <;> omega
      have a1 : (y ∘ layerSwap r k) k = y k := congrArg y p1
      have a2 : (y ∘ layerSwap r k) (k + 1) = y (k + 1) := congrArg y p2
      have a3 : (y ∘ layerSwap r k) ∘ adjSwap k = y ∘ layerSwap r (k + 1) := funext fun w => congrArg y (p3 w)
      have h : twistOp n q k f (y ∘ layerSwap r k) =
          bondR n q k (y k) (y (k + 1)) (f (y ∘ layerSwap r (k + 1))) := by
        change bondR n q k ((y ∘ layerSwap r k) k) ((y ∘ layerSwap r k) (k + 1))
          (f ((y ∘ layerSwap r k) ∘ adjSwap k)) = _
        rw [a1, a2, a3]
      rw [l1, l2]
      exact (ih (twistOp n q k f)).trans
        (congrArg (fun v => (wordSeg (bondLayer n q r y) 0 k : Module.End ℝ (CutFun n)) v) h)
    · have l1 : (wordSeg (parPart (twistOp n q) r) 0 (k + 1) : Function.End (ParFun n)) =
          wordSeg (parPart (twistOp n q) r) 0 k := by
        have h : parPart (twistOp n q) r k = 1 := ite_eq_right hk
        rw [wordSeg_succ, zero_add, h, mul_one]
      have l2 : (wordSeg (bondLayer n q r y) 0 (k + 1) : Module.End ℝ (CutFun n)) =
          wordSeg (bondLayer n q r y) 0 k := by
        have h : bondLayer n q r y k = 1 := ite_eq_right hk
        rw [wordSeg_succ, zero_add, h, mul_one]
      have a3 : y ∘ layerSwap r k = y ∘ layerSwap r (k + 1) := by
        refine funext fun w => congrArg y ?_
        unfold layerSwap
        split_ifs <;> omega
      rw [l1, l2, ← a3]
      exact ih f

/-! ## The parameters of the circuit -/

/-- The label of site `x` before layer `t`: the parameter of the site is `q^(2 lineLab)`. -/
def lineLab (n s t x : ℕ) : ℕ :=
  if x % 2 = (s + t) % 2 then max (x + 1 - t) (t - x) else min (x + t + 1) (2 * n - x - t)

/-- The parameter of site `x` before layer `t`. -/
def lineParam (n q s t x : ℕ) : ℝ := if x < n then (q : ℝ) ^ (2 * lineLab n s t x) else 1

theorem lineParam_of_lt {s t x : ℕ} (hx : x < n) : lineParam n q s t x = (q : ℝ) ^ (2 * lineLab n s t x) :=
  ite_eq_left hx

theorem lineParam_ne_zero (hq : 2 ≤ q) (s t x : ℕ) : lineParam n q s t x ≠ 0 := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold lineParam
  split_ifs
  · exact pow_ne_zero _ h
  · exact one_ne_zero

theorem lineParam_zero (s s' : ℕ) : lineParam n q s 0 = lineParam n q s' 0 := by
  refine funext fun x => ?_
  have h : ∀ s, x < n → lineLab n s 0 x = x + 1 := by
    intro s hx
    unfold lineLab
    split_ifs <;> omega
  by_cases hx : x < n
  · rw [lineParam_of_lt hx, lineParam_of_lt hx, h s hx, h s' hx]
  · have e1 : lineParam n q s 0 x = 1 := ite_eq_right hx
    have e2 : lineParam n q s' 0 x = 1 := ite_eq_right hx
    rw [e1, e2]

theorem lineParam_succ {s t i : ℕ} (ht : t < n) (hi : i < n - 1) (hp : i % 2 = (s + t) % 2) :
    lineParam n q s t (i + 1) = (q : ℝ) ^ (2 * crossGap n t i) * lineParam n q s t i := by
  have h : lineLab n s t (i + 1) = lineLab n s t i + crossGap n t i := by
    unfold lineLab crossGap
    rw [ite_eq_right (show ¬ (i + 1) % 2 = (s + t) % 2 by omega), ite_eq_left hp]
    omega
  rw [lineParam_of_lt (show i + 1 < n by omega), lineParam_of_lt (show i < n by omega), h, ← pow_add]
  congr 1
  omega

theorem lineParam_comp {s t : ℕ} (ht : t < n) :
    lineParam n q s t ∘ layerSwap (s + t) (n - 1) = lineParam n q s (t + 1) := by
  refine funext fun x => ?_
  change lineParam n q s t (layerSwap (s + t) (n - 1) x) = lineParam n q s (t + 1) x
  have h1 : layerSwap (s + t) (n - 1) x < n ↔ x < n := by
    unfold layerSwap
    split_ifs <;> omega
  by_cases hx : x < n
  · have h2 : lineLab n s t (layerSwap (s + t) (n - 1) x) = lineLab n s (t + 1) x := by
      by_cases hp : x % 2 = (s + t) % 2
      · by_cases h3 : x < n - 1
        · have h4 : layerSwap (s + t) (n - 1) x = x + 1 := by
            unfold layerSwap
            rw [ite_eq_left hp, ite_eq_left h3]
          rw [h4]
          unfold lineLab
          rw [ite_eq_right (show ¬ (x + 1) % 2 = (s + t) % 2 by omega),
            ite_eq_right (show ¬ x % 2 = (s + (t + 1)) % 2 by omega)]
          omega
        · have h4 : layerSwap (s + t) (n - 1) x = x := by
            unfold layerSwap
            rw [ite_eq_left hp, ite_eq_right h3]
          rw [h4]
          unfold lineLab
          rw [ite_eq_left hp, ite_eq_right (show ¬ x % 2 = (s + (t + 1)) % 2 by omega)]
          omega
      · by_cases h3 : 1 ≤ x ∧ x ≤ n - 1
        · have h4 : layerSwap (s + t) (n - 1) x = x - 1 := by
            unfold layerSwap
            rw [ite_eq_right hp, ite_eq_left h3]
          rw [h4]
          unfold lineLab
          rw [ite_eq_left (show (x - 1) % 2 = (s + t) % 2 by omega),
            ite_eq_left (show x % 2 = (s + (t + 1)) % 2 by omega)]
          omega
        · have h4 : layerSwap (s + t) (n - 1) x = x := by
            unfold layerSwap
            rw [ite_eq_right hp, ite_eq_right h3]
          rw [h4]
          unfold lineLab
          rw [ite_eq_right hp, ite_eq_left (show x % 2 = (s + (t + 1)) % 2 by omega)]
          omega
    rw [lineParam_of_lt (h1.2 hx), lineParam_of_lt hx, h2]
  · have e1 : lineParam n q s t (layerSwap (s + t) (n - 1) x) = 1 := ite_eq_right (mt h1.1 hx)
    have e2 : lineParam n q s (t + 1) x = 1 := ite_eq_right hx
    rw [e1, e2]

/-! ## The kernel of the circuit as a word -/

theorem prod_ofFn_eq_wordSeg {M : Type*} [Monoid M] (g : ℕ → M) (m : ℕ) :
    (List.ofFn fun i : Fin m => g i.1).prod = wordSeg g 0 m := by
  have h1 : ∀ k, ((List.range k).map g).prod = wordSeg g 0 k := by
    intro k
    induction k with
    | zero => simp [wordSeg]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_cons, List.map_nil, List.prod_singleton,
        wordSeg_succ, zero_add]
  rw [← h1, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The factors of `layerKer n q t (r % 2)`. -/
def layerFactor (n q t r i : ℕ) : Module.End ℝ (CutFun n) :=
  if i % 2 = r % 2 then bondKer n q (swapWeight q (crossGap n t i)) i else 1

theorem layerKer_eq_wordSeg (n q t r : ℕ) :
    layerKer n q t (r % 2) = wordSeg (layerFactor n q t r) 0 (n - 1) := by
  have h : ∀ i : Fin (n - 1), (if i.1 % 2 = r % 2 then
      gateKer q (swapWeight q (crossGap n t i.1)) (pathEdge n i) else 1) = layerFactor n q t r i.1 := by
    intro i
    rw [gateKer_eq_bondKer]
    rfl
  rw [← prod_ofFn_eq_wordSeg]
  exact congrArg (fun g : Fin (n - 1) → Module.End ℝ (CutFun n) => (List.ofFn g).prod) (funext h)

/-- The factors of `exactKer n q s`. -/
def exactLayer (n q s t : ℕ) : Module.End ℝ (CutFun n) := layerKer n q t ((s + t) % 2)

theorem exactKer_eq_wordSeg (n q s : ℕ) : exactKer n q s = wordSeg (exactLayer n q s) 0 n :=
  prod_ofFn_eq_wordSeg (exactLayer n q s) n

theorem wordSeg_smul {U V : ℕ → Module.End ℝ (CutFun n)} (k : ℕ)
    (h : ∀ i < k, ∃ N : ℝ, N ≠ 0 ∧ U i = N • V i) : ∃ N : ℝ, N ≠ 0 ∧ wordSeg U 0 k = N • wordSeg V 0 k := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, (one_smul ℝ (1 : Module.End ℝ (CutFun n))).symm⟩
  | succ k ih =>
    obtain ⟨N, hN, h1⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨N', hN', h2⟩ := h k (Nat.lt_succ_self k)
    refine ⟨N * N', mul_ne_zero hN hN', ?_⟩
    rw [wordSeg_succ, wordSeg_succ, zero_add, h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- One layer of parameter gates is, up to a factor, one layer of `exactKer`. -/
theorem braidLayer_twistOp (hq : 2 ≤ q) (s : ℕ) {t : ℕ} (ht : t < n) : ∃ N : ℝ, N ≠ 0 ∧ ∀ f : ParFun n,
    (braidLayer (twistOp n q) (n - 1) (s + t) : Function.End (ParFun n)) f (lineParam n q s t) =
      N • exactLayer n q s t (f (lineParam n q s (t + 1))) := by
  obtain ⟨N, hN, h⟩ : ∃ N : ℝ, N ≠ 0 ∧ wordSeg (bondLayer n q (s + t) (lineParam n q s t)) 0 (n - 1) =
      N • wordSeg (layerFactor n q t (s + t)) 0 (n - 1) := by
    refine wordSeg_smul (n - 1) fun i hi => ?_
    by_cases hp : i % 2 = (s + t) % 2
    · refine ⟨((q : ℝ) ^ (2 * crossGap n t i + 2) - 1) * lineParam n q s t i,
        mul_ne_zero (sub_pos.2 (one_lt_natCast_pow hq (by omega))).ne' (lineParam_ne_zero hq s t i), ?_⟩
      have e1 : bondLayer n q (s + t) (lineParam n q s t) i =
          bondR n q i (lineParam n q s t i) (lineParam n q s t (i + 1)) := ite_eq_left hp
      have e2 : layerFactor n q t (s + t) i = bondKer n q (swapWeight q (crossGap n t i)) i := ite_eq_left hp
      rw [e1, e2, lineParam_succ ht hi hp]
      exact bondR_eq_smul hq _ _ _
    · have e1 : bondLayer n q (s + t) (lineParam n q s t) i = 1 := ite_eq_right hp
      have e2 : layerFactor n q t (s + t) i = 1 := ite_eq_right hp
      refine ⟨1, one_ne_zero, ?_⟩
      rw [e1, e2, one_smul]
  refine ⟨N, hN, fun f => ?_⟩
  unfold exactLayer
  rw [braidLayer_eq_wordSeg, wordSeg_twistOp_apply, h, lineParam_comp ht, layerKer_eq_wordSeg n q t (s + t),
    LinearMap.smul_apply]

theorem braidAlt_twistOp (hq : 2 ≤ q) (s k : ℕ) (hk : k ≤ n) : ∃ N : ℝ, N ≠ 0 ∧ ∀ f : ParFun n,
    (braidAlt (twistOp n q) (n - 1) s k : Function.End (ParFun n)) f (lineParam n q s 0) =
      N • (wordSeg (exactLayer n q s) 0 k : Module.End ℝ (CutFun n)) (f (lineParam n q s k)) := by
  induction k with
  | zero =>
    refine ⟨1, one_ne_zero, fun f => ?_⟩
    rw [braidAlt_zero]
    exact (one_smul ℝ (f (lineParam n q s 0))).symm
  | succ k ih =>
    obtain ⟨N, hN, h1⟩ := ih (by omega)
    obtain ⟨N', hN', h2⟩ := braidLayer_twistOp hq s (show k < n by omega)
    refine ⟨N * N', mul_ne_zero hN hN', fun f => ?_⟩
    have e1 : (wordSeg (exactLayer n q s) 0 (k + 1) : Module.End ℝ (CutFun n)) =
        wordSeg (exactLayer n q s) 0 k * exactLayer n q s k := by rw [wordSeg_succ, zero_add]
    rw [braidAlt_succ, e1, Module.End.mul_apply]
    refine (h1 ((braidLayer (twistOp n q) (n - 1) (s + k) : Function.End (ParFun n)) f)).trans ?_
    rw [h2 f, LinearMap.map_smul, smul_smul]

/-! ## Invariance under one more gate -/

/-- Up to a factor, the kernel of the circuit does not depend on whether the first layer has the even or the odd
bonds. -/
theorem exactKer_succ (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) :
    ∃ N : ℝ, N ≠ 0 ∧ exactKer n q s = N • exactKer n q (s + 1) := by
  obtain ⟨N, hN, h1⟩ := braidAlt_twistOp (n := n) hq s n le_rfl
  obtain ⟨N', hN', h2⟩ := braidAlt_twistOp (n := n) hq (s + 1) n le_rfl
  have hb : braidAlt (twistOp n q) (n - 1) s n = braidAlt (twistOp n q) (n - 1) (s + 1) n := by
    have h := braidAlt_eq_succ (n - 1) (twistOp n q) (fun i hi => twistOp_braid hi)
      (fun i j hij hj => twistOp_comm hij hj) s
    rw [Nat.sub_add_cancel (le_trans one_le_two hn)] at h
    exact h
  refine ⟨N⁻¹ * N', mul_ne_zero (inv_ne_zero hN) hN', LinearMap.ext fun h => ?_⟩
  have e : N • exactKer n q s h = N' • exactKer n q (s + 1) h := by
    have e1 := h1 fun _ => h
    have e2 := h2 fun _ => h
    rw [hb, lineParam_zero s (s + 1)] at e1
    rw [exactKer_eq_wordSeg n q s, exactKer_eq_wordSeg n q (s + 1)]
    exact e1.symm.trans e2
  rw [LinearMap.smul_apply, mul_smul, ← e, inv_smul_smul₀ hN]

/-- The first layer contains a Haar gate on each of its bonds. -/
theorem bondAvg_mul_exactKer (hq : 2 ≤ q) {s i : ℕ} (hi : i < n - 1) (hp : i % 2 = s % 2) :
    bondAvg n q i * exactKer n q s = exactKer n q s := by
  have h0 : bondAvg n q i * exactLayer n q s 0 = exactLayer n q s 0 := by
    unfold exactLayer
    rw [layerKer_eq_wordSeg n q 0 (s + 0)]
    refine wordSeg_absorb hi (bondAvg_mul_self hi) ?_ fun j hj => ?_
    · have h1 : crossGap n 0 i = 1 := by
        unfold crossGap
        omega
      have h2 : layerFactor n q 0 (s + 0) i = bondKer n q (swapWeight q (crossGap n 0 i)) i := ite_eq_left hp
      rw [h2, h1, bondKer_one hq]
    · by_cases hj' : j % 2 = (s + 0) % 2
      · have h2 : layerFactor n q 0 (s + 0) j = bondKer n q (swapWeight q (crossGap n 0 j)) j := ite_eq_left hj'
        have h3 : Commute (bondAvg n q i) (bondAvg n q j) :=
          (bondAvg_commute (show j + 2 ≤ i by omega) hi).symm
        rw [h2]
        unfold bondKer
        exact (commute_affine_right h3 _ _).eq
      · have h2 : layerFactor n q 0 (s + 0) j = 1 := ite_eq_right hj'
        rw [h2, mul_one, one_mul]
  have h1 : exactKer n q s = exactLayer n q s 0 * wordSeg (exactLayer n q s) 1 (n - 1) := by
    have h2 : wordSeg (exactLayer n q s) 0 (1 + (n - 1)) =
        exactLayer n q s 0 * wordSeg (exactLayer n q s) 1 (n - 1) := by
      rw [wordSeg_add (exactLayer n q s) 0 1 (n - 1), zero_add, wordSeg_one]
    rw [← h2, exactKer_eq_wordSeg, show 1 + (n - 1) = n by omega]
  rw [h1, ← mul_assoc, h0]

theorem cutAvg_exactKer (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) (i : Fin (n - 1)) :
    cutAvg q (pathEdge n i) * exactKer n q s = exactKer n q s := by
  have h : bondAvg n q i.1 = cutAvg q (pathEdge n i) := bondAvg_of_lt i.2
  rw [← h]
  by_cases hp : i.1 % 2 = s % 2
  · exact bondAvg_mul_exactKer hq i.2 hp
  · obtain ⟨N, -, hN⟩ := exactKer_succ hq hn s
    rw [hN, mul_smul_comm, bondAvg_mul_exactKer hq i.2 (show i.1 % 2 = (s + 1) % 2 by omega)]

/-! ## The values at `∅` and `univ` -/

theorem prod_ofFn_apply_eq {m : ℕ} (g : Fin m → Module.End ℝ (CutFun n)) (S : Finset (Fin n))
    (hg : ∀ (i : Fin m) (h : CutFun n), g i h S = h S) (h : CutFun n) : (List.ofFn g).prod h S = h S := by
  have key : ∀ l : List (Module.End ℝ (CutFun n)), (∀ L ∈ l, ∀ h : CutFun n, L h S = h S) →
      ∀ h : CutFun n, l.prod h S = h S := by
    intro l
    induction l with
    | nil =>
      intro _ h
      rw [List.prod_nil, Module.End.one_apply]
    | cons L l ih =>
      intro hl h
      rw [List.prod_cons, Module.End.mul_apply, hl L (by simp)]
      exact ih (fun L' hL' => hl L' (List.mem_cons_of_mem _ hL')) h
  refine key _ (fun L hL => ?_) h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hL
  exact hg i

theorem gateKer_of_not_conflict (b : ℝ) {S : Finset (Fin n)} {e : Edge n} (he : ¬ IsConflict S e) (h : CutFun n) :
    gateKer q b e h S = h S := by
  have h1 : gateKer q b e h S =
      (1 - ((q : ℝ) ^ 2 + 1) * b) • h S + (((q : ℝ) ^ 2 + 1) * b) • cutAvg q e h S := rfl
  rw [h1, cutAvg_of_not_conflict h he, ← add_smul, sub_add_cancel, one_smul]

theorem exactKer_of_not_conflict {S : Finset (Fin n)} (hS : ∀ i : Fin (n - 1), ¬ IsConflict S (pathEdge n i))
    (s : ℕ) (h : CutFun n) : exactKer n q s h S = h S := by
  have h1 : ∀ (t r : ℕ) (h : CutFun n), layerKer n q t r h S = h S := by
    intro t r h
    refine prod_ofFn_apply_eq _ S (fun i h => ?_) h
    by_cases hi : i.1 % 2 = r
    · simp only [ite_eq_left hi]
      exact gateKer_of_not_conflict _ (hS i) h
    · simp only [ite_eq_right hi, Module.End.one_apply]
  exact prod_ofFn_apply_eq _ S (fun t h => h1 t.1 _ h) h

theorem exactKer_empty (s : ℕ) (h : Finset (Fin n) → ℂ) : exactKer n q s h ∅ = h ∅ :=
  exactKer_of_not_conflict (fun i => by simp [IsConflict]) s h

theorem exactKer_univ (s : ℕ) (h : Finset (Fin n) → ℂ) : exactKer n q s h Finset.univ = h Finset.univ :=
  exactKer_of_not_conflict (fun i => by simp [IsConflict]) s h

/-! ## Uniqueness of the fixed function -/

/-- If no bond of the chain crosses `S`, then `S` is empty or contains all sites. -/
theorem eq_empty_or_univ_of_not_conflict {S : Finset (Fin n)}
    (hS : ∀ i : Fin (n - 1), ¬ IsConflict S (pathEdge n i)) : S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  refine Or.inr (Finset.eq_univ_iff_forall.2 fun y => ?_)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x.2
  have step : ∀ (k : ℕ) (hk : k < n) (hk' : k + 1 < n), (⟨k, hk⟩ : Fin n) ∈ S ↔ (⟨k + 1, hk'⟩ : Fin n) ∈ S := by
    intro k hk hk'
    have h1 : ¬ (((⟨k, hk⟩ : Fin n) ∈ S ∧ (⟨k + 1, hk'⟩ : Fin n) ∉ S) ∨
        ((⟨k, hk⟩ : Fin n) ∉ S ∧ (⟨k + 1, hk'⟩ : Fin n) ∈ S)) := hS ⟨k, by omega⟩
    tauto
  have all : ∀ (k : ℕ) (hk : k < n), (⟨k, hk⟩ : Fin n) ∈ S ↔ (⟨0, hn⟩ : Fin n) ∈ S := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      exact (step k hk' hk).symm.trans (ih hk')
  exact (all y.1 y.2).2 ((all x.1 x.2).1 hx)

theorem norm_sub_nonpos_of_avg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2 / 5) {a a' u u' v v' : ℂ} (h1 : a = r • (u + v))
    (h2 : a' = r • (u' + v')) (b1 : ‖u - u'‖ ≤ ‖a - a'‖) (b2 : ‖v - v'‖ ≤ ‖a - a'‖) : ‖a - a'‖ ≤ 0 := by
  have e : a - a' = r • ((u - u') + (v - v')) := by
    rw [h1, h2, ← smul_sub, add_sub_add_comm]
  have c1 : ‖a - a'‖ = r * ‖(u - u') + (v - v')‖ := by
    rw [e, norm_smul, Real.norm_of_nonneg hr0]
  have c2 := norm_add_le (u - u') (v - v')
  have c3 : r * ‖(u - u') + (v - v')‖ ≤ 2 / 5 * ‖(u - u') + (v - v')‖ :=
    mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  linarith

/-- **Uniqueness.** A function fixed by the Haar gates on all bonds is determined by its values at `∅` and `univ`: at a
set where the difference of two such functions is largest, the difference is at most `4/5` of its maximum. -/
theorem eq_of_cutAvg_fixed (hq : 2 ≤ q) {h h' : Finset (Fin n) → ℂ}
    (h1 : ∀ i, cutAvg q (pathEdge n i) h = h) (h2 : ∀ i, cutAvg q (pathEdge n i) h' = h')
    (h0 : h ∅ = h' ∅) (hu : h Finset.univ = h' Finset.univ) : h = h' := by
  obtain ⟨S, hS0⟩ := Finite.exists_max fun U : Finset (Fin n) => ‖h U - h' U‖
  have hS : ∀ U : Finset (Fin n), ‖h U - h' U‖ ≤ ‖h S - h' S‖ := hS0
  have hz : ‖h S - h' S‖ ≤ 0 := by
    by_cases h3 : ∃ i : Fin (n - 1), IsConflict S (pathEdge n i)
    · obtain ⟨i, hi⟩ := h3
      have hr0 : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
      have hr : (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 := by
        have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have h4 : 0 ≤ (2 * (q : ℝ) - 1) * ((q : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [h4]
      have a1 : h S = _ := (congrFun (h1 i) S).symm.trans (cutAvg_of_conflict h hi)
      have a2 : h' S = _ := (congrFun (h2 i) S).symm.trans (cutAvg_of_conflict h' hi)
      exact norm_sub_nonpos_of_avg hr0 hr a1 a2 (hS _) (hS _)
    · have h4 : h S - h' S = 0 := by
        rcases eq_empty_or_univ_of_not_conflict fun i hi => h3 ⟨i, hi⟩ with h5 | h5
        · rw [h5, h0, sub_self]
        · rw [h5, hu, sub_self]
      have h5 : ‖h S - h' S‖ = 0 := by rw [h4, norm_zero]
      exact h5.le
  exact funext fun U => sub_eq_zero.1 (norm_le_zero_iff.1 ((hS U).trans hz))

end StrongKDesign
