import Designs.Graphs.GridDBrick
import Designs.TwoCopies.SupportCoupling.Coupling
import Misc.Designs.Sharpenings.GridStrongRel.Statement
import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# Folding a large grid onto a small one

A line of `L'` sites is folded onto a line of `L` sites with `L' ≡ L (mod 2)` by reflections at the sides of the small
line. The fold sends each layer of the brickwork on the large grid to the same layer on the small grid; a gate that
crosses a reflection line collapses to one site. Start the support chains on the two grids at a site and at its image.
Then the image of the support on the large grid dominates the support on the small grid, in law and for increasing
events. A support that is one site has one site as its image, so the probability to be on one site at the end is at most
the one on the small grid.

One fold respects only one of the two sides of the large line. On the large grid the support stays in a box around its
start, which meets at most one of the two sides in each direction, and the fold is chosen for this side.

## Main results

* `suppMap_union_off`, `suppEx_front`: gates do not see sites that they do not touch, and a gate disjoint from the gates
  before it in the list may be moved to the front.
* `suppEx_layer_le`: one layer, for a map `f` that sends the layer `M'` to the layer `M` (`Fits`).
* `exists_fold`: the fold, for the box of radius `R` around a given site, if `2 R + 4 ≤ L'`.
* `siteProb_le`: `siteProb q D σ L' t ≤ siteProb q D σ L t` if `4 D t + 4 ≤ L'` and `L' ≡ L (mod 2)`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open Graphical
open StrongDesign (brickLayer brickwork GateDisjoint suppKernel)
open GridWeak (dg st box_mono mem_box_of_adj dg_equiv dg_lt dg_ext dg_st_self dg_st_ne exists_gate of_gate)
open StrongKDesign (siteProb)

variable {n : ℕ}

/-! ## One gate -/

theorem mem_gateS_ne (e : Edge n) (mk : Mark) (T : Finset (Fin n)) {x : Fin n} (h1 : x ≠ e.1.1)
    (h2 : x ≠ e.1.2) : x ∈ gateS e mk T ↔ x ∈ T := mem_setPair_of_ne _ _ _ _ h1 h2

private theorem mem_gateS_fst (e : Edge n) (mk : Mark) (T : Finset (Fin n)) :
    e.1.1 ∈ gateS e mk T ↔ (suppOut mk (bits e T)).1 = true := mem_setPair_fst _ _ _ _

private theorem mem_gateS_snd (e : Edge n) (mk : Mark) (T : Finset (Fin n)) :
    e.1.2 ∈ gateS e mk T ↔ (suppOut mk (bits e T)).2 = true := mem_setPair_snd _ _ _ _

/-- The three outcomes of a gate that meets the support. -/
private theorem gateS_of_meets {e : Edge n} {T : Finset (Fin n)} (h : e.1.1 ∈ T ∨ e.1.2 ∈ T) :
    gateS e 0 T = rest e T ∪ {e.1.1, e.1.2} ∧ gateS e 1 T = rest e T ∪ {e.1.1} ∧
      gateS e 2 T = rest e T ∪ {e.1.2} := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [gateS, setPair_eq_iff] <;>
    refine ⟨(by ext x; simp only [rest, mem_filter, mem_union, mem_insert, mem_singleton]; tauto), ?_, ?_⟩ <;>
    simp [suppOut, bits, h, rest, e.2, Ne.symm e.2]

private theorem gateS_end_mem {e : Edge n} (mk : Mark) {T : Finset (Fin n)} (h : e.1.1 ∈ T ∨ e.1.2 ∈ T) :
    e.1.1 ∈ gateS e mk T ∨ e.1.2 ∈ gateS e mk T := by
  fin_cases mk
  · exact Or.inl (by simpa [gateS, mem_setPair_fst, suppOut, bits] using h)
  · exact Or.inl (by simpa [gateS, mem_setPair_fst, suppOut, bits] using h)
  · exact Or.inr (by simpa [gateS, mem_setPair_snd, suppOut, bits] using h)

private theorem gateS_union_off {e : Edge n} {E : Finset (Fin n)} (h1 : e.1.1 ∉ E) (h2 : e.1.2 ∉ E) (mk : Mark)
    (T : Finset (Fin n)) : gateS e mk (T ∪ E) = gateS e mk T ∪ E := by
  have hb : bits e (T ∪ E) = bits e T := by simp only [bits, mem_union, h1, h2, or_false]
  ext x
  by_cases hx : x = e.1.1
  · simp only [hx, mem_union, mem_gateS_fst, hb, h1, or_false]
  by_cases hy : x = e.1.2
  · simp only [hy, mem_union, mem_gateS_snd, hb, h2, or_false]
  rw [mem_union, mem_gateS_ne e mk _ hx hy, mem_gateS_ne e mk _ hx hy, mem_union]

theorem gateS_comm {e f : Edge n} (h : GateDisjoint e f) (mk mk' : Mark) (T : Finset (Fin n)) :
    gateS e mk (gateS f mk' T) = gateS f mk' (gateS e mk T) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b1 : bits e (gateS f mk' T) = bits e T := by
    simp only [bits, mem_gateS_ne f mk' T h1 h2, mem_gateS_ne f mk' T h3 h4]
  have b2 : bits f (gateS e mk T) = bits f T := by
    simp only [bits, mem_gateS_ne e mk T h1.symm h3.symm, mem_gateS_ne e mk T h2.symm h4.symm]
  ext x
  by_cases x1 : x = e.1.1
  · rw [x1, mem_gateS_ne f mk' (gateS e mk T) h1 h2, mem_gateS_fst, mem_gateS_fst, b1]
  by_cases x2 : x = e.1.2
  · rw [x2, mem_gateS_ne f mk' (gateS e mk T) h3 h4, mem_gateS_snd, mem_gateS_snd, b1]
  by_cases x3 : x = f.1.1
  · rw [x3, mem_gateS_ne e mk (gateS f mk' T) h1.symm h3.symm, mem_gateS_fst, mem_gateS_fst, b2]
  by_cases x4 : x = f.1.2
  · rw [x4, mem_gateS_ne e mk (gateS f mk' T) h2.symm h4.symm, mem_gateS_snd, mem_gateS_snd, b2]
  rw [mem_gateS_ne e mk (gateS f mk' T) x1 x2, mem_gateS_ne f mk' T x3 x4,
    mem_gateS_ne f mk' (gateS e mk T) x3 x4, mem_gateS_ne e mk T x1 x2]

/-! ## The maps of a gate list -/

/-- Induction over the gates, the last one first, for the maps that occur in `suppEx`. -/
theorem suppMap_ind {P : List (Edge n) → (Finset (Fin n) → Finset (Fin n)) → Prop} (h0 : P [] id)
    (h1 : ∀ e S φ mk, P S φ → P (e :: S) (gateS e mk ∘ φ)) :
    ∀ (S : List (Edge n)) (m : Fin S.length → Mark), P S (suppMap S.get m)
  | [], _ => h0
  | e :: S, m => by
    have h := h1 e S (suppMap S.get fun k => m k.succ) (m (0 : Fin (S.length + 1)))
      (suppMap_ind (P := P) h0 h1 S fun k => m k.succ)
    exact h

private theorem mem_suppMap_off {x : Fin n} {S : List (Edge n)} (h : ∀ e ∈ S, x ≠ e.1.1 ∧ x ≠ e.1.2)
    (m : Fin S.length → Mark) (B : Finset (Fin n)) : x ∈ suppMap S.get m B ↔ x ∈ B := by
  refine suppMap_ind (P := fun S φ => (∀ e ∈ S, x ≠ e.1.1 ∧ x ≠ e.1.2) → (x ∈ φ B ↔ x ∈ B)) (fun _ => Iff.rfl)
    (fun e S φ mk ih hS => ?_) S m h
  have he := hS e List.mem_cons_self
  exact (mem_gateS_ne e mk (φ B) he.1 he.2).trans (ih fun g hg => hS g (List.mem_cons_of_mem _ hg))

/-- A gate list does not see sites that it does not touch. -/
theorem suppMap_union_off {S : List (Edge n)} {E : Finset (Fin n)} (h : ∀ e ∈ S, e.1.1 ∉ E ∧ e.1.2 ∉ E)
    (m : Fin S.length → Mark) (B : Finset (Fin n)) : suppMap S.get m (B ∪ E) = suppMap S.get m B ∪ E := by
  refine suppMap_ind (P := fun S φ => (∀ e ∈ S, e.1.1 ∉ E ∧ e.1.2 ∉ E) → φ (B ∪ E) = φ B ∪ E) (fun _ => rfl)
    (fun e S φ mk ih hS => ?_) S m h
  have he := hS e List.mem_cons_self
  show gateS e mk (φ (B ∪ E)) = gateS e mk (φ B) ∪ E
  rw [ih fun g hg => hS g (List.mem_cons_of_mem _ hg)]
  exact gateS_union_off he.1 he.2 mk (φ B)

theorem suppEx_mono_marks {q : ℕ} (hq : 1 ≤ q) {S : List (Edge n)}
    {F G : (Finset (Fin n) → Finset (Fin n)) → ℝ}
    (h : ∀ m : Fin S.length → Mark, F (suppMap S.get m) ≤ G (suppMap S.get m)) : suppEx q S F ≤ suppEx q S G :=
  markEx_mono hq h

private theorem suppEx_cons_three (q : ℕ) (e : Edge n) (S : List (Edge n))
    (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (e :: S) F = coefA q * suppEx q S (fun φ => F (gateS e 0 ∘ φ)) +
      coefB q * suppEx q S (fun φ => F (gateS e 1 ∘ φ)) + coefB q * suppEx q S (fun φ => F (gateS e 2 ∘ φ)) := by
  rw [suppEx_cons, Fin.sum_univ_three]
  rfl

/-- A gate that is disjoint from the gates before it in the list may be moved to the front. -/
theorem suppEx_front {q : ℕ} {M₁ M₂ : List (Edge n)} {e : Edge n} (h : ∀ f ∈ M₁, GateDisjoint e f)
    (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (M₁ ++ e :: M₂) F = suppEx q (e :: (M₁ ++ M₂)) F := by
  induction M₁ generalizing F with
  | nil => rfl
  | cons f M₁ ih =>
    have hf := h f List.mem_cons_self
    have ih' : ∀ G : (Finset (Fin n) → Finset (Fin n)) → ℝ,
        suppEx q (M₁ ++ e :: M₂) G = ∑ mk, wt q mk * suppEx q (M₁ ++ M₂) fun φ => G (gateS e mk ∘ φ) := fun G =>
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) G).trans (suppEx_cons q e (M₁ ++ M₂) G)
    have hc : ∀ (mk mk' : Mark) (φ : Finset (Fin n) → Finset (Fin n)),
        gateS f mk' ∘ gateS e mk ∘ φ = gateS e mk ∘ gateS f mk' ∘ φ := fun mk mk' φ =>
      funext fun T => (gateS_comm hf mk mk' (φ T)).symm
    calc suppEx q (f :: M₁ ++ e :: M₂) F
        = ∑ mk', wt q mk' * ∑ mk, wt q mk * suppEx q (M₁ ++ M₂) fun φ => F (gateS f mk' ∘ gateS e mk ∘ φ) := by
          rw [List.cons_append, suppEx_cons]
          exact sum_congr rfl fun mk' _ => congrArg (wt q mk' * ·) (ih' fun φ => F (gateS f mk' ∘ φ))
      _ = ∑ mk, wt q mk * ∑ mk', wt q mk' * suppEx q (M₁ ++ M₂) fun φ => F (gateS e mk ∘ gateS f mk' ∘ φ) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun mk _ => sum_congr rfl fun mk' _ => ?_
          simp only [hc mk mk']
          ring
      _ = suppEx q (e :: (f :: M₁ ++ M₂)) F := by
          rw [suppEx_cons]
          exact sum_congr rfl fun mk _ => congrArg (wt q mk * ·)
            (suppEx_cons q f (M₁ ++ M₂) fun φ => F (gateS e mk ∘ φ)).symm

/-! ## Mates -/

/-- `u` and `v` are the two ends of a gate of `M`. -/
def Mate (M : List (Edge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ M, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

/-- At the site `u` the map `f` sends the layer `M'` to the layer `M`; a gate may collapse to one site. -/
def Fits {n' n : ℕ} (M' : List (Edge n')) (M : List (Edge n)) (f : Fin n' → Fin n) (u : Fin n') : Prop :=
  (∀ v, Mate M' u v → f v = f u ∨ Mate M (f u) (f v)) ∧ ∀ w, Mate M (f u) w → ∃ v, Mate M' u v ∧ f v = w

theorem Mate.mono {S S' : List (Edge n)} {u v : Fin n} (h : Mate S u v) (hS : ∀ x ∈ S, x ∈ S') : Mate S' u v := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hS x hx, h⟩

/-- A site that is not on `e` has its mate in the rest of the list. -/
theorem Mate.drop {S S' : List (Edge n)} {e : Edge n} {u v : Fin n} (h : Mate S u v)
    (hS : ∀ x ∈ S, x = e ∨ x ∈ S') (h1 : u ≠ e.1.1) (h2 : u ≠ e.1.2) : Mate S' u v := by
  obtain ⟨x, hx, h⟩ := h
  rcases hS x hx with hxe | hx'
  · rw [hxe] at h
    rcases h with h | h
    · exact absurd h.1.symm h1
    · exact absurd h.2.symm h2
  · exact ⟨x, hx', h⟩

theorem Mate.not_end {S : List (Edge n)} {e : Edge n} {u v : Fin n} (h : Mate S u v)
    (hS : ∀ g ∈ S, GateDisjoint e g) : v ≠ e.1.1 ∧ v ≠ e.1.2 := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨d1, d2, d3, d4⟩ := hS g hg
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · rw [← h]
    exact ⟨d2.symm, d4.symm⟩
  · rw [← h]
    exact ⟨d1.symm, d3.symm⟩

theorem Fits.tail {n' : ℕ} {M' : List (Edge n')} {M : List (Edge n)} {e : Edge n} {f : Fin n' → Fin n} {u : Fin n'}
    (h : Fits M' (e :: M) f u) (h1 : f u ≠ e.1.1) (h2 : f u ≠ e.1.2) : Fits M' M f u :=
  ⟨fun v hv => (h.1 v hv).imp_right fun h' => h'.drop (fun _ hx => List.mem_cons.1 hx) h1 h2,
    fun w hw => h.2 w (hw.mono fun _ hx => List.mem_cons_of_mem _ hx)⟩

theorem Fits.front {n' : ℕ} {M' R : List (Edge n')} {M : List (Edge n)} {e : Edge n'} {f : Fin n' → Fin n}
    {u : Fin n'} (h : Fits M' M f u) (hR : ∀ x ∈ R, x ∈ M') (hM : ∀ x ∈ M', x = e ∨ x ∈ R) (h1 : u ≠ e.1.1)
    (h2 : u ≠ e.1.2) : Fits R M f u := by
  refine ⟨fun v hv => h.1 v (hv.mono hR), fun w hw => ?_⟩
  obtain ⟨v, hv, hvw⟩ := h.2 w hw
  exact ⟨v, hv.drop hM h1 h2, hvw⟩

theorem Fits.reverse {n' : ℕ} {M' : List (Edge n')} {M : List (Edge n)} {f : Fin n' → Fin n} {u : Fin n'}
    (h : Fits M' M f u) : Fits M'.reverse M.reverse f u := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · exact (h.1 v (hv.mono fun _ hx => List.mem_reverse.1 hx)).imp_right fun h' =>
      h'.mono fun _ hx => List.mem_reverse.2 hx
  · obtain ⟨v, hv, hvw⟩ := h.2 w (hw.mono fun _ hx => List.mem_reverse.1 hx)
    exact ⟨v, hv.mono fun _ hx => List.mem_reverse.2 hx, hvw⟩

/-- After a layer, an occupied site or its mate is occupied. -/
private theorem exists_mate_mem {S : List (Edge n)} (hS : S.Pairwise GateDisjoint) (m : Fin S.length → Mark)
    {A : Finset (Fin n)} {u : Fin n} (hu : u ∈ A) : ∃ v, (v = u ∨ Mate S u v) ∧ v ∈ suppMap S.get m A := by
  refine suppMap_ind (P := fun S φ => S.Pairwise GateDisjoint → ∃ v, (v = u ∨ Mate S u v) ∧ v ∈ φ A)
    (fun _ => ⟨u, Or.inl rfl, hu⟩) (fun e S φ mk ih hS => ?_) S m hS
  obtain ⟨hS1, hS2⟩ := List.pairwise_cons.1 hS
  obtain ⟨v, hv, hvA⟩ := ih hS2
  by_cases he : v = e.1.1 ∨ v = e.1.2
  · have hvu : v = u := hv.resolve_right fun h => he.elim (h.not_end hS1).1 (h.not_end hS1).2
    have hm : e.1.1 ∈ φ A ∨ e.1.2 ∈ φ A := by
      rcases he with he | he
      · exact Or.inl (by rwa [he] at hvA)
      · exact Or.inr (by rwa [he] at hvA)
    rcases gateS_end_mem mk hm with h | h
    · refine ⟨e.1.1, ?_, h⟩
      rcases he with he | he
      · exact Or.inl (he.symm.trans hvu)
      · exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨rfl, he.symm.trans hvu⟩⟩
    · refine ⟨e.1.2, ?_, h⟩
      rcases he with he | he
      · exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨he.symm.trans hvu, rfl⟩⟩
      · exact Or.inl (he.symm.trans hvu)
  · exact ⟨v, hv.imp_right fun h => h.mono fun _ hx => List.mem_cons_of_mem _ hx,
      (mem_gateS_ne e mk (φ A) (fun h => he (Or.inl h)) fun h => he (Or.inr h)).2 hvA⟩

/-! ## One layer -/

/-- On the target, a gate that does not meet the support is not needed. -/
private theorem suppEx_miss_le {q : ℕ} (hq : 1 ≤ q) {e : Edge n} {N : List (Edge n)}
    (hN : ∀ h ∈ N, GateDisjoint e h) {B : Finset (Fin n)} (h1 : e.1.1 ∉ B) (h2 : e.1.2 ∉ B)
    {g : Finset (Fin n) → ℝ} (hg : Antitone g) :
    suppEx q N (fun φ => g (φ B)) ≤ suppEx q (e :: N) (fun φ => g (φ B)) := by
  have key : ∀ (mk : Mark) (m : Fin N.length → Mark), gateS e mk (suppMap N.get m B) ⊆ suppMap N.get m B := by
    intro mk m
    have hno : ¬(e.1.1 ∈ suppMap N.get m B ∨ e.1.2 ∈ suppMap N.get m B) := by
      rintro (h | h)
      · exact h1 ((mem_suppMap_off (fun h hh => ⟨(hN h hh).1, (hN h hh).2.1⟩) m B).1 h)
      · exact h2 ((mem_suppMap_off (fun h hh => ⟨(hN h hh).2.2.1, (hN h hh).2.2.2⟩) m B).1 h)
    have h := gateS_subset e mk (suppMap N.get m B)
    rw [lcStep_neg hno] at h
    exact h
  have h3 : ∀ mk : Mark, suppEx q N (fun φ => g (φ B)) ≤ suppEx q N (fun φ => g ((gateS e mk ∘ φ) B)) := fun mk =>
    suppEx_mono_marks hq fun m => hg (key mk m)
  have h4 : suppEx q N (fun φ => g (φ B)) = ∑ mk, wt q mk * suppEx q N (fun φ => g (φ B)) := by
    rw [← sum_mul, sum_wt, one_mul]
  rw [suppEx_cons, h4]
  exact sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h3 mk) (wt_nonneg hq mk)

/-- On the source, a gate `e` that meets the support: its three outcomes. -/
private theorem source_split {q n' : ℕ} (hq : 1 ≤ q) {e : Edge n'} {R : List (Edge n')}
    (hR : ∀ h ∈ R, GateDisjoint e h) (f : Fin n' → Fin n) {A A₀ : Finset (Fin n')} (hA : A₀ ⊆ A) (h1 : e.1.1 ∉ A₀)
    (h2 : e.1.2 ∉ A₀) (hm : e.1.1 ∈ A ∨ e.1.2 ∈ A) {g : Finset (Fin n) → ℝ} (hg : Antitone g) :
    suppEx q (e :: R) (fun φ => g ((φ A).image f)) ≤
      coefA q * suppEx q R (fun φ => g ((φ A₀).image f ∪ {f e.1.1, f e.1.2})) +
        coefB q * suppEx q R (fun φ => g ((φ A₀).image f ∪ {f e.1.1})) +
        coefB q * suppEx q R (fun φ => g ((φ A₀).image f ∪ {f e.1.2})) := by
  have off1 : ∀ h ∈ R, e.1.1 ≠ h.1.1 ∧ e.1.1 ≠ h.1.2 := fun h hh => ⟨(hR h hh).1, (hR h hh).2.1⟩
  have off2 : ∀ h ∈ R, e.1.2 ≠ h.1.1 ∧ e.1.2 ≠ h.1.2 := fun h hh => ⟨(hR h hh).2.2.1, (hR h hh).2.2.2⟩
  have hmm : ∀ m : Fin R.length → Mark, e.1.1 ∈ suppMap R.get m A ∨ e.1.2 ∈ suppMap R.get m A := fun m =>
    hm.imp (mem_suppMap_off off1 m A).2 (mem_suppMap_off off2 m A).2
  have key : ∀ (m : Fin R.length → Mark) (mk : Mark) (O : Finset (Fin n')) (P : Finset (Fin n)),
      gateS e mk (suppMap R.get m A) = rest e (suppMap R.get m A) ∪ O → O.image f = P →
      g ((gateS e mk (suppMap R.get m A)).image f) ≤ g ((suppMap R.get m A₀).image f ∪ P) := by
    intro m mk O P hO hP
    rw [hO, ← hP, ← image_union]
    refine hg (image_subset_image (union_subset_union (fun y hy => ?_) subset_rfl))
    have hy1 : y ≠ e.1.1 := fun h => h1 ((mem_suppMap_off off1 m A₀).1 (h ▸ hy))
    have hy2 : y ≠ e.1.2 := fun h => h2 ((mem_suppMap_off off2 m A₀).1 (h ▸ hy))
    exact mem_filter.2 ⟨suppMap_mono R.get m hA hy, hy1, hy2⟩
  rw [suppEx_cons_three]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefA_nonneg hq))
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefB_nonneg q)))
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefB_nonneg q))
  · exact key m 0 _ _ (gateS_of_meets (hmm m)).1 (by rw [image_insert, image_singleton])
  · exact key m 1 _ _ (gateS_of_meets (hmm m)).2.1 (by rw [image_singleton])
  · exact key m 2 _ _ (gateS_of_meets (hmm m)).2.2 (by rw [image_singleton])

/-- On the target, a gate `e` that meets the support: its three outcomes. -/
private theorem target_split {q : ℕ} (hq : 1 ≤ q) {e : Edge n} {N : List (Edge n)}
    (hN : ∀ h ∈ N, GateDisjoint e h) {B B₀ : Finset (Fin n)} (hB : B ⊆ B₀ ∪ {e.1.1, e.1.2})
    (hm : e.1.1 ∈ B ∨ e.1.2 ∈ B) {g : Finset (Fin n) → ℝ} (hg : Antitone g) :
    coefA q * suppEx q N (fun φ => g (φ B₀ ∪ {e.1.1, e.1.2})) + coefB q * suppEx q N (fun φ => g (φ B₀ ∪ {e.1.1})) +
        coefB q * suppEx q N (fun φ => g (φ B₀ ∪ {e.1.2})) ≤
      suppEx q (e :: N) (fun φ => g (φ B)) := by
  have hmm : ∀ m : Fin N.length → Mark, e.1.1 ∈ suppMap N.get m B ∨ e.1.2 ∈ suppMap N.get m B := fun m =>
    hm.imp (mem_suppMap_off (fun h hh => ⟨(hN h hh).1, (hN h hh).2.1⟩) m B).2
      (mem_suppMap_off (fun h hh => ⟨(hN h hh).2.2.1, (hN h hh).2.2.2⟩) m B).2
  have hoff : ∀ h ∈ N, h.1.1 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) ∧ h.1.2 ∉ ({e.1.1, e.1.2} : Finset (Fin n)) := by
    intro h hh
    obtain ⟨d1, d2, d3, d4⟩ := hN h hh
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨⟨d1.symm, d3.symm⟩, d2.symm, d4.symm⟩
  have key : ∀ (m : Fin N.length → Mark) (mk : Mark) (O : Finset (Fin n)),
      gateS e mk (suppMap N.get m B) = rest e (suppMap N.get m B) ∪ O →
      g (suppMap N.get m B₀ ∪ O) ≤ g (gateS e mk (suppMap N.get m B)) := by
    intro m mk O hO
    have hsub : suppMap N.get m B ⊆ suppMap N.get m B₀ ∪ {e.1.1, e.1.2} := by
      rw [← suppMap_union_off hoff m B₀]
      exact suppMap_mono N.get m hB
    rw [hO]
    refine hg (union_subset_union (fun y hy => ?_) subset_rfl)
    obtain ⟨hy1, hy2, hy3⟩ := mem_filter.1 hy
    rcases mem_union.1 (hsub hy1) with h | h
    · exact h
    · rcases mem_insert.1 h with h | h
      · exact absurd h hy2
      · exact absurd (mem_singleton.1 h) hy3
  rw [suppEx_cons_three]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefA_nonneg hq))
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefB_nonneg q)))
    (mul_le_mul_of_nonneg_left (suppEx_mono_marks hq fun m => ?_) (coefB_nonneg q))
  · exact key m 0 _ (gateS_of_meets (hmm m)).1
  · exact key m 1 _ (gateS_of_meets (hmm m)).2.1
  · exact key m 2 _ (gateS_of_meets (hmm m)).2.2

/-- A gate of the target layer that meets the image of `A` is the image of a gate of the source layer that meets
`A`. -/
private theorem exists_gate_above {n' : ℕ} {M' : List (Edge n')} {N : List (Edge n)} {e : Edge n}
    {f : Fin n' → Fin n} {A : Finset (Fin n')} (hf : ∀ u ∈ A, Fits M' (e :: N) f u) {u : Fin n'} (hu : u ∈ A)
    (h : f u = e.1.1 ∨ f u = e.1.2) : ∃ e' ∈ M', (e'.1.1 ∈ A ∨ e'.1.2 ∈ A) ∧
      ((f e'.1.1 = e.1.1 ∧ f e'.1.2 = e.1.2) ∨ (f e'.1.1 = e.1.2 ∧ f e'.1.2 = e.1.1)) := by
  rcases h with h | h
  · obtain ⟨v, ⟨e', he', hv⟩, hw⟩ := (hf u hu).2 e.1.2 ⟨e, List.mem_cons_self, Or.inl ⟨h.symm, rfl⟩⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e', he', Or.inl (by rw [h1]; exact hu), Or.inl ⟨by rw [h1, h], by rw [h2, hw]⟩⟩
    · exact ⟨e', he', Or.inr (by rw [h2]; exact hu), Or.inr ⟨by rw [h1, hw], by rw [h2, h]⟩⟩
  · obtain ⟨v, ⟨e', he', hv⟩, hw⟩ := (hf u hu).2 e.1.1 ⟨e, List.mem_cons_self, Or.inr ⟨rfl, h.symm⟩⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e', he', Or.inl (by rw [h1]; exact hu), Or.inr ⟨by rw [h1, h], by rw [h2, hw]⟩⟩
    · exact ⟨e', he', Or.inr (by rw [h2]; exact hu), Or.inl ⟨by rw [h1, hw], by rw [h2, h]⟩⟩

/-- **One layer.** The image of the support on the source grid dominates the support on the target grid. -/
theorem suppEx_layer_le {q n' n : ℕ} (hq : 1 ≤ q) {M : List (Edge n)} (hM : M.Pairwise GateDisjoint)
    {M' : List (Edge n')} (hM' : M'.Pairwise GateDisjoint) (f : Fin n' → Fin n) {A : Finset (Fin n')}
    (hf : ∀ u ∈ A, Fits M' M f u) {g : Finset (Fin n) → ℝ} (hg : Antitone g) :
    suppEx q M' (fun φ => g ((φ A).image f)) ≤ suppEx q M (fun φ => g (φ (A.image f))) := by
  induction M generalizing M' A g with
  | nil =>
    have h1 : suppEx q M' (fun φ => g ((φ A).image f)) ≤ suppEx q M' (fun _ => g (A.image f)) := by
      refine suppEx_mono_marks hq fun m =>
        hg (show A.image f ⊆ (suppMap M'.get m A).image f from fun y hy => ?_)
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      obtain ⟨v, hv, hvA⟩ := exists_mate_mem hM' m hu
      refine mem_image.2 ⟨v, hvA, ?_⟩
      rcases hv with hv | hv
      · rw [hv]
      · rcases (hf u hu).1 v hv with h | ⟨e, he, -⟩
        · exact h
        · exact absurd he List.not_mem_nil
    rw [suppEx_const] at h1
    rw [suppEx_nil]
    exact h1
  | cons e N ih =>
    obtain ⟨hN1, hN2⟩ := List.pairwise_cons.1 hM
    by_cases hc : ∃ u ∈ A, f u = e.1.1 ∨ f u = e.1.2
    · obtain ⟨u, hu, hue⟩ := hc
      obtain ⟨e', he', hm, ho⟩ := exists_gate_above hf hu hue
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he'
      obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 hM'
      obtain ⟨p4, p5⟩ := List.pairwise_cons.1 p2
      have hd1 : ∀ h ∈ l₁, GateDisjoint e' h := fun h hh => gateDisjoint_symm (p3 h hh e' List.mem_cons_self)
      have hd : ∀ h ∈ l₁ ++ l₂, GateDisjoint e' h := fun h hh => (List.mem_append.1 hh).elim (hd1 h) (p4 h)
      have hR : (l₁ ++ l₂).Pairwise GateDisjoint :=
        List.pairwise_append.2 ⟨p1, p5, fun a ha b hb => p3 a ha b (List.mem_cons_of_mem _ hb)⟩
      obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (Fin n'), A₀ = A.filter fun a => f a ≠ e.1.1 ∧ f a ≠ e.1.2 := ⟨_, rfl⟩
      have hmem : ∀ a, a ∈ A₀ ↔ a ∈ A ∧ f a ≠ e.1.1 ∧ f a ≠ e.1.2 := fun a => by rw [hA₀, mem_filter]
      have hn1 : e'.1.1 ∉ A₀ := fun h => by
        have h' := ((hmem _).1 h).2
        rcases ho with ho | ho
        · exact h'.1 ho.1
        · exact h'.2 ho.1
      have hn2 : e'.1.2 ∉ A₀ := fun h => by
        have h' := ((hmem _).1 h).2
        rcases ho with ho | ho
        · exact h'.2 ho.2
        · exact h'.1 ho.2
      have hfits : ∀ a ∈ A₀, Fits (l₁ ++ l₂) N f a := fun a ha => by
        obtain ⟨ha1, ha2, ha3⟩ := (hmem a).1 ha
        refine ((hf a ha1).tail ha2 ha3).front (e := e') (fun x hx => ?_) (fun x hx => ?_)
          (fun h => hn1 (h ▸ ha)) (fun h => hn2 (h ▸ ha))
        · rcases List.mem_append.1 hx with h | h
          · exact List.mem_append.2 (Or.inl h)
          · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
        · rcases List.mem_append.1 hx with h | h
          · exact Or.inr (List.mem_append.2 (Or.inl h))
          · exact (List.mem_cons.1 h).imp_right fun h => List.mem_append.2 (Or.inr h)
      have hX : ∀ O : Finset (Fin n), suppEx q (l₁ ++ l₂) (fun φ => g ((φ A₀).image f ∪ O)) ≤
          suppEx q N (fun φ => g (φ (A₀.image f) ∪ O)) := fun O =>
        ih hN2 hR hfits (show Antitone fun Z : Finset (Fin n) => g (Z ∪ O) from
          fun a b hab => hg (union_subset_union hab subset_rfl))
      have hB : A.image f ⊆ A₀.image f ∪ {e.1.1, e.1.2} := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
        by_cases h1 : f a = e.1.1
        · exact mem_union_right _ (mem_insert.2 (Or.inl h1))
        by_cases h2 : f a = e.1.2
        · exact mem_union_right _ (mem_insert.2 (Or.inr (mem_singleton.2 h2)))
        exact mem_union_left _ (mem_image.2 ⟨a, (hmem a).2 ⟨ha, h1, h2⟩, rfl⟩)
      have hBm : e.1.1 ∈ A.image f ∨ e.1.2 ∈ A.image f :=
        hue.imp (fun h => mem_image.2 ⟨u, hu, h⟩) fun h => mem_image.2 ⟨u, hu, h⟩
      have hS := source_split hq hd f (fun a ha => ((hmem a).1 ha).1) hn1 hn2 hm hg
      have hT := target_split hq hN1 hB hBm hg
      have k0 := mul_le_mul_of_nonneg_left (hX {e.1.1, e.1.2}) (coefA_nonneg hq)
      have k1 := mul_le_mul_of_nonneg_left (hX {e.1.1}) (coefB_nonneg q)
      have k2 := mul_le_mul_of_nonneg_left (hX {e.1.2}) (coefB_nonneg q)
      rw [suppEx_front hd1]
      rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
      · rw [o1, o2] at hS
        linarith only [hS, hT, k0, k1, k2]
      · rw [o1, o2, pair_comm] at hS
        linarith only [hS, hT, k0, k1, k2]
    · have hfN : ∀ u ∈ A, Fits M' N f u := fun u hu =>
        (hf u hu).tail (fun h => hc ⟨u, hu, Or.inl h⟩) fun h => hc ⟨u, hu, Or.inr h⟩
      refine (ih hN2 hM' hfN hg).trans (suppEx_miss_le hq hN1 (fun h => ?_) (fun h => ?_) hg)
      · obtain ⟨u, hu, h⟩ := mem_image.1 h
        exact hc ⟨u, hu, Or.inl h⟩
      · obtain ⟨u, hu, h⟩ := mem_image.1 h
        exact hc ⟨u, hu, Or.inr h⟩

/-! ## Folding a line -/

/-- `d` and `d'` are the two ends of a gate on a line of length `L`; the lower end of a gate has parity `r`. -/
def LineMate (L r d d' : ℕ) : Prop :=
  (d % 2 = r ∧ d + 1 < L ∧ d' = d + 1) ∨ (d' % 2 = r ∧ d' + 1 < L ∧ d = d' + 1)

/-- The step of `c` from `d` to `d + 1`: `c` stays at one of the two sides, or it moves by one, and the lower of its two
values has the parity of `d`. -/
private def LineStep (L : ℕ) (c : ℕ → ℕ) (d : ℕ) : Prop :=
  (c (d + 1) = c d ∧ c d + 1 = L ∧ c d % 2 = d % 2) ∨ (c (d + 1) = c d ∧ c d = 0 ∧ d % 2 = 1) ∨
    (c (d + 1) = c d + 1 ∧ c d % 2 = d % 2 ∧ c d + 1 < L) ∨
    (c d = c (d + 1) + 1 ∧ c (d + 1) % 2 = d % 2 ∧ c d < L)

/-- The fold that respects the lower side. -/
def foldDigit (L d : ℕ) : ℕ := if d % (2 * L) < L then d % (2 * L) else 2 * L - 1 - d % (2 * L)

/-- The fold that respects the upper side of a line of length `L'`. -/
private def foldTop (L L' d : ℕ) : ℕ := L - 1 - foldDigit L (L' - 1 - d)

private theorem foldDigit_eq {L m k : ℕ} (hm : m < 2 * L) :
    foldDigit L (2 * (L * k) + m) = if m < L then m else 2 * L - 1 - m := by
  have h : (2 * (L * k) + m) % (2 * L) = m := by
    rw [← Nat.mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  unfold foldDigit
  rw [h]

private theorem foldDigit_zero (L : ℕ) : foldDigit L 0 = 0 := by
  unfold foldDigit
  rw [Nat.zero_mod]
  split <;> omega

theorem foldDigit_lt {L : ℕ} (hL : 1 ≤ L) (d : ℕ) : foldDigit L d < L := by
  unfold foldDigit
  have h := Nat.mod_lt d (show 0 < 2 * L by omega)
  split <;> omega

private theorem foldDigit_step {L : ℕ} (hL : 1 ≤ L) (d : ℕ) : LineStep L (foldDigit L) d := by
  obtain ⟨k, m, hm, rfl⟩ : ∃ k m, m < 2 * L ∧ d = 2 * (L * k) + m := by
    refine ⟨d / (2 * L), d % (2 * L), Nat.mod_lt _ (by omega), ?_⟩
    rw [← Nat.mul_assoc]
    exact (Nat.div_add_mod d (2 * L)).symm
  have h0 := foldDigit_eq (k := k) hm
  have h1 : foldDigit L (2 * (L * k) + m + 1) =
      if m + 1 < 2 * L then (if m + 1 < L then m + 1 else 2 * L - 1 - (m + 1)) else 0 := by
    by_cases h : m + 1 < 2 * L
    · rw [ite_eq_left h]
      exact foldDigit_eq (k := k) h
    · have e1 : L * (k + 1) = L * k + L := Nat.mul_succ L k
      have e2 : 2 * (L * k) + m + 1 = 2 * (L * (k + 1)) + 0 := by omega
      rw [ite_eq_right h, e2, foldDigit_eq (show 0 < 2 * L by omega)]
      exact ite_eq_left (show 0 < L by omega)
  unfold LineStep
  rw [h0, h1]
  split_ifs <;> omega

private theorem foldTop_lt {L : ℕ} (hL : 1 ≤ L) (L' d : ℕ) : foldTop L L' d < L := by
  unfold foldTop
  omega

private theorem foldTop_step {L L' : ℕ} (hL : 1 ≤ L) (hpar : L' % 2 = L % 2) {d : ℕ} (hd : d + 1 < L') :
    LineStep L (foldTop L L') d := by
  obtain ⟨v, rfl⟩ : ∃ v, L' = d + 2 + v := ⟨L' - (d + 2), by omega⟩
  have s := foldDigit_step hL v
  have l1 := foldDigit_lt hL v
  have l2 := foldDigit_lt hL (v + 1)
  unfold LineStep at s ⊢
  unfold foldTop
  rw [show d + 2 + v - 1 - d = v + 1 by omega, show d + 2 + v - 1 - (d + 1) = v by omega]
  omega

/-- The fold for a start with digit `a`: the box of radius `R` around it stays away from one of the two sides. -/
def foldMap (L L' R a d : ℕ) : ℕ := if a + R + 1 < L' then foldDigit L d else foldTop L L' d

theorem foldMap_low (L : ℕ) {L' R a : ℕ} (h : a + R + 1 < L') : foldMap L L' R a = foldDigit L :=
  funext fun _ => ite_eq_left h

private theorem foldMap_top (L : ℕ) {L' R a : ℕ} (h : ¬a + R + 1 < L') : foldMap L L' R a = foldTop L L' :=
  funext fun _ => ite_eq_right h

private theorem foldMap_lt {L : ℕ} (hL : 1 ≤ L) (L' R a d : ℕ) : foldMap L L' R a d < L := by
  by_cases h : a + R + 1 < L'
  · rw [foldMap_low L h]
    exact foldDigit_lt hL d
  · rw [foldMap_top L h]
    exact foldTop_lt hL L' d

private theorem foldMap_step {L L' : ℕ} (hL : 1 ≤ L) (hpar : L' % 2 = L % 2) (R a : ℕ) {d : ℕ} (hd : d + 1 < L') :
    LineStep L (foldMap L L' R a) d := by
  by_cases h : a + R + 1 < L'
  · rw [foldMap_low L h]
    exact foldDigit_step hL d
  · rw [foldMap_top L h]
    exact foldTop_step hL hpar hd

private theorem foldMap_zero (L : ℕ) {L' R a d : ℕ} (hL' : 2 * R + 4 ≤ L') (h1 : a ≤ d + R) (hd : d = 0) :
    foldMap L L' R a d = 0 := by
  have h : a + R + 1 < L' := by omega
  rw [foldMap_low L h, hd, foldDigit_zero]

private theorem foldMap_last {L L' R a d : ℕ} (hL : 1 ≤ L) (h1 : d ≤ a + R) (hd : d + 1 = L') :
    foldMap L L' R a d + 1 = L := by
  have h : ¬a + R + 1 < L' := by omega
  rw [foldMap_top L h]
  unfold foldTop
  rw [show L' - 1 - d = 0 by omega, foldDigit_zero]
  omega

/-- A map with the steps `LineStep` commutes with the mates of each layer. -/
private theorem line_fits {L L' r : ℕ} {c : ℕ → ℕ} {d : ℕ} (hr : r < 2) (hpar : L' % 2 = L % 2)
    (hstep : ∀ d, d + 1 < L' → LineStep L c d) (h0 : d = 0 → c d = 0) (h1 : d + 1 = L' → c d + 1 = L)
    (hd : d < L') :
    (∀ d', LineMate L' r d d' → c d' = c d ∨ LineMate L r (c d) (c d')) ∧
      ∀ w, LineMate L r (c d) w → ∃ d', LineMate L' r d d' ∧ c d' = w := by
  constructor
  · intro d' h
    unfold LineMate at h ⊢
    rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · have s := hstep d a2
      unfold LineStep at s
      rw [a3]
      omega
    · have s := hstep d' a2
      unfold LineStep at s
      rw [a3]
      omega
  · intro w hw
    unfold LineMate at hw ⊢
    by_cases hdr : d % 2 = r
    · have hd1 : d + 1 < L' := by
        by_contra hlt
        have h2 := h1 (by omega)
        omega
      have s := hstep d hd1
      unfold LineStep at s
      exact ⟨d + 1, Or.inl ⟨hdr, hd1, rfl⟩, by omega⟩
    · have hd0 : d ≠ 0 := fun h => by
        have h2 := h0 h
        omega
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hd2 : d' + 1 < L' := by omega
      have s := hstep d' hd2
      unfold LineStep at s
      rw [← hd'] at s
      exact ⟨d', Or.inr ⟨by omega, hd2, hd'⟩, by omega⟩

/-! ## Folding a grid -/

/-- The mates of a layer of the brickwork, in coordinates. -/
theorem mate_brickLayer {L D : ℕ} {j : Fin D} {p : Fin 2} {u v : Fin (L ^ D)} :
    Mate (brickLayer L D j p) u v ↔ (∀ i, i ≠ j → dg v i = dg u i) ∧ LineMate L p.1 (dg u j) (dg v j) := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨h1, h2, h3⟩ := of_gate he
    have h4 : dg e.1.2 j = dg e.1.1 j + 1 := (congrArg (fun x => dg x j) h3).trans (dg_st_self _ j h2)
    have h5 : ∀ i, i ≠ j → dg e.1.2 i = dg e.1.1 i := fun i hi =>
      (congrArg (fun x => dg x i) h3).trans (dg_st_ne _ hi _)
    unfold LineMate
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h5, Or.inl ⟨h1, h2, h4⟩⟩
    · exact ⟨fun i hi => (h5 i hi).symm, Or.inr ⟨h1, h2, h4⟩⟩
  · rintro ⟨hne, hl⟩
    unfold LineMate at hl
    rcases hl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨e, he, e1, e2⟩ := exists_gate h1 h2
      refine ⟨e, he, Or.inl ⟨e1, e2.trans (dg_ext fun i => ?_)⟩⟩
      by_cases hi : i = j
      · rw [hi, dg_st_self u j h2, h3]
      · rw [dg_st_ne u hi, hne i hi]
    · obtain ⟨e, he, e1, e2⟩ := exists_gate h1 h2
      refine ⟨e, he, Or.inr ⟨e1, e2.trans (dg_ext fun i => ?_)⟩⟩
      by_cases hi : i = j
      · rw [hi, dg_st_self v j h2, h3]
      · rw [dg_st_ne v hi, hne i hi]

/-- A map that acts on the coordinates one by one fits a layer if it does so in the direction of the layer. -/
theorem fits_of_digits {L L' D : ℕ} {c : Fin D → ℕ → ℕ} {f : Fin (L' ^ D) → Fin (L ^ D)}
    (hf : ∀ u i, dg (f u) i = c i (dg u i)) {j : Fin D} {p : Fin 2} {u : Fin (L' ^ D)}
    (h1 : ∀ d', LineMate L' p.1 (dg u j) d' → c j d' = c j (dg u j) ∨ LineMate L p.1 (c j (dg u j)) (c j d'))
    (h2 : ∀ w, LineMate L p.1 (c j (dg u j)) w → ∃ d', LineMate L' p.1 (dg u j) d' ∧ c j d' = w) :
    Fits (brickLayer L' D j p) (brickLayer L D j p) f u := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨hne, hl⟩ := mate_brickLayer.1 hv
    rcases h1 _ hl with h | h
    · refine Or.inl (dg_ext fun i => ?_)
      rw [hf v i, hf u i]
      by_cases hi : i = j
      · rw [hi]
        exact h
      · rw [hne i hi]
    · refine Or.inr (mate_brickLayer.2 ⟨fun i hi => ?_, ?_⟩)
      · rw [hf v i, hf u i, hne i hi]
      · rw [hf v j, hf u j]
        exact h
  · obtain ⟨hne, hl⟩ := mate_brickLayer.1 hw
    rw [hf u j] at hl
    obtain ⟨d', hd, hcd⟩ := h2 _ hl
    have hlt : d' < L' := by
      unfold LineMate at hd
      omega
    refine ⟨st u j d', mate_brickLayer.2 ⟨fun i hi => dg_st_ne u hi d', ?_⟩, dg_ext fun i => ?_⟩
    · rw [dg_st_self u j hlt]
      exact hd
    · rw [hf (st u j d') i]
      by_cases hi : i = j
      · rw [hi, dg_st_self u j hlt]
        exact hcd
      · rw [dg_st_ne u hi, hne i hi, hf u i]

/-- **The fold** for the start site `x`; it acts on the coordinates by `foldMap`. -/
theorem exists_fold {L L' D R : ℕ} (hL : 1 ≤ L) (hL' : 2 * R + 4 ≤ L') (hpar : L' % 2 = L % 2) (x : Fin (L' ^ D)) :
    ∃ f : Fin (L' ^ D) → Fin (L ^ D), (∀ u i, dg (f u) i = foldMap L L' R (dg x i) (dg u i)) ∧
      ∀ j p, ∀ u ∈ GridWeak.box x R, Fits (brickLayer L' D j p) (brickLayer L D j p) f u := by
  refine ⟨fun u => finFunctionFinEquiv fun i => ⟨foldMap L L' R (dg x i) (dg u i), foldMap_lt hL _ _ _ _⟩,
    fun u i => dg_equiv _ i, fun j p u hu => ?_⟩
  have hb := GridWeak.mem_box.1 hu j
  have h := line_fits (c := foldMap L L' R (dg x j)) p.2 hpar (fun d hd => foldMap_step hL hpar R _ hd)
    (foldMap_zero L hL' hb.2) (foldMap_last hL hb.1) (dg_lt u j)
  exact fits_of_digits (c := fun i => foldMap L L' R (dg x i)) (fun v i => dg_equiv _ i) h.1 h.2

/-! ## The brickwork -/

private theorem brickwork_succ_reverse (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) :
    (brickwork L D (T + 1) σ).reverse =
      (brickLayer L D (σ T).1 (σ T).2).reverse ++ (brickwork L D T σ).reverse := by
  unfold brickwork
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.reverse_append]

private theorem pairwise_layer_reverse (L D : ℕ) (j : Fin D) (p : Fin 2) :
    (brickLayer L D j p).reverse.Pairwise GateDisjoint :=
  List.pairwise_reverse.2 ((GridDBrick.brickLayer_pairwise j p).imp fun h => gateDisjoint_symm h)

private theorem foldr_subset_box {L D : ℕ} (σ : ℕ → Fin D × Fin 2) (x : Fin (L ^ D)) :
    ∀ T, (brickwork L D T σ).reverse.foldr lcStep {x} ⊆ GridWeak.box x T
  | 0 => by
    intro y hy
    have hyx : y = x := by simpa [brickwork] using hy
    rw [hyx]
    exact GridWeak.mem_box.2 fun i => ⟨by omega, by omega⟩
  | T + 1 => by
    intro y hy
    rw [brickwork_succ_reverse, List.foldr_append] at hy
    have ih := foldr_subset_box σ x T
    rcases mem_foldr_matching _ (pairwise_layer_reverse L D _ _) _ y hy with h | ⟨e, he, hm, hye⟩
    · exact box_mono x (Nat.le_succ T) (ih h)
    · have hadj := GridDBrick.gridDAdj_of_mem_brickLayer (List.mem_reverse.1 he)
      rcases hm with hm | hm <;> rcases hye with hye | hye <;> rw [hye]
      · exact box_mono x (Nat.le_succ T) (ih hm)
      · exact mem_box_of_adj hadj (ih hm)
      · exact mem_box_of_adj (GridD.gridDAdj_symm hadj) (ih hm)
      · exact box_mono x (Nat.le_succ T) (ih hm)

private theorem suppMap_subset_box {L D : ℕ} (σ : ℕ → Fin D × Fin 2) (x : Fin (L ^ D)) (T : ℕ)
    (m : Fin (brickwork L D T σ).reverse.length → Mark) :
    suppMap (brickwork L D T σ).reverse.get m {x} ⊆ GridWeak.box x T := by
  have h := suppMap_subset (brickwork L D T σ).reverse.get m {x}
  rw [lightcone, List.ofFn_get] at h
  exact h.trans (foldr_subset_box σ x T)

/-- `T` layers: `suppEx_layer_le` for each layer. -/
private theorem suppEx_brickwork_le {q D L L' R : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (x : Fin (L' ^ D))
    (f : Fin (L' ^ D) → Fin (L ^ D))
    (hf : ∀ j p, ∀ u ∈ GridWeak.box x R, Fits (brickLayer L' D j p) (brickLayer L D j p) f u) :
    ∀ T, T ≤ R → ∀ g : Finset (Fin (L ^ D)) → ℝ, Antitone g →
      suppEx q (brickwork L' D T σ).reverse (fun φ => g ((φ {x}).image f)) ≤
        suppEx q (brickwork L D T σ).reverse (fun φ => g (φ {f x}))
  | 0, _, g, _ => le_of_eq (by simp [brickwork, suppEx_nil])
  | T + 1, hT, g, hg => by
    have hanti : Antitone fun Z : Finset (Fin (L ^ D)) =>
        suppEx q (brickLayer L D (σ T).1 (σ T).2).reverse fun φ => g (φ Z) := fun Z Z' hZ =>
      suppEx_mono_marks hq fun m => hg (suppMap_mono _ m hZ)
    have h1 : suppEx q (brickwork L' D T σ).reverse (fun φ' =>
          suppEx q (brickLayer L' D (σ T).1 (σ T).2).reverse fun φ => g ((φ (φ' {x})).image f)) ≤
        suppEx q (brickwork L' D T σ).reverse (fun φ' =>
          suppEx q (brickLayer L D (σ T).1 (σ T).2).reverse fun φ => g (φ ((φ' {x}).image f))) := by
      refine suppEx_mono_marks hq fun m => ?_
      exact suppEx_layer_le hq (pairwise_layer_reverse L D (σ T).1 (σ T).2)
        (pairwise_layer_reverse L' D (σ T).1 (σ T).2) f (A := suppMap (brickwork L' D T σ).reverse.get m {x})
        (fun u hu => (hf (σ T).1 (σ T).2 u
          (box_mono x (show T ≤ R by omega) (suppMap_subset_box σ x T m hu))).reverse) (g := g) hg
    have h2 := suppEx_brickwork_le hq σ x f hf T (by omega) _ hanti
    rw [brickwork_succ_reverse, brickwork_succ_reverse, suppEx_append, suppEx_append]
    exact h1.trans h2

/-! ## The probability of one site -/

private theorem sum_suppKernel_singleton (q : ℕ) (S : List (Edge n)) (A : Finset (Fin n)) :
    ∑ y, suppKernel q S.get A {y} = suppEx q S fun φ => if (φ A).card = 1 then 1 else 0 := by
  have h := suppKernel_sum q S.get A fun T => if T.card = 1 then (1 : ℝ) else 0
  refine Eq.trans ?_ h
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← powerset_univ, ← powersetCard_eq_filter, powersetCard_one, sum_map]
  rfl

/-- The indicator of the sets with at most one site. -/
private def small (Z : Finset (Fin n)) : ℝ := if Z.card ≤ 1 then 1 else 0

private theorem small_antitone : Antitone (small : Finset (Fin n) → ℝ) := by
  intro Z Z' h
  have hc : Z.card ≤ Z'.card := card_le_card h
  unfold small
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem le_small_image {n' : ℕ} (f : Fin n' → Fin n) (Z : Finset (Fin n')) :
    (if Z.card = 1 then (1 : ℝ) else 0) ≤ small (Z.image f) := by
  have hc : (Z.image f).card ≤ Z.card := card_image_le
  unfold small
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem small_le {Z : Finset (Fin n)} (hZ : Z.Nonempty) : small Z ≤ if Z.card = 1 then (1 : ℝ) else 0 := by
  have hc : 0 < Z.card := card_pos.2 hZ
  unfold small
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **A larger grid has a smaller one-site probability**, if its side has the same parity and is large enough for the
time. -/
theorem siteProb_le {q D L L' t : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (hL : 1 ≤ L) (hL' : 4 * D * t + 4 ≤ L')
    (hpar : L' % 2 = L % 2) : siteProb q D σ L' t ≤ siteProb q D σ L t := by
  have hR : 2 * (2 * D * t) + 4 ≤ L' := by
    have h : 4 * D * t = 2 * (2 * D * t) := by ring
    omega
  have hne : Nonempty (Fin (L' ^ D)) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  unfold siteProb
  refine ciSup_le fun x => ?_
  obtain ⟨f, -, hf⟩ := exists_fold hL hR hpar x
  have h1 := sum_suppKernel_singleton q (brickwork L' D (2 * D * t) σ).reverse {x}
  have h2 := sum_suppKernel_singleton q (brickwork L D (2 * D * t) σ).reverse {f x}
  have h3 := le_ciSup (f := fun x : Fin (L ^ D) =>
    ∑ y, suppKernel q (brickwork L D (2 * D * t) σ).reverse.get {x} {y}) (Finite.bddAbove_range _) (f x)
  have h4 : suppEx q (brickwork L' D (2 * D * t) σ).reverse (fun φ => if (φ {x}).card = 1 then 1 else 0) ≤
      suppEx q (brickwork L' D (2 * D * t) σ).reverse (fun φ => small ((φ {x}).image f)) :=
    suppEx_mono_marks hq fun m => le_small_image f _
  have h5 := suppEx_brickwork_le hq σ x f hf (2 * D * t) le_rfl small small_antitone
  have h6 : suppEx q (brickwork L D (2 * D * t) σ).reverse (fun φ => small (φ {f x})) ≤
      suppEx q (brickwork L D (2 * D * t) σ).reverse (fun φ => if (φ {f x}).card = 1 then 1 else 0) :=
    suppEx_mono_nested hq _ fun φ _ hφ => small_le (hφ {f x} (singleton_nonempty _))
  exact h1.trans_le (h4.trans (h5.trans (h6.trans (h2.symm.trans_le h3))))

end StrongDesign.GridSharp

end
