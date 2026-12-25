import Designs.KCopies.Step2GatesToRegion.ParityLayers
import Designs.Strong.Relative.BrickworkDesign
import Misc.Designs.Sharpenings.Merge.Count
import Results.Strong.Relative

/-!
# One layer of brickwork in the merge recursion

A wall of a partition `P` of the chain is an edge `(i, i + 1)` whose ends lie in different blocks. A gate at a wall
removes the wall if it merges the two blocks. After a failed merge the only possible new walls are the two neighbouring
edges. The blocks need not be intervals.

## Main results

* `nBlocks_le_card_walls`: a partition with `w` walls has at most `w + 1` blocks.
* **`MergeRecC.layer`**: if `K l P ≤ M y ^ (walls)`, then after a layer the walls at its gates have the factor
  `c + (1 - c) y²` instead of `y`.
* `BrickWord n T r l`: the word `l` ends with `T` layers of brickwork, and the last layer has the parity `r`.
  `brickWord_chainBrickwork` and `brickWord_reverse`: brickwork and reversed brickwork are such words.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {c : ℝ} {i j : Fin (n - 1)} {A B : Finset (Fin n)}
  {P R : List (Finset (Fin n))}

/-! ## Walls -/

/-- The walls of `P`: the edges `(i, i + 1)` of the chain whose ends do not lie in one block. -/
def walls (P : List (Finset (Fin n))) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i => ∀ A ∈ P, (pathEdge n i).1.1 ∈ A → (pathEdge n i).1.2 ∉ A

theorem mem_walls : i ∈ walls P ↔ ∀ A ∈ P, (pathEdge n i).1.1 ∈ A → (pathEdge n i).1.2 ∉ A := by simp [walls]

theorem walls_perm {P' : List (Finset (Fin n))} (h : P.Perm P') : walls P = walls P' := by
  ext i
  simp only [mem_walls, h.mem_iff]

/-- A merge at the edge `i` removes the wall `i` and gives no new walls. -/
theorem of_mem_walls_merge (h₁ : (pathEdge n i).1.1 ∈ A) (h₂ : (pathEdge n i).1.2 ∈ B)
    (hj : j ∈ walls ((A ∪ B) :: R)) : j ≠ i ∧ j ∈ walls (A :: B :: R) := by
  simp only [mem_walls, List.mem_cons, forall_eq_or_imp, Finset.mem_union, not_or] at hj ⊢
  exact ⟨by rintro rfl; exact (hj.1 (Or.inl h₁)).2 h₂, fun h => (hj.1 (Or.inl h)).1, fun h => (hj.1 (Or.inr h)).2, hj.2⟩

/-- A failed merge at the edge `i` removes the wall `i`, and new walls can only be at the neighbours of `i`. -/
theorem of_mem_walls_keepGateP (hj : j ∈ walls (keepGateP (pathEdge n i) A B R)) :
    j ≠ i ∧ (j ∈ walls (A :: B :: R) ∨ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by
  simp only [mem_walls, keepGateP, List.mem_cons, forall_eq_or_imp] at hj ⊢
  obtain ⟨hA, he, hB, hR⟩ := hj
  have hji : j ≠ i := by
    rintro rfl
    exact he (by simp) (by simp)
  refine ⟨hji, ?_⟩
  by_cases h : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
  · exact Or.inr h
  have hv : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
  have e₁ : (pathEdge n j).1.1 ≠ (pathEdge n i).1.1 := by simpa [pathEdge, Fin.ext_iff] using hv
  have e₂ : (pathEdge n j).1.2 ≠ (pathEdge n i).1.1 := by simp only [pathEdge, ne_eq, Fin.ext_iff]; omega
  have e₃ : (pathEdge n j).1.1 ≠ (pathEdge n i).1.2 := by simp only [pathEdge, ne_eq, Fin.ext_iff]; omega
  have e₄ : (pathEdge n j).1.2 ≠ (pathEdge n i).1.2 := by simp only [pathEdge, ne_eq, Fin.ext_iff]; omega
  exact Or.inl ⟨fun h h' => hA (Finset.mem_erase.2 ⟨e₁, h⟩) (Finset.mem_erase.2 ⟨e₂, h'⟩),
    fun h h' => hB (Finset.mem_erase.2 ⟨e₃, h⟩) (Finset.mem_erase.2 ⟨e₄, h'⟩), hR⟩

/-- A partition with `w` walls has at most `w + 1` blocks: a block without the first site has a wall to the left of its
smallest site. -/
theorem nBlocks_le_card_walls (hP : ValidP P) (hn : 1 ≤ n) : nBlocks P ≤ (walls P).card + 1 := by
  choose g hg using hP.2
  rw [← hP.card_blocks]
  refine (Finset.card_le_card (t := insert (g ⟨0, hn⟩) ((walls P).image fun i => g (pathEdge n i).1.2))
    fun A hA => ?_).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  have hA := List.mem_toFinset.1 hA
  have hne := Finset.nonempty_iff_ne_empty.2 hne
  have huniq : ∀ {S x}, S ∈ P → x ∈ S → x ∈ A → S = A := fun hS hx hxA => by
    by_contra h
    exact Finset.disjoint_left.1 (hP.disjoint_of_ne hS hA h) hx hxA
  have hm := A.min'_mem hne
  have hle : ∀ y ∈ A, A.min' hne ≤ y := fun y hy => A.min'_le y hy
  generalize A.min' hne = m at hm hle
  obtain ⟨m, hmn⟩ := m
  rcases m with _ | m
  · exact Finset.mem_insert.2 (Or.inl (huniq (hg _).1 (hg _).2 hm).symm)
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨m, by omega⟩, mem_walls.2 fun S hS h₁ h₂ => ?_, ?_⟩)
    · obtain rfl := huniq hS h₂ hm
      exact absurd (Fin.le_def.1 (hle _ h₁)) (by simp [pathEdge])
    · exact huniq (hg _).1 (hg _).2 hm

/-! ## One layer -/

/-- A product of factors `≥ 1` increases with the set. -/
theorem prod_le_prod_of_subset_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : s ⊆ t) {w : ι → ℝ}
    (hw : ∀ i, 1 ≤ w i) : ∏ i ∈ s, w i ≤ ∏ i ∈ t, w i := by
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => zero_le_one.trans (hw i))
    (Finset.prod_induction w (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => hw i)

/-- **One layer.** Let `K l P ≤ M y ^ (number of walls)` for all partitions whose walls satisfy `D`. After the gates at
the edges in `I`, which all have the same parity, a wall at one of these edges has the factor `c + (1 - c) y²` instead
of `y`. The walls at the gates need not satisfy `D`, but their neighbours must. -/
theorem MergeRecC.layer (hK : MergeRecC c K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {y M : ℝ} (hy : 1 ≤ y) (hM : 0 ≤ M)
    {l : List (Edge n)} {D : Fin (n - 1) → Prop}
    (hl : ∀ P, ValidP P → (∀ i ∈ walls P, D i) → K l P ≤ M * y ^ (walls P).card) {r : ℕ} (I : List (Fin (n - 1))) :
    I.Nodup → (∀ i ∈ I, i.1 % 2 = r) → ∀ P, ValidP P →
      (∀ i ∈ walls P, (i ∉ I → D i) ∧ (i ∈ I → ∀ j : Fin (n - 1), j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 → D j)) →
      K (l ++ I.map (pathEdge n)) P ≤ M * ∏ i ∈ walls P, if i ∈ I then c + (1 - c) * y ^ 2 else y := by
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hρ : 1 ≤ c + (1 - c) * y ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hy2 (sub_nonneg.2 hc1)]
  induction I using List.reverseRecOn with
  | nil =>
    intro _ _ P hP h
    simpa using hl P hP fun i hi => (h i hi).1 List.not_mem_nil
  | append_singleton I i ih =>
    intro hnd hr P hP h
    obtain ⟨hndI, -, hdis⟩ := List.nodup_append.1 hnd
    have hiI : i ∉ I := fun hi => hdis i hi i (by simp) rfl
    have ih := ih hndI fun j hj => hr j (by simp [hj])
    have hri := hr i (by simp)
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    -- the weights before the gate `i`, and the walls other than `i`
    obtain ⟨w, hw⟩ : ∃ w : Fin (n - 1) → ℝ, w = fun j => if j ∈ I then c + (1 - c) * y ^ 2 else y := ⟨_, rfl⟩
    have hw1 : ∀ j, 1 ≤ w j := fun j => by rw [hw]; dsimp only; split_ifs <;> assumption
    have hcongr : ∀ X : Finset (Fin (n - 1)), i ∉ X →
        ∏ j ∈ X, (if j ∈ I ++ [i] then c + (1 - c) * y ^ 2 else y) = ∏ j ∈ X, w j := fun X hX =>
      Finset.prod_congr rfl fun j hj => by
        have : j ≠ i := fun h => hX (h ▸ hj)
        simp [hw, this]
    have hold : ∀ j ∈ walls P, j ≠ i →
        (j ∉ I → D j) ∧ (j ∈ I → ∀ j' : Fin (n - 1), j'.1 + 1 = j.1 ∨ j.1 + 1 = j'.1 → D j') := fun j hj hji =>
      ⟨fun hjI => (h j hj).1 (by simp [hjI, hji]), fun hjI => (h j hj).2 (by simp [hjI])⟩
    by_cases hi : i ∈ walls P
    · obtain ⟨A, hA, h₁⟩ := hP.2 (pathEdge n i).1.1
      obtain ⟨B, hB, h₂⟩ := hP.2 (pathEdge n i).1.2
      have hAB : A ≠ B := by rintro rfl; exact mem_walls.1 hi A hA h₁ h₂
      have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have hwp := walls_perm hperm
      -- the neighbours of `i`
      obtain ⟨N, hN⟩ : ∃ N : Finset (Fin (n - 1)), N = Finset.univ.filter fun j => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 :=
        ⟨_, rfl⟩
      have hNc : N.card ≤ 2 := by
        refine (Finset.card_le_card_of_injOn (t := {i.1 - 1, i.1 + 1}) (fun j => j.1) (fun j hj => ?_)
          (fun _ _ _ _ h => Fin.ext h)).trans Finset.card_le_two
        have hj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by simpa [hN] using hj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hNw : ∏ j ∈ N, w j ≤ y ^ 2 := by
        rw [Finset.prod_congr rfl fun j hj => ?_, Finset.prod_const]
        · exact pow_le_pow_right₀ hy hNc
        · have hj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by simpa [hN] using hj
          have hjI : j ∉ I := fun h => by have := hr j (by simp [h]); omega
          simp [hw, hjI]
      have hx := ih _ hP'.merge fun j hj => by
        obtain ⟨hji, hj⟩ := of_mem_walls_merge h₁ h₂ hj
        exact hold j (hwp ▸ hj) hji
      have hz := ih _ (hP'.keepGate h₁ h₂) fun j hj => by
        obtain ⟨hji, hj | hj⟩ := of_mem_walls_keepGateP hj
        · exact hold j (hwp ▸ hj) hji
        · exact ⟨fun _ => (h i hi).2 (by simp) j hj, fun hjI => by have := hr j (by simp [hjI]); omega⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ j ∈ (walls P).erase i, w j := ⟨_, rfl⟩
      have hQ0 : 0 ≤ Q := hQ ▸ Finset.prod_nonneg fun j _ => zero_le_one.trans (hw1 j)
      have hx' : K (l ++ I.map (pathEdge n)) ((A ∪ B) :: R) ≤ M * Q := by
        refine hx.trans (mul_le_mul_of_nonneg_left ?_ hM)
        rw [hQ]
        refine (prod_le_prod_of_subset_one_le (fun j hj => ?_) hw1).trans_eq' (by rw [hw])
        obtain ⟨hji, hj⟩ := of_mem_walls_merge h₁ h₂ hj
        exact Finset.mem_erase.2 ⟨hji, hwp ▸ hj⟩
      have hz' : K (l ++ I.map (pathEdge n)) (keepGateP (pathEdge n i) A B R) ≤ M * (Q * y ^ 2) := by
        refine hz.trans (mul_le_mul_of_nonneg_left ?_ hM)
        calc _ ≤ ∏ j ∈ (walls P).erase i ∪ N, w j := by
              refine (prod_le_prod_of_subset_one_le (fun j hj => ?_) hw1).trans_eq' (by rw [hw])
              obtain ⟨hji, hj | hj⟩ := of_mem_walls_keepGateP hj
              · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hji, hwp ▸ hj⟩)
              · exact Finset.mem_union_right _ (by rw [hN]; simpa using hj)
          _ = (∏ j ∈ (walls P).erase i, w j) * ∏ j ∈ N \ (walls P).erase i, w j := by
              rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
          _ ≤ _ := by
              rw [← hQ]
              exact mul_le_mul_of_nonneg_left
                ((prod_le_prod_of_subset_one_le Finset.sdiff_subset hw1).trans hNw) hQ0
      rw [hK.perm _ _ _ hP hperm, ← Finset.mul_prod_erase _ _ hi, hcongr _ (Finset.notMem_erase _ _), ← hQ,
        ite_eq_left (by simp : i ∈ I ++ [i])]
      calc _ ≤ c * (M * Q) + (1 - c) * (M * (Q * y ^ 2)) :=
            (hK.merge _ _ A B R hP' h₁ h₂).trans (add_le_add (mul_le_mul_of_nonneg_left hx' hc0)
              (mul_le_mul_of_nonneg_left hz' (sub_nonneg.2 hc1)))
        _ = _ := by ring
    · obtain ⟨A, hA, h₁, h₂⟩ : ∃ A ∈ P, (pathEdge n i).1.1 ∈ A ∧ (pathEdge n i).1.2 ∈ A := by
        simpa [mem_walls] using hi
      rw [hcongr _ hi, hw]
      exact (hK.inside _ P _ A hP hA h₁ h₂).trans (ih P hP fun j hj => hold j hj fun h => hi (h ▸ hj))

/-! ## Brickwork words -/

/-- The gate word `l` ends with `T` layers of brickwork, and the last layer consists of the edges `(i, i + 1)` with
`i % 2 = r % 2`, in any order. -/
def BrickWord (n : ℕ) : ℕ → ℕ → List (Edge n) → Prop
  | 0, _, _ => True
  | T + 1, r, l => ∃ (l' : List (Edge n)) (I : List (Fin (n - 1))), l = l' ++ I.map (pathEdge n) ∧
      BrickWord n T (r + 1) l' ∧ I.Nodup ∧ ∀ i, i ∈ I ↔ i.1 % 2 = r % 2

/-- Brickwork is a brickwork word. -/
theorem brickWord_chainBrickwork (n s T : ℕ) :
    ∀ r, r % 2 = (s + T + 1) % 2 → BrickWord n T r (chainBrickwork n s T) := by
  induction T with
  | zero => exact fun _ _ => trivial
  | succ T ih =>
    intro r hr
    refine ⟨_, parityIdx n ((s + T) % 2), chainBrickwork_succ n s T, ih (r + 1) (by omega),
      nodup_parityIdx _ _, fun i => ?_⟩
    rw [mem_parityIdx]
    omega

/-- Reversed brickwork is a brickwork word. -/
theorem brickWord_reverse (n T : ℕ) : ∀ s r, r % 2 = s % 2 → BrickWord n T r (chainBrickwork n s T).reverse := by
  induction T with
  | zero => exact fun _ _ _ => trivial
  | succ T ih =>
    intro s r hr
    refine ⟨_, (parityIdx n (s % 2)).reverse, ?_, ih (s + 1) (r + 1) (by omega),
      List.nodup_reverse.2 (nodup_parityIdx _ _), fun i => ?_⟩
    · rw [chainBrickwork_succ', List.reverse_append, List.map_reverse]
      rfl
    · rw [List.mem_reverse, mem_parityIdx]
      omega

/-- Brickwork of depth `a + b` consists of brickwork of depth `a` and brickwork of depth `b`. -/
theorem chainBrickwork_add (n s a b : ℕ) :
    chainBrickwork n s (a + b) = chainBrickwork n s a ++ chainBrickwork n (s + a) b := by
  induction b with
  | zero => simp [chainBrickwork]
  | succ b ih => rw [← Nat.add_assoc, chainBrickwork_succ, ih, List.append_assoc, chainBrickwork_succ, Nat.add_assoc s]

/-- Two layers of brickwork touch every site. -/
theorem BrickWord.touch (hn : 2 ≤ n) {T r : ℕ} {l : List (Edge n)} (h : BrickWord n (T + 2) r l) (x : Fin n) :
    ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x := by
  obtain ⟨_, I, rfl, ⟨l', J, rfl, -, -, hJ⟩, -, hI⟩ := h
  obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), (pathEdge n i).1.1 = x ∨ (pathEdge n i).1.2 = x := by
    by_cases h : x.1 + 1 < n
    · exact ⟨⟨x.1, by omega⟩, Or.inl rfl⟩
    · exact ⟨⟨x.1 - 1, by omega⟩, Or.inr (Fin.ext (by simp only [pathEdge]; omega))⟩
  refine ⟨pathEdge n i, ?_, hi⟩
  have : i ∈ I ∨ i ∈ J := by rw [hI, hJ]; omega
  rcases this with h | h <;> simp only [List.mem_append, List.mem_map]
  · exact Or.inr ⟨i, h, rfl⟩
  · exact Or.inl (Or.inr ⟨i, h, rfl⟩)

end StrongKDesign

end
