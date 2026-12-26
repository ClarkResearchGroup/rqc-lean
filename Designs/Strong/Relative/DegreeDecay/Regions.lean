import Designs.Strong.Relative.DegreeDecay.Blocks
import RqcLean.Haar.Weingarten.SiteRegions

/-!
# Intervals of a chain as regions

Links between the intervals `chainInterval n a b` of a chain of `n` sites, the averages over the gates of a brickwork
layer, and the splittings `splitReg S q` that define the Casimir operator `regionCas` and the projections `rowProj` of a
region.

## Main definition

* `IntervalDecay C a b`: on an eigenvector with eigenvalue `2^m v` of the Casimir operator of an interval of `m` qubits,
  the quadratic form of the two layers inside the interval is at most `C 2^(a m) (1 + v)^(-b)`.

## Main results

* `regionCopiesTwirl_splitReg`: the Haar average over a set of sites in the two notations;
* `chainInterval_union`, `disjoint_chainInterval`, `card_chainInterval`: intervals;
* `regionCas_edgeTwirlL_comm`: the Casimir operator of an interval commutes with the average over an edge inside it or
  disjoint from it;
* **`exists_gateSplitting`**: the splitting of an interval into a shorter interval and the two sites of its last edge.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL siteL siteR)

variable {n q t : ℕ}

/-- **The bound for one interval of a qubit chain**, with the other sites as spectators. The interval `[s, s + m)`
starts at an even site. If `X` is an operator on `j` copies and an eigenvector of the Casimir operator of the interval
with eigenvalue `2^m v`, then `⟨X, T X⟩ ≤ C 2^(a m) (1 + v)^(-b) ⟨X, X⟩`, where `T = L₀ L₁ L₀` for the two layers of
gates inside the interval. -/
def IntervalDecay (C a b : ℝ) : Prop :=
  ∀ n j s m : ℕ, Even s → 2 ≤ m → s + m ≤ n → ∀ v : ℝ, 0 ≤ v → ∀ X : Op n 2 j,
    regionCas (splitReg (chainInterval n s (s + m)) 2) X = (((2 : ℝ) ^ m * v : ℝ) : ℂ) • X →
      hsRe X (intervalSandwich 2 j n s (s + m) X) ≤ C * ((2 : ℝ) ^ m) ^ a * (1 + v) ^ (-b) * hsRe X X

/-- The Haar average over the unitaries on the sites `S`, in the two notations. -/
theorem regionCopiesTwirl_splitReg (q t : ℕ) (S : Finset (Fin n)) :
    regionCopiesTwirl (t := t) (splitReg S q) = PathGap.regionTwirl q t S :=
  LinearMap.ext fun X => groupTwirl_eq_of_range (haarι (SiteReg S q)) (haarι (SiteReg S q)) (fun u => ⟨u, rfl⟩)
    (fun u => ⟨u, rfl⟩) X

/-- Two intervals, the second of which starts after the end of the first, are disjoint. -/
theorem disjoint_chainInterval {a b c d : ℕ} (h : b ≤ c) : Disjoint (chainInterval n a b) (chainInterval n c d) := by
  refine Finset.disjoint_left.2 fun k hk hk' => ?_
  rw [mem_chainInterval] at hk hk'
  omega

/-- Two adjacent intervals form an interval. -/
theorem chainInterval_union {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    chainInterval n a b ∪ chainInterval n b c = chainInterval n a c := by
  ext k
  simp only [Finset.mem_union, mem_chainInterval]
  omega

/-- The number of sites of an interval. -/
theorem card_chainInterval {a b : ℕ} (hb : b ≤ n) : (chainInterval n a b).card = b - a := by
  have h : (chainInterval n a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, mem_chainInterval, Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]

/-- The Casimir operator of an interval commutes with the average over an edge inside it or disjoint from it. -/
theorem regionCas_edgeTwirlL_comm {a b : ℕ} (_hb : b ≤ n) {e : Fin (n - 1)}
    (he : (a ≤ e.1 ∧ e.1 + 1 < b) ∨ e.1 + 1 < a ∨ b ≤ e.1) (X : Op n q t) :
    regionCas (splitReg (chainInterval n a b) q) (edgeTwirlL q t e X) =
      edgeTwirlL q t e (regionCas (splitReg (chainInterval n a b) q) X) := by
  -- a gate on the edge acts on the matrices of the interval as conjugation by a unitary of the interval
  have key : ∀ u : UGι (Fin q × Fin q), ∃ v ∈ Matrix.unitaryGroup (SiteReg (chainInterval n a b) q) ℂ, ∀ M,
      PathGap.gateAt e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * embFst (splitReg (chainInterval n a b) q) M *
          (PathGap.gateAt e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ =
        embFst (splitReg (chainInterval n a b) q) (v * M * vᴴ) := by
    intro u
    let w : UGι (SiteReg (PathGap.edgeSites e) q) := ⟨_, reindex_mem_unitary (PathGap.edgeConf q e).symm u.2⟩
    have hw : embFst (splitReg (PathGap.edgeSites e) q)
        (w : Matrix (SiteReg (PathGap.edgeSites e) q) (SiteReg (PathGap.edgeSites e) q) ℂ) =
        PathGap.gateAt e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := PathGap.embedGate_edgeSites e _
    have hmem : ∀ k, k ∈ PathGap.edgeSites e → k.1 = e.1 ∨ k.1 = e.1 + 1 := fun k hk => by
      simpa only [PathGap.edgeSites, siteL, siteR, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff] using hk
    rcases he with he | he
    · have hsub : PathGap.edgeSites e ⊆ chainInterval n a b := fun k hk => by
        have := hmem k hk
        rw [mem_chainInterval]
        omega
      obtain ⟨v, hv⟩ := exists_embFst_splitReg_eq_of_subset hsub w
      refine ⟨v, v.2, fun M => ?_⟩
      rw [← hw, ← hv, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]
    · have hdisj : Disjoint (PathGap.edgeSites e) (chainInterval n a b) := Finset.disjoint_left.2 fun k hk hk' => by
        have := hmem k hk
        rw [mem_chainInterval] at hk'
        omega
      refine ⟨1, one_mem _, fun M => ?_⟩
      rw [← hw, (commute_embFst_splitReg hdisj _ M).eq, hw, Matrix.mul_assoc,
        mul_conjTranspose_self_of_mem_unitaryGroup (PathGap.gateAt_mem_unitaryGroup e u), Matrix.conjTranspose_one,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  exact map_groupTwirl (haarι (Fin q × Fin q)) (π := (tpowRepι t (Reg n q)).comp (PathGap.gateRep e))
    (σ := (tpowRepι t (Reg n q)).comp (PathGap.gateRep e)) (regionCas (splitReg (chainInterval n a b) q))
    (fun u Y => by
      obtain ⟨v, hv, h⟩ := key u
      exact regionCas_conj _ (PathGap.gateAt_mem_unitaryGroup e u) hv h Y) X

/-! ## The last edge of an interval -/

/-- Configurations on `B = A ∪ {p}` are pairs of a configuration on `A` and a value at `p`. -/
def addSiteEquiv {A B : Finset (Fin n)} {p : Fin n} (hp : p ∉ A) (hB : ∀ k, k ∈ B ↔ k ∈ A ∨ k = p) (q : ℕ) :
    (SiteReg A q × Fin q) ≃ SiteReg B q where
  toFun x k := if h : k.1 ∈ A then x.1 ⟨k.1, h⟩ else x.2
  invFun y := (fun k => y ⟨k.1, (hB _).2 (Or.inl k.2)⟩, y ⟨p, (hB _).2 (Or.inr rfl)⟩)
  left_inv x := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp [k.2]
    · simp [hp]
  right_inv y := by
    funext ⟨k, hk⟩
    by_cases hA : k ∈ A
    · simp [hA]
    · obtain rfl := ((hB k).1 hk).resolve_left hA
      simp [hA]

/-- Configurations on `C = A ∪ {i, i + 1}` are pairs of a configuration on `A` and the values at the two sites of the
edge `(i, i + 1)`. -/
def addEdgeEquiv {A C : Finset (Fin n)} {i : Fin (n - 1)} (hL : siteL i ∉ A) (hR : siteR i ∉ A)
    (hC : ∀ k, k ∈ C ↔ k ∈ A ∨ k = siteL i ∨ k = siteR i) (q : ℕ) :
    (SiteReg A q × (Fin q × Fin q)) ≃ SiteReg C q where
  toFun x k := if h : k.1 ∈ A then x.1 ⟨k.1, h⟩ else if k.1 = siteL i then x.2.1 else x.2.2
  invFun y := (fun k => y ⟨k.1, (hC _).2 (Or.inl k.2)⟩,
    (y ⟨siteL i, (hC _).2 (Or.inr (Or.inl rfl))⟩, y ⟨siteR i, (hC _).2 (Or.inr (Or.inr rfl))⟩))
  left_inv x := by
    refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)
    · simp [k.2]
    · simp [hL]
    · simp [hR, (PathGap.siteL_ne_siteR i).symm]
  right_inv y := by
    funext ⟨k, hk⟩
    by_cases hA : k ∈ A
    · simp [hA]
    · obtain rfl | rfl := ((hC k).1 hk).resolve_left hA
      · simp [hA]
      · simp [hA, (PathGap.siteL_ne_siteR i).symm]

/-- The splitting of the register into a set `A`, the two sites of an edge, and the sites off `C = A ∪ {i, i + 1}`. -/
def regionEdgeSplit {A C : Finset (Fin n)} {i : Fin (n - 1)} (hL : siteL i ∉ A) (hR : siteR i ∉ A)
    (hC : ∀ k, k ∈ C ↔ k ∈ A ∨ k = siteL i ∨ k = siteR i) (q : ℕ) :
    Reg n q ≃ (SiteReg A q × (Fin q × Fin q)) × CompReg C q :=
  (splitReg C q).trans ((addEdgeEquiv hL hR hC q).symm.prodCongr (Equiv.refl _))

/-- Two splittings with corresponding regions and the same equivalence relation on the other sites give the same
matrices. -/
theorem embFst_submatrix_eq {ι κ σ κ' σ' : Type*} [DecidableEq σ] [DecidableEq σ'] {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'}
    (f : κ → κ') (h1 : ∀ x, f (e x).1 = (e' x).1) (h2 : ∀ x y, (e x).2 = (e y).2 ↔ (e' x).2 = (e' y).2)
    (M : Matrix κ' κ' ℂ) : embFst e (M.submatrix f f) = embFst e' M := by
  ext x y
  simp only [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, h1]
  congr 1
  simp only [Matrix.one_apply, h2]

/-- The splitting of the register for a set `A` of sites and an edge `(i, i + 1)` off `A`, with `B = A ∪ {i}` and
`C = A ∪ {i, i + 1}`. The four clauses identify the matrices on `A`, on `B` and on `C`, and the gates on the edge. -/
theorem exists_edgeSplitting {A B C : Finset (Fin n)} {i : Fin (n - 1)} (hL : siteL i ∉ A) (hR : siteR i ∉ A)
    (hB : ∀ k, k ∈ B ↔ k ∈ A ∨ k = siteL i) (hC : ∀ k, k ∈ C ↔ k ∈ A ∨ k = siteL i ∨ k = siteR i) :
    ∃ (e : Reg n q ≃ (SiteReg A q × (Fin q × Fin q)) × CompReg C q) (f : (SiteReg A q × Fin q) ≃ SiteReg B q)
      (f' : (SiteReg A q × (Fin q × Fin q)) ≃ SiteReg C q),
      (∀ M, embFst (nestEquiv e (Equiv.refl _)) M = embFst (splitReg A q) M) ∧
      (∀ M, embFst (nestEquiv e (Equiv.prodAssoc _ (Fin q) (Fin q)).symm) (M.submatrix f f) =
        embFst (splitReg B q) M) ∧
      (∀ M, embFst e (M.submatrix f' f') = embFst (splitReg C q) M) ∧
      ∀ u, embFst e (embSnd (Equiv.refl _) u) = PathGap.gateAt i u := by
  refine ⟨regionEdgeSplit hL hR hC q, addSiteEquiv hL hB q, addEdgeEquiv hL hR hC q, fun M => ?_, fun M => ?_,
    fun M => ?_,
    fun u => ?_⟩
  · refine Eq.trans (congrArg (embFst (nestEquiv (regionEdgeSplit hL hR hC q) (Equiv.refl _))) M.submatrix_id_id.symm)
      (embFst_submatrix_eq (e := nestEquiv (regionEdgeSplit hL hR hC q) (Equiv.refl _)) (e' := splitReg A q) id
        (fun x => rfl) (fun x y => ?_) M)
    change ((x (siteL i), x (siteR i)), (splitReg C q x).2) =
      ((y (siteL i), y (siteR i)), (splitReg C q y).2) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, splitReg_snd_eq_iff, splitReg_snd_eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
      by_cases hkC : k ∈ C
      · obtain rfl | rfl := ((hC k).1 hkC).resolve_left hk
        · exact h1
        · exact h2
      · exact h3 k hkC
    · exact fun h => ⟨⟨h _ hL, h _ hR⟩, fun k hk => h k fun hA => hk ((hC k).2 (Or.inl hA))⟩
  · refine embFst_submatrix_eq (e := nestEquiv (regionEdgeSplit hL hR hC q) (Equiv.prodAssoc _ (Fin q) (Fin q)).symm)
      (e' := splitReg B q) (addSiteEquiv hL hB q) (fun x => ?_) (fun x y => ?_) M
    · exact (addSiteEquiv hL hB q).apply_symm_apply (splitReg B q x).1
    · change (x (siteR i), (splitReg C q x).2) =
        (y (siteR i), (splitReg C q y).2) ↔ _
      rw [Prod.mk.injEq, splitReg_snd_eq_iff, splitReg_snd_eq_iff]
      constructor
      · rintro ⟨h2, h3⟩ k hk
        by_cases hkC : k ∈ C
        · rcases (hC k).1 hkC with hA | rfl | rfl
          · exact absurd ((hB k).2 (Or.inl hA)) hk
          · exact absurd ((hB _).2 (Or.inr rfl)) hk
          · exact h2
        · exact h3 k hkC
      · refine fun h => ⟨h _ ?_, fun k hk => h k fun hkB => hk ((hC k).2 ?_)⟩
        · exact fun hkB => ((hB _).1 hkB).elim hR (PathGap.siteL_ne_siteR i).symm
        · exact ((hB k).1 hkB).imp_right Or.inl
  · exact embFst_submatrix_eq (e := regionEdgeSplit hL hR hC q) (e' := splitReg C q) (addEdgeEquiv hL hR hC q)
      (fun x => (addEdgeEquiv hL hR hC q).apply_symm_apply _) (fun x y => Iff.rfl) M
  · ext x y
    change (1 : Matrix (SiteReg A q) (SiteReg A q) ℂ)
          (fun k => x k.1) (fun k => y k.1) * u (x (siteL i), x (siteR i)) (y (siteL i), y (siteR i)) *
        (1 : Matrix (CompReg C q) (CompReg C q) ℂ)
          (fun k => x k.1) (fun k => y k.1) =
      if ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k then
        u (x (siteL i), x (siteR i)) (y (siteL i), y (siteR i)) else 0
    by_cases hxy : ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k
    · have h1 : (fun k : A => x k.1) = fun k => y k.1 :=
        funext fun k => hxy k.1 (fun h => hL (h ▸ k.2)) fun h => hR (h ▸ k.2)
      have h2 : (fun k : {k // k ∉ C} => x k.1) = fun k => y k.1 :=
        funext fun k => hxy k.1 (fun h => k.2 ((hC _).2 (Or.inr (Or.inl h))))
          fun h => k.2 ((hC _).2 (Or.inr (Or.inr h)))
      rw [ite_eq_left hxy, h1, h2, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one]
    · rw [ite_eq_right hxy]
      by_cases h1 : (fun k : A => x k.1) = fun k => y k.1
      · have h2 : (fun k : {k // k ∉ C} => x k.1) ≠ fun k => y k.1 := fun h2 =>
          hxy fun k hkL hkR => by
            by_cases hkC : k ∈ C
            · exact congrFun h1 ⟨k, ((hC k).1 hkC).resolve_right fun h => h.elim hkL hkR⟩
            · exact congrFun h2 ⟨k, hkC⟩
        rw [Matrix.one_apply_ne h2, mul_zero]
      · rw [Matrix.one_apply_ne h1, zero_mul, zero_mul]

/-- **The last edge of an interval.** The sites `[s, s + i + 1)` split into `[s, s + i - 1)` and the two sites of the
edge `(s + i - 1, s + i)`. The four clauses identify the matrices on `[s, s + i - 1)`, on `[s, s + i)` and on
`[s, s + i + 1)`, and the gates on the edge. -/
theorem exists_gateSplitting {s i : ℕ} (hi : 1 ≤ i) (h : s + i < n) :
    ∃ (e : Reg n q ≃ (SiteReg (chainInterval n s (s + i - 1)) q × (Fin q × Fin q)) ×
        CompReg (chainInterval n s (s + i + 1)) q)
      (f : (SiteReg (chainInterval n s (s + i - 1)) q × Fin q) ≃ SiteReg (chainInterval n s (s + i)) q)
      (f' : (SiteReg (chainInterval n s (s + i - 1)) q × (Fin q × Fin q)) ≃ SiteReg (chainInterval n s (s + i + 1)) q),
      (∀ M, embFst (nestEquiv e (Equiv.refl _)) M = embFst (splitReg (chainInterval n s (s + i - 1)) q) M) ∧
      (∀ M, embFst (nestEquiv e (Equiv.prodAssoc _ (Fin q) (Fin q)).symm) (M.submatrix f f) =
        embFst (splitReg (chainInterval n s (s + i)) q) M) ∧
      (∀ M, embFst e (M.submatrix f' f') = embFst (splitReg (chainInterval n s (s + i + 1)) q) M) ∧
      ∀ u, embFst e (embSnd (Equiv.refl _) u) = PathGap.gateAt ⟨s + i - 1, by omega⟩ u := by
  let i₀ : Fin (n - 1) := ⟨s + i - 1, by omega⟩
  have hvL : (siteL i₀).1 = s + i - 1 := rfl
  have hvR : (siteR i₀).1 = s + i - 1 + 1 := rfl
  have hL : siteL i₀ ∉ chainInterval n s (s + i - 1) := by
    rw [mem_chainInterval]
    omega
  have hR : siteR i₀ ∉ chainInterval n s (s + i - 1) := by
    rw [mem_chainInterval]
    omega
  have hB : ∀ k, k ∈ chainInterval n s (s + i) ↔ k ∈ chainInterval n s (s + i - 1) ∨ k = siteL i₀ := fun k => by
    rw [mem_chainInterval, mem_chainInterval, Fin.ext_iff]
    omega
  have hC : ∀ k, k ∈ chainInterval n s (s + i + 1) ↔
      k ∈ chainInterval n s (s + i - 1) ∨ k = siteL i₀ ∨ k = siteR i₀ := fun k => by
    rw [mem_chainInterval, mem_chainInterval, Fin.ext_iff, Fin.ext_iff]
    omega
  exact exists_edgeSplitting hL hR hB hC

end StrongKDesign

end
