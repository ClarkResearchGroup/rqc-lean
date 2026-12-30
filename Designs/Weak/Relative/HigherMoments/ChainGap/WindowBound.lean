import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.KCopies.Step2GatesToRegion.RegionNorms
import Designs.Weak.Relative.HigherMoments.ChainGap.Statement
import Designs.Weak.Relative.SecondMoments.WindowGap
import RqcLean.Matrix.Projections.AnyOrder

/-!
# The spectral gap of nearest-neighbour circuits on an open chain: proof

Proofs of `ChainWindowGap` and `ChainWindowProductGap` (`Statement.lean`). Let `M` be the `k`-copy average of a list of
gates on neighbouring sites of an open chain of `n` sites, in which every pair of neighbours occurs, and let `E` be the
global twirl. Then `‖M X - E X‖ ≤ 2q/(q² + 1) · cos(π/n) ‖X‖`.

## Proof

The averages `E_i` over a gate on the pair `(i, i + 1)`, `i < n - 1`, are orthogonal projections for the
Hilbert–Schmidt inner product, and the operators fixed by all of them are those fixed by `E`
(`haarCE_eq_self_iff_pathEdge`). Averages over pairs without a common site commute. For neighbours, the three-site
bound gives `‖E_{i+1} E_i - G‖ ≤ q/(q² + 1)`, where `G` is the average over a unitary on the three sites `i`, `i + 1`,
`i + 2`. The bound for products of such projections in any order is `Rqc.hsRe_path_seqComp_sub_le`
(`RqcLean/Matrix/Projections/AnyOrder.lean`).

The three-site bound `PathGap.ThreeSiteBound q k` holds for `q ≥ 3` and for `q = 2`, `k ≤ 3` (`threeSiteBound_of`). It
is the only hypothesis on `q` and `k`, besides `q ≥ 2`.

## Main results

* **`hsN_chanList_sub_haarCE_le_of_onChain`**: the bound for one list of gates, from the three-site bound, in every
  sector `(p, p')` and with a reference system.
* **`chainWindowProductGap : ChainWindowProductGap`**, **`chainWindowGap : ChainWindowGap`**.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw)

variable {n q : ℕ}

/-! ## Lists of gates on the chain -/

/-- A gate on two neighbouring sites acts on a pair `(i, i + 1)`. -/
theorem exists_pathEdge_of_onChain {e : Edge n} (he : e.1.1.val + 1 = e.1.2.val ∨ e.1.2.val + 1 = e.1.1.val) :
    ∃ i, edgeSym e = edgeSym (pathEdge n i) := by
  rcases he with h | h
  · refine ⟨⟨e.1.1.1, by have := e.1.2.2; omega⟩, ?_⟩
    exact Sym2.eq_iff.2 (Or.inl ⟨rfl, Fin.ext h.symm⟩)
  · refine ⟨⟨e.1.2.1, by have := e.1.1.2; omega⟩, ?_⟩
    exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext h.symm, rfl⟩)

/-- In a list of gates on the chain that connects all sites every pair `(i, i + 1)` occurs. -/
theorem exists_mem_pathEdge_of_isWindow {W : List (Edge n)} (hC : OnChain W) (hW : IsWindow W) (i : Fin (n - 1)) :
    ∃ e ∈ W, edgeSym e = edgeSym (pathEdge n i) := by
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin n), V = Finset.univ.filter fun j => j.1 ≤ i.1 := ⟨_, rfl⟩
  have hmem : ∀ j, j ∈ V ↔ j.1 ≤ i.1 := fun j => by simp [hV]
  have hi := i.2
  have hV' : ¬ Absorbed V := by
    rintro (h | h)
    · exact absurd ((hmem ⟨i.1, by omega⟩).2 le_rfl) (h ▸ Finset.notMem_empty _)
    · have h1 := (hmem ⟨i.1 + 1, by omega⟩).1 (h ▸ Finset.mem_univ _)
      exact absurd h1 (Nat.not_succ_le_self i.1)
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hW hV'
  refine ⟨e, he, ?_⟩
  rw [IsConflict, hmem, hmem] at hc
  rcases hC e he with h | h
  · exact Sym2.eq_iff.2 (Or.inl ⟨Fin.ext (by show e.1.1.1 = i.1; omega), Fin.ext (by show e.1.2.1 = i.1 + 1; omega)⟩)
  · exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext (by show e.1.1.1 = i.1 + 1; omega), Fin.ext (by show e.1.2.1 = i.1; omega)⟩)

section Twirls

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The average over a list of gates on the chain is a composition of the averages over the pairs `(i, i + 1)`. -/
theorem exists_seqComp_of_onChain {W : List (Edge n)} (hC : OnChain W) : ∃ l : List (Fin (n - 1)),
    (∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      chanList p p' α W X = Rqc.seqComp (fun i => gateCE p p' α (pathEdge n i)) l X) ∧
    ∀ i, (∃ e ∈ W, edgeSym e = edgeSym (pathEdge n i)) → ∃ j ∈ l, edgeSym (pathEdge n j) = edgeSym (pathEdge n i) := by
  induction W with
  | nil => exact ⟨[], fun _ => rfl, fun i ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
  | cons e W ih =>
    obtain ⟨l, h1, h2⟩ := ih fun f hf => hC f (List.mem_cons_of_mem e hf)
    obtain ⟨j, hj⟩ := exists_pathEdge_of_onChain (hC e List.mem_cons_self)
    refine ⟨j :: l, fun X => ?_, fun i ⟨f, hf, hfi⟩ => ?_⟩
    · rw [chanList_cons, h1, Rqc.seqComp_cons, gateCE_eq_of_edgeSym_eq p p' α hj]
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨j, List.mem_cons_self, hj.symm.trans hfi⟩
      · obtain ⟨j', hj', h⟩ := h2 i ⟨f, hf, hfi⟩
        exact ⟨j', List.mem_cons_of_mem j hj', h⟩

/-- Different pairs `(i, i + 1)` are different edges. -/
theorem pathEdge_edgeSym_injective {i j : Fin (n - 1)} (h : edgeSym (pathEdge n i) = edgeSym (pathEdge n j)) :
    i = j := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.ext (congrArg (fun x : Fin n => x.1) h1)
  · have e1 : i.1 = j.1 + 1 := congrArg Fin.val h1
    have e2 : i.1 + 1 = j.1 := congrArg Fin.val h2
    omega

/-! ## The averages over the pairs -/

/-- For `q ≥ 2` and `n ≥ 2` the global twirl fixes `X` if and only if the averages over all pairs `(i, i + 1)` do. -/
theorem haarCE_eq_self_iff_pathEdge (hq : 2 ≤ q) (hn : 2 ≤ n)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α X = X ↔ ∀ i, gateCE p p' α (pathEdge n i) X = X := by
  refine ⟨fun h i => by rw [← h, gateCE_haarCE], fun h => ?_⟩
  -- the first `c` sites, for `c = 2, …, n`
  obtain ⟨first, hfirst⟩ : ∃ first : ℕ → Finset (Fin n), ∀ c j, j ∈ first c ↔ j.1 < c :=
    ⟨fun c => Finset.univ.filter fun j => j.1 < c, fun c j => by simp⟩
  have hpair : ∀ i : Fin (n - 1), regionCE p p' α {(pathEdge n i).1.1, (pathEdge n i).1.2} X = X := fun i => by
    rw [← gateCE_eq_regionCE_pair, h i]
  have hmem : ∀ (i : Fin (n - 1)) (j : Fin n), j ∈ ({(pathEdge n i).1.1, (pathEdge n i).1.2} : Finset (Fin n)) ↔
      j.1 = i.1 ∨ j.1 = i.1 + 1 := fun i j => by simp [pathEdge, Fin.ext_iff]
  have key : ∀ c, 2 ≤ c → c ≤ n → regionCE p p' α (first c) X = X := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro _
      have e : first 2 = {(pathEdge n ⟨0, by omega⟩).1.1, (pathEdge n ⟨0, by omega⟩).1.2} := by
        ext j
        rw [hfirst, hmem]
        show j.1 < 2 ↔ j.1 = 0 ∨ j.1 = 0 + 1
        omega
      rw [e]
      exact hpair _
    | succ c hc ih =>
      intro hcn
      obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), i.1 + 1 = c := ⟨⟨c - 1, by omega⟩, by show c - 1 + 1 = c; omega⟩
      have e : first (c + 1) = first c ∪ {(pathEdge n i).1.1, (pathEdge n i).1.2} := by
        ext j
        rw [Finset.mem_union, hfirst, hfirst, hmem]
        omega
      rw [e]
      refine regionCE_union_fixed p p' α hq ⟨(pathEdge n i).1.1, Finset.mem_inter.2 ⟨?_, ?_⟩⟩ (ih (by omega)) (hpair i)
      · rw [hfirst]
        show i.1 < c
        omega
      · exact Finset.mem_insert_self _ _
  have hu : first n = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => (hfirst n j).2 j.2
  rw [haarCE_eq_regionCE_univ, ← hu]
  exact key n hn le_rfl

/-- The three-site bound for neighbouring pairs `(i, i + 1)` and `(i + 1, i + 2)` anywhere on the chain. -/
theorem exists_regionCE_of_neighbours (h3 : PathGap.ThreeSiteBound q (p + p')) (i j : Fin (n - 1))
    (hij : i.1 + 1 = j.1) :
    ∃ G : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      Rqc.IsHSProjection G ∧ (∀ X, gateCE p p' α (pathEdge n i) (G X) = G X) ∧
      (∀ X, gateCE p p' α (pathEdge n j) (G X) = G X) ∧
      ∀ X, Rqc.hsRe (gateCE p p' α (pathEdge n j) (gateCE p p' α (pathEdge n i) X) - G X)
          (gateCE p p' α (pathEdge n j) (gateCE p p' α (pathEdge n i) X) - G X) ≤
        PathGap.overlap q ^ 2 * Rqc.hsRe X X := by
  obtain ⟨a, ha⟩ : ∃ a, a = (pathEdge n j).1.2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (pathEdge n i).1.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (pathEdge n i).1.1 := ⟨_, rfl⟩
  have hb' : (pathEdge n j).1.1 = b := by
    rw [hb]
    exact Fin.ext hij.symm
  have va : a.1 = j.1 + 1 := by rw [ha]; rfl
  have vb : b.1 = i.1 + 1 := by rw [hb]; rfl
  have vc : c.1 = i.1 := by rw [hc]; rfl
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  refine ⟨regionCE p p' α {a, b, c}, Rqc.isHSProjection_groupTwirl _ _, fun X => ?_, fun X => ?_, fun X => ?_⟩
  · exact gateCE_regionCE p p' α _ (by rw [← hc]; simp) (by rw [← hb]; simp) X
  · exact gateCE_regionCE p p' α _ (by rw [hb']; simp) (by rw [← ha]; simp) X
  · have h := hsN_regionCE_three_le_of_threeSiteBound p p' α h3 hab hac hbc X
    rw [gateCE_eq_regionCE_pair α p p' (pathEdge n j), gateCE_eq_regionCE_pair α p p' (pathEdge n i), hb',
      ← ha, ← hb, ← hc, Finset.pair_comm b a, Finset.pair_comm c b]
    exact h

/-- **Nearest-neighbour gates in any order.** Let `W` be a list of gates on neighbouring sites of the open chain of
`n ≥ 2` sites that connects all sites. If the three-site bound holds at the order `p + p'`, then
`‖M X - E X‖² ≤ (2q/(q² + 1) · cos(π/n))² ‖X‖²` for the average `M` over `W` and every `X`. -/
theorem hsN_chanList_sub_haarCE_le_of_onChain (hq : 2 ≤ q) (hn : 2 ≤ n) (h3 : PathGap.ThreeSiteBound q (p + p'))
    {W : List (Edge n)} (hC : OnChain W) (hW : IsWindow W) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α W X - haarCE p p' α X) ≤ twoCopyRate q n ^ 2 * hsN X := by
  obtain ⟨l, h1, h2⟩ := exists_seqComp_of_onChain (q := q) p p' α hC
  have hl : ∀ i, i ∈ l := fun i => by
    obtain ⟨j, hj, h⟩ := h2 i (exists_mem_pathEdge_of_isWindow hC hW i)
    exact pathEdge_edgeSym_injective h ▸ hj
  have h := Rqc.hsRe_path_seqComp_sub_le (N := n - 1) (by omega) (E := fun i => gateCE p p' α (pathEdge n i))
    (F := haarCE p p' α) (fun i => Rqc.isHSProjection_groupTwirl _ _) (Rqc.isHSProjection_groupTwirl _ _)
    (haarCE_eq_self_iff_pathEdge p p' α hq hn) (fun i j hij Y => gateCE_comm p p' α (fun ht => ?_) Y)
    (PathGap.overlap_nonneg q) (exists_regionCE_of_neighbours p p' α h3) hl X
  · have hN : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    have e : twoCopyRate q n = 2 * PathGap.overlap q * Real.cos (Real.pi / n) := by
      unfold twoCopyRate PathGap.overlap
      rw [mul_div_assoc]
    rw [h1, e, ← hN]
    exact h
  · simp only [Touches, pathEdge, Fin.ext_iff] at ht
    omega

end Twirls

/-! ## The theorems -/

/-- The three-site bound holds for `q ≥ 3` and every number of copies, and for `q = 2` and at most three copies. -/
theorem threeSiteBound_of {k : ℕ} (h : 3 ≤ q ∨ q = 2 ∧ k ≤ 3) : PathGap.ThreeSiteBound q k := by
  rcases h with h | ⟨rfl, h⟩
  · exact PathGap.threeSiteTheorem q k h
  · exact PathGap.threeSiteBound_two h

/-- **The gap of a product of different blocks**: the proof of `ChainWindowProductGap`. -/
theorem chainWindowProductGap : ChainWindowProductGap := by
  intro q n k L T S hqk hn hS R _ _ X
  rw [pow_mul]
  refine sqNorm_moment_sub_le_of_windows (sq_nonneg (twoCopyRate q n)) (fun {B} hB {Y} hY => ?_) hS X
  have h := hsN_chanList_sub_haarCE_le_of_onChain k 0 R (by omega) hn (threeSiteBound_of hqk) hB.1 hB.2 Y
  rwa [hY, sub_zero] at h

/-- **The spectral gap of nearest-neighbour circuits on an open chain**: the proof of `ChainWindowGap`. -/
theorem chainWindowGap : ChainWindowGap := by
  intro q n k L S hqk hn hC hW R _ _ X
  have h := chainWindowProductGap q n k L 1 S hqk hn
    ((hasWindows_iff S 1 _).2 (hasWindowsL_succ.2 ⟨[], List.ofFn S, [], ⟨hC, hW⟩, hasWindowsL_zero _ _, by simp⟩)) R X
  rwa [mul_one] at h

end StrongKDesign

end
