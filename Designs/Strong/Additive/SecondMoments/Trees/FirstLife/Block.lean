import Designs.Strong.Additive.SecondMoments.Trees.Chain.Word
import RqcLean.Probability.IIDFibre

/-!
# The interleaved model at a site with long class words, and blocks of the children

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Chain/Word.lean`. At a site `z`, a class pattern
`pat : Fin L → OwnClass z` and class words of length `L + ℓ` (so that a block of `ℓ` letters read at any clock fits)
give the real-time own-gate word `rtOwn pat γ` of length `L`.

## Main definitions (namespace `StrongDesign`)

* `ChildOf root par z`: the children of `z` as a type; `firstChildCls c`: the class of a child.
* `rtOwn pat γ`: the real-time own-gate word; `firstW q pat γ`: the weight of a pattern and class words
  (`∏ classRho * ∏ classW`).
* `childBlock pat γ c t`: the `ℓ` letters of the class word of the child `c` that start at the clock of `c` at
  real time `t` (an `Rqc.skipBlock`).

## Main results

* `IsDaryTree.sum_firstW_rt`: `∑ pat, ∑ γ, firstW q pat γ * F (rtOwn pat γ) = wordEx (ownW q root par z) L F`.
* `IsDaryTree.sum_firstW_block`: if `G` and the block times `θ c` do not change when, for each child `c`, the
  letters of class `c` at real times `≥ θ c ω` are changed (as long as `G ω ≠ 0`), then
  `∑ pat, ∑ γ, firstW * G (rtOwn) * ∏ c, f c (childBlock … c (θ c …)) =
    wordEx (ownW z) L G * ∏ c, wordEx (ownW c) ℓ (f c)`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- The children of `z`, as a type. -/
abbrev ChildOf (root : Fin n) (par : Fin n → Fin n) (z : Fin n) := {c : Fin n // c ∈ daryChildren root par z}

/-- The class of a child. -/
abbrev firstChildCls {z : Fin n} (c : ChildOf root par z) : OwnClass root par z := ⟨some c.1, c.2⟩

theorem firstChildCls_injective {z : Fin n} : Function.Injective (firstChildCls (root := root) (par := par) (z := z)) := by
  intro c c' h
  exact Subtype.ext (Option.some.inj (congrArg Subtype.val h))

/-- A product over the classes at `z` whose factor at `none` is `1` is a product over the children. -/
theorem prod_ownClass {M : Type*} [CommMonoid M] {z : Fin n} (φ : OwnClass root par z → M)
    (hnone : ∀ h, φ ⟨none, h⟩ = 1) : ∏ i, φ i = ∏ c : ChildOf root par z, φ (firstChildCls c) := by
  refine (Fintype.prod_of_injective firstChildCls firstChildCls_injective _ φ ?_ fun _ => rfl).symm
  rintro ⟨_ | c, hc⟩ hx
  · exact hnone hc
  · exact absurd ⟨⟨c, hc⟩, rfl⟩ hx

theorem classCount_le_add {z : Fin n} {L : ℕ} (pat : Fin L → OwnClass root par z) (ℓ : ℕ) (i : OwnClass root par z) :
    Rqc.classCount pat i ≤ L + ℓ :=
  (Rqc.classCount_le pat i).trans (Nat.le_add_right _ _)

theorem classCount_add_le {z : Fin n} {L : ℕ} (pat : Fin L → OwnClass root par z) (ℓ : ℕ) (i : OwnClass root par z) :
    Rqc.classCount pat i + ℓ ≤ L + ℓ :=
  Nat.add_le_add_right (Rqc.classCount_le pat i) ℓ

/-- The real-time own-gate word of a pattern and class words of length `L + ℓ`. -/
def rtOwn {z : Fin n} {L ℓ : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) : Fin L → OwnGate root par z :=
  fun t => classToOwn root par z (Rqc.rtWord pat (classCount_le_add pat ℓ) γ t)

/-- The weight of a pattern and class words. -/
def firstW (q : ℕ) {z : Fin n} {L N : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin N → ClassGate root par z i.1) : ℝ :=
  (∏ t, classRho root par z (pat t).1) * ∏ i, ∏ k, classW q root par z i.1 (γ i k)

/-- The `ℓ` letters of the class word of the child `c` starting at the clock of `c` at real time `t`. -/
def childBlock {z : Fin n} {L ℓ : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (c : ChildOf root par z) (t : ℕ) :
    Fin ℓ → OwnGate root par c.1 :=
  Rqc.skipBlock (β := fun i : OwnClass root par z => ClassGate root par z i.1) (ℓ := fun _ => ℓ)
    (N := fun _ => L + ℓ) pat (classCount_add_le pat ℓ) (firstChildCls c) t
    (γ (firstChildCls c))

/-- The edge of a letter of the real-time word lies in its class. -/
theorem rtOwn_mem {z : Fin n} {L ℓ : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (t : Fin L) :
    (rtOwn pat γ t).1.1 ∈ classEdges root par z (pat t).1 :=
  (Rqc.rtWord pat (classCount_le_add pat ℓ) γ t).2.2

/-- Block times by class: `L` for the class `none`. -/
def clsTime {z : Fin n} {L : ℕ} (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (ω : Fin L → OwnGate root par z) : OwnClass root par z → ℕ
  | ⟨none, _⟩ => L
  | ⟨some c, hc⟩ => θ ⟨c, hc⟩ ω

/-- Block functions by class: `1` for the class `none`. -/
def clsFn {z : Fin n} {ℓ : ℕ} (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) :
    ∀ i : OwnClass root par z, (Fin ℓ → ClassGate root par z i.1) → ℝ
  | ⟨none, _⟩ => fun _ => 1
  | ⟨some c, hc⟩ => f ⟨c, hc⟩

namespace IsDaryTree

/-- **Interleaving with long class words.** -/
theorem sum_firstW_rt (T : IsDaryTree d H root par ht) (q : ℕ) (z : Fin n) (L ℓ : ℕ)
    (F : (Fin L → OwnGate root par z) → ℝ) :
    ∑ pat : Fin L → OwnClass root par z, ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
      firstW q pat γ * F (rtOwn pat γ) = Rqc.wordEx (ownW q root par z) L F := by
  rw [T.wordEx_ownW_ilv q z L F]
  refine sum_congr rfl fun pat _ => ?_
  simp only [firstW, mul_assoc]
  rw [← mul_sum, ← mul_sum]
  congr 1
  have h1 := Rqc.sum_rtWord_first pat (classCount_le_add pat ℓ) (fun i : OwnClass root par z => classW q root par z i.1)
    (fun i => T.sum_classW q i) (fun ω => F (fun t => classToOwn root par z (ω t)))
  have h2 := Rqc.sum_rtWord_first (N := fun _ => L) pat (fun i => Rqc.classCount_le pat i)
    (fun i : OwnClass root par z => classW q root par z i.1)
    (fun i => T.sum_classW q i) (fun ω => F (fun t => classToOwn root par z (ω t)))
  exact h1.trans h2.symm

end IsDaryTree

/-! ## Blocks of the children -/

section Blocks

variable {z : Fin n} {L ℓ : ℕ}

/-- The block times of a pattern and class words: `clsTime θ` of the real-time word when `G ≠ 0`, `L`
otherwise. -/
def blkTime (G : (Fin L → OwnGate root par z) → ℝ) (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (pat : Fin L → OwnClass root par z) (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (i : OwnClass root par z) : ℕ :=
  if G (rtOwn pat γ) ≠ 0 then clsTime θ (rtOwn pat γ) i else L

/-- The block starts: the clocks at the block times. -/
def blkStart (G : (Fin L → OwnGate root par z) → ℝ) (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (pat : Fin L → OwnClass root par z) (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (i : OwnClass root par z) : ℕ :=
  Rqc.clockAt pat i (blkTime G θ pat γ i)

theorem blkStart_add_le (G : (Fin L → OwnGate root par z) → ℝ)
    (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (i : OwnClass root par z) :
    blkStart G θ pat γ i + ℓ ≤ L + ℓ :=
  Nat.add_le_add_right ((Rqc.clockAt_le_classCount pat i _).trans (Rqc.classCount_le pat i)) ℓ

theorem blkStart_of_ne (G : (Fin L → OwnGate root par z) → ℝ)
    (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (h0 : G (rtOwn pat γ) ≠ 0)
    (i : OwnClass root par z) : blkStart G θ pat γ i = Rqc.clockAt pat i (clsTime θ (rtOwn pat γ) i) := by
  unfold blkStart blkTime
  rw [ite_eq_left h0]

theorem blkStart_of_eq (G : (Fin L → OwnGate root par z) → ℝ)
    (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (h0 : G (rtOwn pat γ) = 0)
    (i : OwnClass root par z) : blkStart G θ pat γ i = Rqc.clockAt pat i L := by
  unfold blkStart blkTime
  rw [ite_eq_right (by rw [h0]; simp)]

theorem childBlock_eq (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (c : ChildOf root par z) (t : ℕ) :
    childBlock pat γ c t = Rqc.blockAt (γ (firstChildCls c)) (Rqc.clockAt pat (firstChildCls c) t)
      ((Nat.add_le_add_right (Rqc.clockAt_le_classCount pat _ t) ℓ).trans (classCount_add_le pat ℓ _)) := rfl

theorem rtOwn_overwrite (pat : Fin L → OwnClass root par z) (m : OwnClass root par z → ℕ)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (b : ∀ i : OwnClass root par z, Fin ℓ → ClassGate root par z i.1) (t : Fin L)
    (h : Rqc.clockAt pat (pat t) t < m (pat t)) :
    rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) m γ b) t = rtOwn pat γ t := by
  unfold rtOwn
  rw [Rqc.rtWord_overwrite pat _ m γ b t h]

theorem rtOwn_overwrite_dev (G : (Fin L → OwnGate root par z) → ℝ)
    (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (b : ∀ i : OwnClass root par z, Fin ℓ → ClassGate root par z i.1) (h0 : G (rtOwn pat γ) ≠ 0) (t : Fin L) :
    rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b) t = rtOwn pat γ t ∨
      ∃ c : ChildOf root par z, θ c (rtOwn pat γ) ≤ t ∧ (rtOwn pat γ t).1.1 ∈ ownEdges root par c.1 ∧
        (rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b) t).1.1 ∈ ownEdges root par c.1 := by
  by_cases hlt : Rqc.clockAt pat (pat t) t < blkStart G θ pat γ (pat t)
  · exact Or.inl (rtOwn_overwrite pat _ γ b t hlt)
  · right
    have hle : clsTime θ (rtOwn pat γ) (pat t) ≤ t := by
      by_contra hgt'
      have hgt := not_le.mp hgt'
      have := Rqc.clockAt_lt_of_lt pat hgt
      rw [blkStart_of_ne G θ pat γ h0] at hlt
      exact hlt this
    have hm1 := rtOwn_mem pat γ t
    have hm2 := rtOwn_mem pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b) t
    rcases hp : pat t with ⟨_ | c, hc⟩
    · rw [hp] at hle
      exact absurd hle (by simp only [clsTime]; omega)
    · rw [hp] at hle hm1 hm2
      exact ⟨⟨c, hc⟩, hle, hm1, hm2⟩

theorem blkStart_overwrite (G : (Fin L → OwnGate root par z) → ℝ)
    (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (hstab : ∀ ω ω' : Fin L → OwnGate root par z, G ω ≠ 0 →
      (∀ t : Fin L, ω' t = ω t ∨ ∃ c : ChildOf root par z, θ c ω ≤ t ∧ (ω t).1.1 ∈ ownEdges root par c.1 ∧
        (ω' t).1.1 ∈ ownEdges root par c.1) → G ω' = G ω ∧ ∀ c, θ c ω' = θ c ω)
    (pat : Fin L → OwnClass root par z) (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (b : ∀ i : OwnClass root par z, Fin ℓ → ClassGate root par z i.1) :
    blkStart G θ pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b) = blkStart G θ pat γ ∧
      G (rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b)) = G (rtOwn pat γ) := by
  by_cases h0 : G (rtOwn pat γ) ≠ 0
  · obtain ⟨hG1, hθ⟩ := hstab _ _ h0 (rtOwn_overwrite_dev G θ pat γ b h0)
    refine ⟨?_, hG1⟩
    have h0' : G (rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b)) ≠ 0 := by
      rw [hG1]; exact h0
    funext i
    rw [blkStart_of_ne G θ pat _ h0' i, blkStart_of_ne G θ pat γ h0 i]
    congr 1
    rcases i with ⟨_ | c, hc⟩
    · rfl
    · exact hθ ⟨c, hc⟩
  · have h0 : G (rtOwn pat γ) = 0 := not_not.mp h0
    have hall : rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b) = rtOwn pat γ := by
      funext t
      refine rtOwn_overwrite pat _ γ b t ?_
      rw [blkStart_of_eq G θ pat γ h0]
      exact Rqc.clockAt_lt_of_lt pat t.2
    have h0' : G (rtOwn pat (Rqc.overwrite (ℓ := fun _ => ℓ) (blkStart G θ pat γ) γ b)) = 0 := by
      rw [hall]; exact h0
    refine ⟨?_, by rw [hall]⟩
    funext i
    rw [blkStart_of_eq G θ pat _ h0' i, blkStart_of_eq G θ pat γ h0 i]

end Blocks

namespace IsDaryTree

theorem clsFn_none {z : Fin n} {ℓ : ℕ}
    (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) (h : z ≠ root) :
    clsFn f ⟨none, h⟩ = fun _ => 1 := rfl

theorem prod_clsFn_wordEx (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} {ℓ : ℕ}
    (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) :
    ∏ i : OwnClass root par z, Rqc.wordEx (classW q root par z i.1) ℓ (clsFn f i) =
      ∏ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f c) := by
  rw [prod_ownClass (fun i => Rqc.wordEx (classW q root par z i.1) ℓ (clsFn f i)) fun h => by
    rw [clsFn_none f h]
    exact Rqc.wordEx_const (T.sum_classW q ⟨none, h⟩) ℓ 1]
  rfl

/-- One pattern. -/
theorem sum_firstW_block_pat (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} {L ℓ : ℕ}
    (G : (Fin L → OwnGate root par z) → ℝ) (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (hstab : ∀ ω ω' : Fin L → OwnGate root par z, G ω ≠ 0 →
      (∀ t : Fin L, ω' t = ω t ∨ ∃ c : ChildOf root par z, θ c ω ≤ t ∧ (ω t).1.1 ∈ ownEdges root par c.1 ∧
        (ω' t).1.1 ∈ ownEdges root par c.1) → G ω' = G ω ∧ ∀ c, θ c ω' = θ c ω)
    (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) (pat : Fin L → OwnClass root par z) :
    ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
        (∏ i, ∏ k, classW q root par z i.1 (γ i k)) * G (rtOwn pat γ) *
          ∏ i, clsFn f i (Rqc.blockAt (γ i) (blkStart G θ pat γ i) (blkStart_add_le G θ pat γ i)) =
      (∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
        (∏ i, ∏ k, classW q root par z i.1 (γ i k)) * G (rtOwn pat γ)) *
          ∏ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f c) := by
  rw [← T.prod_clsFn_wordEx q f]
  exact Rqc.sum_mul_prod_blockAt (N := fun _ => L + ℓ) (ℓ := fun _ => ℓ)
    (fun i : OwnClass root par z => classW q root par z i.1) (fun i => T.sum_classW q i) (blkStart G θ pat)
    (blkStart_add_le G θ pat) (fun γ => G (rtOwn pat γ)) (blkStart_overwrite G θ hstab pat) (clsFn f)

theorem prod_clsFn_blockAt {z : Fin n} {L ℓ : ℕ}
    (G : (Fin L → OwnGate root par z) → ℝ) (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (h0 : G (rtOwn pat γ) ≠ 0) :
    ∏ i, clsFn f i (Rqc.blockAt (γ i) (blkStart G θ pat γ i) (blkStart_add_le G θ pat γ i)) =
      ∏ c : ChildOf root par z, f c (childBlock pat γ c (θ c (rtOwn pat γ))) := by
  rw [prod_ownClass (fun i => clsFn f i (Rqc.blockAt (γ i) (blkStart G θ pat γ i) (blkStart_add_le G θ pat γ i)))
    fun h => by rw [clsFn_none f h]]
  refine prod_congr rfl fun c _ => ?_
  rw [childBlock_eq]
  exact congrArg (clsFn f (firstChildCls c)) (Rqc.blockAt_congr _ (blkStart_of_ne G θ pat γ h0 _) _)

/-- **Blocks of the children.** -/
theorem sum_firstW_block (T : IsDaryTree d H root par ht) (q : ℕ) (z : Fin n) {L ℓ : ℕ}
    (G : (Fin L → OwnGate root par z) → ℝ) (θ : ChildOf root par z → (Fin L → OwnGate root par z) → ℕ)
    (hstab : ∀ ω ω' : Fin L → OwnGate root par z, G ω ≠ 0 →
      (∀ t : Fin L, ω' t = ω t ∨ ∃ c : ChildOf root par z, θ c ω ≤ t ∧ (ω t).1.1 ∈ ownEdges root par c.1 ∧
        (ω' t).1.1 ∈ ownEdges root par c.1) → G ω' = G ω ∧ ∀ c, θ c ω' = θ c ω)
    (f : ∀ c : ChildOf root par z, (Fin ℓ → OwnGate root par c.1) → ℝ) :
    ∑ pat : Fin L → OwnClass root par z, ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
      firstW q pat γ * G (rtOwn pat γ) * ∏ c : ChildOf root par z, f c (childBlock pat γ c (θ c (rtOwn pat γ))) =
      Rqc.wordEx (ownW q root par z) L G * ∏ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f c) := by
  rw [← T.sum_firstW_rt q z L ℓ G, Finset.sum_mul]
  refine sum_congr rfl fun pat _ => ?_
  have hterm : ∀ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
      firstW q pat γ * G (rtOwn pat γ) * ∏ c : ChildOf root par z, f c (childBlock pat γ c (θ c (rtOwn pat γ))) =
        (∏ t, classRho root par z (pat t).1) * ((∏ i, ∏ k, classW q root par z i.1 (γ i k)) *
          G (rtOwn pat γ) * ∏ i, clsFn f i (Rqc.blockAt (γ i) (blkStart G θ pat γ i) (blkStart_add_le G θ pat γ i))) := by
    intro γ
    by_cases h0 : G (rtOwn pat γ) = 0
    · rw [h0]
      simp only [mul_zero, zero_mul]
    · rw [prod_clsFn_blockAt G θ f pat γ h0, firstW]
      ring
  have hs : ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
      firstW q pat γ * G (rtOwn pat γ) = (∏ t, classRho root par z (pat t).1) *
        ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
          (∏ i, ∏ k, classW q root par z i.1 (γ i k)) * G (rtOwn pat γ) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun γ _ => by rw [firstW, mul_assoc]
  simp only [hterm]
  rw [← Finset.mul_sum, T.sum_firstW_block_pat q G θ hstab f pat, hs]
  ring

end IsDaryTree

end StrongDesign
