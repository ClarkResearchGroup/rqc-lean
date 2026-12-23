import StrongKDesign.Tools.ScaleChain.ScaleStatic
import StrongKDesign.Tools.ScaleChain.WeightDefs

/-!
# The terms of the one-gate inequality, and sums over the starts

Common part of `potential_step` (`StrongKDesign/Tools/ScaleChain/PotentialStep.lean`) and `change_of_scale`
(`StrongKDesign/Tools/ScaleChain/ChangeOfScale.lean`). The labels (E1) to (E8) are those of `DecayData`
(`StrongKDesign/Tools/ScaleChain/Data.lean`). `E` is the number of edges of `G`.

## Main definitions

* `Geo d G c K`: the standing assumptions. `G` is connected with at least two sites, every cut has at least `c ≥ 1`
  edges, and the size cut-off `K` lies strictly between the maximal block size and `n`.
* `LS B κ K mu σ m`: the sum of `gLev` with source `σ` over the starts with a block that is active at cut level `κ`.
* `QK`: the inner operator at cut level `κ`. `exitS`, `stopS`, `srcS`: the exits, stops and entropy source in (E1).
* `phi0 G c κ`: the number of classes, and `0` at `κ = c`, where the whole graph is one class.

## Main results

* `H_split`: (E1) at an active set, split into inner operator, exits, stops and source.
* `LS_shift`: splitting off the first gate in `LS`.
* `static_a`, `static_b`: the sum of the edge entropies against the gate entropies and Bell defects, and the global
  entropy against the sum of the edge entropies.
* `WeightHyp.one_le_R`, `R_erase_le`, `R_insert_le`, `R_le_pow`: bounds of the size function `Rw`.
* `classes_card_mono`, `classes_card_le`: the number of classes grows with the cut level and is at most `n`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Shared notation -/

/-- The standing assumptions on the graph and the cut-offs in `potential_step` and `change_of_scale`. -/
structure Geo (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K : ℕ) : Prop where
  conn : G.Connected
  two : 2 ≤ n
  aK : d.a < K
  Kn : K < n
  c1 : 1 ≤ c
  cut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card

open Classical in
/-- The sum of `gLev` over the starts with an active block. -/
def LS (B : Blocks G d.a d.mult) (κ K : ℕ) (mu : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) : ℝ :=
  ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
    gLev G κ K d.lam G.edgeFinset.card mu σ m (start G B f)

open Classical in
/-- The number of boundary pairs of `A` that leave their class. -/
def xc (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ : ℕ) (A : Finset (Fin n)) : ℕ :=
  ((bd G A).filter fun p => ¬ Linked G κ p.1 p.2).card

open Classical in
/-- The exits in (E1). -/
def exitS (Y : DecayData d G) (κ t : ℕ) (s : State (Fin n)) : ℝ :=
  1 / G.edgeFinset.card * ∑ p ∈ (bd G s.1).filter (fun p => ¬ Linked G κ p.1 p.2),
    (d.lam / 2 * (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1)) +
      d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * Y.D t (insert p.2 s.1))

open Classical in
/-- The stops in (E1). -/
def stopS (Y : DecayData d G) (κ K t : ℕ) (s : State (Fin n)) : ℝ :=
  d.lam / (2 * G.edgeFinset.card) *
    ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1)), Y.H t (insert p.2 s.1)

/-- The entropy source in (E1), over all boundary pairs. -/
def srcS (Y : DecayData d G) (t : ℕ) (s : State (Fin n)) : ℝ :=
  d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) / G.edgeFinset.card * ∑ p ∈ bd G s.1, Y.D t (insert p.2 s.1)

open Classical in
/-- Stops that fill a class of at most `K` sites, with the weight `b₁^|·|`. -/
def stopClass (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ K : ℕ) (b₁ : ℝ) (s : State (Fin n)) : ℝ :=
  d.lam / (2 * G.edgeFinset.card) *
    ∑ p ∈ (bd G s.1).filter (fun p => insert p.2 s.1 ∈ classes G κ ∧ (insert p.2 s.1).card ≤ K),
      b₁ ^ (insert p.2 s.1).card

open Classical in
/-- Stops at size `K` inside a class, with the weight `b₁^|·|`. -/
def stopSize (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ K : ℕ) (b₁ : ℝ) (s : State (Fin n)) : ℝ :=
  d.lam / (2 * G.edgeFinset.card) *
    ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2 ∧ (insert p.2 s.1).card = K), b₁ ^ (insert p.2 s.1).card

open Classical in
/-- The inner operator at cut level `κ`. -/
def QK (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ K : ℕ) (φ : State (Fin n) → ℝ)
    (s : State (Fin n)) : ℝ :=
  Qs G (fun p => Linked G κ p.1 p.2) (Act G κ K) d.lam G.edgeFinset.card φ s

/-! ## Elementary facts -/

/-- The graph has an edge. -/
theorem Geo.E_pos {c K : ℕ} (h : Geo d G c K) : (0 : ℝ) < G.edgeFinset.card := by
  have h0 : (0 : ℕ) < n := by have := h.two; omega
  obtain ⟨p, hp⟩ := bd_nonempty G h.conn (A := {(⟨0, h0⟩ : Fin n)}) (x := ⟨0, h0⟩)
    (y := ⟨1, h.two⟩) (mem_singleton_self _) (by simp [Fin.ext_iff])
  have : 0 < G.edgeFinset.card := lt_of_lt_of_le (card_pos.2 ⟨p, hp⟩) (card_bd_le G _)
  exact_mod_cast this

/-- The boundary of a set has at most as many pairs as `G` has edges. -/
theorem bd_le_E (A : Finset (Fin n)) : ((bd G A).card : ℝ) ≤ G.edgeFinset.card := by
  exact_mod_cast card_bd_le G A

/-- A graph on `n` sites has at most `n²` edges. -/
theorem E_le_sq : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h1
  have h2 : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
  exact_mod_cast h1.trans h2

/-- `√λ < 1`. -/
theorem sqrt_lam_lt (hd : d.Valid) : 0 < 1 - √d.lam := by
  have := Real.sqrt_lt_sqrt hd.lam_pos.le hd.lam_lt
  rw [Real.sqrt_one] at this
  linarith

/-- The number of classes does not decrease with the cut level. -/
theorem classes_card_mono {κ κ' : ℕ} (h : κ ≤ κ') : (classes G κ).card ≤ (classes G κ').card := by
  classical
  have hsub : classes G κ ⊆ (classes G κ').image fun S => S.biUnion fun x => cls G κ x := by
    intro S hS
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    refine mem_image.2 ⟨cls G κ' x, cls_mem_classes κ' x, ?_⟩
    ext y
    simp only [mem_biUnion]
    constructor
    · rintro ⟨z, hz, hy⟩
      have hz' : z ∈ cls G κ x := mem_cls.2 (linked_anti h (mem_cls.1 hz))
      exact cls_eq_of_mem hz' ▸ hy
    · exact fun hy => ⟨x, self_mem_cls κ' x, hy⟩
  exact (card_le_card hsub).trans card_image_le

/-- There are at most `n` classes. -/
theorem classes_card_le (κ : ℕ) : (classes G κ).card ≤ n := by
  classical
  unfold classes
  exact card_image_le.trans (by simp)

/-- `LS` is additive in the source. -/
theorem LS_add (B : Blocks G d.a d.mult) (κ K : ℕ) (mu : ℝ) (σ τ : State (Fin n) → ℝ) (m : ℕ) :
    LS B κ K mu (fun s => σ s + τ s) m = LS B κ K mu σ m + LS B κ K mu τ m := by
  simp only [LS, gLev, gsum_add, sum_add_distrib]

/-- `LS` is homogeneous in the source. -/
theorem LS_const_mul (B : Blocks G d.a d.mult) (κ K : ℕ) (mu c : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) :
    LS B κ K mu (fun s => c * σ s) m = c * LS B κ K mu σ m := by
  simp only [LS, gLev, gsum_const_mul, mul_sum]

/-- `LS` is monotone in the source; only values at active sets matter. -/
theorem LS_mono (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (B : Blocks G d.a d.mult) {κ K : ℕ} {mu : ℝ}
    (hmu : 0 ≤ mu) {σ τ : State (Fin n) → ℝ} (h : ∀ s, Act G κ K s.1 → σ s ≤ τ s) (m : ℕ) :
    LS B κ K mu σ m ≤ LS B κ K mu τ m := by
  classical
  refine sum_le_sum fun f hf => ?_
  exact gsum_mono hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ K) h m (mem_filter.1 hf).2

/-- `LS` of a source that is nonnegative at active sets is nonnegative. -/
theorem LS_nonneg (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (B : Blocks G d.a d.mult) {κ K : ℕ} {mu : ℝ}
    (hmu : 0 ≤ mu) {σ : State (Fin n) → ℝ} (h : ∀ s, Act G κ K s.1 → 0 ≤ σ s) (m : ℕ) :
    0 ≤ LS B κ K mu σ m := by
  classical
  refine sum_nonneg fun f hf => ?_
  exact gsum_nonneg hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ K) h m (mem_filter.1 hf).2

open Classical in
/-- Splitting off the first gate: `LS` with `m + 1` gates is the sum of the source over the starts plus `1 + mu κ/E`
times `LS` with `m` gates of `QK` of the source. -/
theorem LS_shift (B : Blocks G d.a d.mult) (κ K : ℕ) (mu : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) :
    LS B κ K mu σ (m + 1) = ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), σ (start G B f) +
      (1 + mu * κ / G.edgeFinset.card) * LS B κ K mu (QK d G κ K σ) m := by
  rw [LS, LS, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun f _ => (gsum_shift _ _ _ _ _ _).symm

/-- `DD` is `LS` of the Bell defects, divided by the number of edges. -/
theorem DD_eq (Y : DecayData d G) (κ K : ℕ) (mu : ℝ) (t m : ℕ) :
    DD Y κ K mu t m = LS Y.B κ K mu (fun s => Y.H t s.1) m / G.edgeFinset.card := by
  rw [DD, LS, one_div, inv_mul_eq_div]

/-- If erasing one site from an active set leaves a set that is not active, then that set is empty. -/
theorem act_erase {κ K : ℕ} {A : Finset (Fin n)} (hA : Act G κ K A) {x : Fin n}
    (h : ¬ Act G κ K (A.erase x)) : A.erase x = ∅ := by
  obtain ⟨-, hK, z, hz⟩ := hA
  by_contra hne
  exact h ⟨nonempty_iff_ne_empty.2 hne, lt_of_le_of_lt (card_le_card (erase_subset _ _)) hK, z,
    lt_of_le_of_lt (erase_subset _ _) hz⟩

/-- The inequality (E1) at an active set, split into the inner operator, the exits, the stops and the source. -/
theorem H_split (Y : DecayData d G) {κ K : ℕ} (t : ℕ) {s : State (Fin n)} (hs : Act G κ K s.1) (hd : d.Valid) :
    Y.H (t + 1) s.1 ≤ QK d G κ K (fun u => Y.H t u.1) s + (exitS Y κ t s + stopS Y κ K t s + srcS Y t s) := by
  classical
  have h1 := Y.H_step t s.1 hs.1
  have hsplit : ∀ F : Fin n × Fin n → ℝ, ∑ p ∈ bd G s.1, F p =
      ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2), F p +
        ∑ p ∈ (bd G s.1).filter (fun p => ¬ Linked G κ p.1 p.2), F p :=
    fun F => (sum_filter_add_sum_filter_not _ _ _).symm
  have hin : ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2),
      (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1)) =
      ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2),
        ((if Act G κ K (minus s p).1 then Y.H t (minus s p).1 else 0) +
          (if Act G κ K (plus s p).1 then Y.H t (plus s p).1 else 0)) +
      ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1)),
        Y.H t (insert p.2 s.1) := by
    rw [← filter_filter, sum_filter (s := filter _ _), ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    change _ = ((if Act G κ K (s.1.erase p.1) then Y.H t (s.1.erase p.1) else 0) +
      (if Act G κ K (insert p.2 s.1) then Y.H t (insert p.2 s.1) else 0)) + _
    have he : (if Act G κ K (s.1.erase p.1) then Y.H t (s.1.erase p.1) else 0) = Y.H t (s.1.erase p.1) := by
      split_ifs with h
      · rfl
      · rw [act_erase hs h, Y.H_empty]
    rw [he]
    split_ifs <;> simp_all
  have hx0 : 0 ≤ d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) :=
    mul_nonneg hd.nonneg.1 (mul_nonneg (by positivity) (pow_nonneg hd.qi_pos.le _))
  have hexit : d.lam / (2 * G.edgeFinset.card) * ∑ p ∈ (bd G s.1).filter (fun p => ¬ Linked G κ p.1 p.2),
      (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1)) ≤ exitS Y κ t s := by
    rw [exitS, mul_sum, mul_sum]
    refine sum_le_sum fun p _ => ?_
    have := mul_nonneg hx0 (Y.D_nonneg t (insert p.2 s.1))
    have h2 : (0 : ℝ) ≤ 1 / G.edgeFinset.card := by positivity
    calc _ = 1 / (G.edgeFinset.card : ℝ) * (d.lam / 2 * (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1))) := by
          rw [mul_comm 2 (G.edgeFinset.card : ℝ), ← div_div]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2
  rw [Qe, hsplit, hin] at h1
  simp only [QK, Qs, stopS, srcS]
  linarith

/-- The set of sites is one class at the scale of the minimum cut. -/
theorem Geo.linked_c {c K : ℕ} (h : Geo d G c K) (x y : Fin n) : Linked G c x y := by
  have := cls_eq_univ h.cut x
  exact mem_cls.1 (this ▸ mem_univ y)

/-- There is at least one class. -/
theorem Geo.classes_pos {c K : ℕ} (h : Geo d G c K) (κ : ℕ) : 1 ≤ (classes G κ).card :=
  card_pos.2 ⟨_, cls_mem_classes κ ⟨0, by have := h.two; omega⟩⟩

/-- At the cut level `c` every block is active. -/
theorem Geo.card_starts_c {c K : ℕ} (h : Geo d G c K) (B : Blocks G d.a d.mult) {f : Sym2 (Fin n)}
    (hf : f ∈ G.edgeFinset) : Act G c K (B.A f) := by
  have hle := B.card_le f hf
  have hne : (B.A f).Nonempty := by
    have hself := B.self f hf
    induction f using Sym2.ind with
    | _ u v => exact ⟨u, ((B.conn _ hf).2.1 u).2 ⟨_, hself, Sym2.mem_mk_left u v⟩⟩
  have h0 : 0 < n := by have := h.two; omega
  refine ⟨hne, lt_of_le_of_lt hle h.aK, ⟨0, h0⟩, ?_⟩
  rw [cls_eq_univ h.cut, ssubset_univ_iff]
  intro hu
  have := h.aK
  have := h.Kn
  rw [hu, card_univ, Fintype.card_fin] at hle
  omega

/-- The error of the scale: the number of classes, and `0` at the scale of the whole graph. -/
def phi0 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c κ : ℕ) : ℝ := if κ = c then 0 else (classes G κ).card

/-- The error of the scale is nonnegative. -/
theorem phi0_nonneg (c κ : ℕ) : 0 ≤ phi0 G c κ := by
  unfold phi0; split_ifs <;> positivity

open Classical in
/-- The edge entropies `jj`, summed over all edges, are at most a constant times the gate entropies `dd`, plus `h`
times the Bell defects of the active blocks, plus an error `κ · phi0` for the blocks that are not active. -/
theorem static_a (hd : d.Valid) (Y : DecayData d G) {c K κ : ℕ} (hg : Geo d G c K) (hκ : c ≤ κ) (t : ℕ) :
    ∑ z ∈ G.edgeFinset, Y.jj t z ≤ d.mult * d.a' * ∑ z ∈ G.edgeFinset, Y.dd t z +
      d.h * ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), Y.H t (Y.B.A f) +
      d.jmax * (d.mult + d.a ^ 2) * (κ * phi0 G c κ) := by
  obtain ⟨-, -, -, -, hj0, ha', hh0, -⟩ := hd.nonneg
  have hn : Nonempty (Fin n) := hg.conn.nonempty
  rw [← sum_filter_add_sum_filter_not G.edgeFinset (fun f => Act G κ K (Y.B.A f)) (Y.jj t)]
  have h1 : ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), Y.jj t f ≤
      ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)),
        (d.a' * ∑ e ∈ Y.B.Γ f, Y.dd t e + d.h * Y.H t (Y.B.A f)) :=
    sum_le_sum fun f hf => Y.block t f (mem_filter.1 hf).1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 : ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), ∑ e ∈ Y.B.Γ f, Y.dd t e ≤
      d.mult * ∑ z ∈ G.edgeFinset, Y.dd t z := by
    calc _ ≤ ∑ f ∈ G.edgeFinset, ∑ e ∈ Y.B.Γ f, Y.dd t e :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ => sum_nonneg fun e _ => Y.dd_nonneg t e
      _ = ∑ f ∈ G.edgeFinset, ∑ e ∈ G.edgeFinset, if e ∈ Y.B.Γ f then Y.dd t e else 0 := by
          refine sum_congr rfl fun f hf => ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext e
          simp only [mem_filter, SimpleGraph.mem_edgeFinset]
          exact ⟨fun h => ⟨Y.B.sub f hf h, h⟩, fun h => h.2⟩
      _ = ∑ e ∈ G.edgeFinset, ((G.edgeFinset.filter fun f => e ∈ Y.B.Γ f).card : ℝ) * Y.dd t e := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ G.edgeFinset, (d.mult : ℝ) * Y.dd t e :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast Y.B.mult_le e) (Y.dd_nonneg t e)
      _ = _ := (mul_sum _ _ _).symm
  have h3 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans ha')
  have h4 : ∑ f ∈ G.edgeFinset.filter (fun f => ¬ Act G κ K (Y.B.A f)), Y.jj t f ≤
      d.jmax * (d.mult + d.a ^ 2) * (κ * phi0 G c κ) := by
    unfold phi0
    split_ifs with hc
    · subst hc
      rw [filter_eq_empty_iff.2 fun f hf h => h (hg.card_starts_c Y.B hf)]
      simp
    · calc _ ≤ ∑ f ∈ G.edgeFinset.filter (fun f => ¬ Act G κ K (Y.B.A f)), d.jmax :=
            sum_le_sum fun f hf => Y.jj_le t f (mem_filter.1 hf).1
        _ = ((G.edgeFinset.filter (fun f => ¬ Act G κ K (Y.B.A f))).card : ℝ) * d.jmax := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((d.mult + d.a ^ 2) * (κ * (classes G κ).card)) * d.jmax :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_inactive_le Y.B (hg.c1.trans hκ) hg.aK) hj0
        _ = _ := by ring
  linarith

/-- The global entropy `y`, multiplied by the cut level `κ`, is at most a constant times the sum of the edge
entropies `jj` plus an error `κ · phi0` for the edges that link the classes. -/
theorem static_b (hd : d.Valid) (Y : DecayData d G) {c K κ : ℕ} (hg : Geo d G c K) (hκ : c ≤ κ) (t : ℕ) :
    κ * Y.y t ≤ 2 * d.cD * (∑ z ∈ G.edgeFinset, Y.jj t z + d.jmax * (κ * phi0 G c κ)) := by
  obtain ⟨-, hD, -, -, hj0, -, -, -⟩ := hd.nonneg
  obtain ⟨F, hF, hFc, hlink⟩ := exists_linkEdges G hg.conn κ
  have hFE : F ⊆ G.edgeFinset := fun z hz => by
    induction z using Sym2.ind with
    | _ x y => simpa using (mem_crossEdges.1 (hF hz)).1
  have h := scale_static hg.two hg.conn (hg.c1.trans hκ) hFE hlink (Y.jj_nonneg t) hD.le (Y.y_tree t)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith))
  have h1 : ∑ z ∈ F, Y.jj t z ≤ d.jmax * phi0 G c κ := by
    unfold phi0
    split_ifs with hc
    · subst hc
      have : F = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        induction z using Sym2.ind with
        | _ x y => exact (mem_crossEdges.1 (hF hz)).2 (hg.linked_c x y)
      simp [this]
    · calc _ ≤ ∑ z ∈ F, d.jmax := sum_le_sum fun z hz => Y.jj_le t z (hFE hz)
        _ = F.card * d.jmax := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (classes G κ).card * d.jmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ _).trans hFc) hj0
        _ = _ := mul_comm _ _
  calc _ ≤ (κ : ℝ) * (d.jmax * phi0 G c κ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-! ## The function `R` -/

/-- A product weight with factors in `[1, β]` lies between `1` and `β^|A|`. -/
theorem prodW_bounds {b : Fin n → ℝ} {β : ℝ} (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) (A : Finset (Fin n)) :
    1 ≤ prodW b A ∧ prodW b A ≤ β ^ A.card := by
  refine ⟨?_, ?_⟩
  · unfold prodW
    calc (1 : ℝ) = ∏ x ∈ A, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun x _ => (hb x).1
  · unfold prodW
    calc _ ≤ ∏ x ∈ A, β := prod_le_prod₀ (fun x _ => zero_le_one.trans (hb x).1) fun x _ => (hb x).2
      _ = _ := by rw [prod_const]

/-- Erasing a site does not increase a product weight with factors at least `1`. -/
theorem prodW_erase_le {b : Fin n → ℝ} {β : ℝ} (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) (A : Finset (Fin n)) (x : Fin n) :
    prodW b (A.erase x) ≤ prodW b A := by
  by_cases hx : x ∈ A
  · have h := mul_prod_erase A b hx
    unfold prodW
    rw [← h]
    exact le_mul_of_one_le_left (zero_le_one.trans (prodW_bounds hb _).1) (hb x).1
  · rw [erase_eq_of_notMem hx]

/-- Inserting a site multiplies a product weight with factors in `[1, β]` by at most `β`. -/
theorem prodW_insert_le {b : Fin n → ℝ} {β : ℝ} (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) (A : Finset (Fin n)) (x : Fin n) :
    prodW b (insert x A) ≤ β * prodW b A := by
  have h0 := zero_le_one.trans (prodW_bounds hb A).1
  by_cases hx : x ∈ A
  · rw [insert_eq_of_mem hx]
    exact le_mul_of_one_le_left h0 ((hb x).1.trans (hb x).2)
  · unfold prodW at h0 ⊢
    rw [prod_insert hx]
    exact mul_le_mul_of_nonneg_right (hb x).2 h0

section RwFacts
variable {Y : DecayData d G} {c K J TB : ℕ} {g β b₁ C₁ C₂ : ℝ} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- The size function `Rw` is at least `1`. -/
theorem WeightHyp.one_le_R (h : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) (A : Finset (Fin n)) :
    1 ≤ Rw J eps epsK b A := by
  have h1 : 0 ≤ ∑ j ∈ range J, eps j * prodW (b (j + 1)) A := sum_nonneg fun j _ =>
    mul_nonneg (h.eps_nonneg.1 j) (zero_le_one.trans (prodW_bounds (h.b_mem _) A).1)
  have h2 := mul_nonneg h.eps_nonneg.2 (zero_le_one.trans (prodW_bounds (h.b_mem J) A).1)
  unfold Rw; linarith

/-- Erasing a site does not increase `Rw`. -/
theorem WeightHyp.R_erase_le (h : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) (A : Finset (Fin n)) (x : Fin n) :
    Rw J eps epsK b (A.erase x) ≤ Rw J eps epsK b A := by
  unfold Rw
  refine add_le_add (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) ?_
  · exact mul_le_mul_of_nonneg_left (prodW_erase_le (h.b_mem _) A x) (h.eps_nonneg.1 j)
  · exact mul_le_mul_of_nonneg_left (prodW_erase_le (h.b_mem _) A x) h.eps_nonneg.2

/-- Inserting a site multiplies `Rw` by at most `β`. -/
theorem WeightHyp.R_insert_le (h : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) (hβ : 1 ≤ β)
    (A : Finset (Fin n)) (x : Fin n) : Rw J eps epsK b (insert x A) ≤ β * Rw J eps epsK b A := by
  unfold Rw
  rw [mul_add, mul_add, mul_one, mul_sum]
  refine add_le_add (add_le_add hβ (sum_le_sum fun j _ => ?_)) ?_
  · have := mul_le_mul_of_nonneg_left (prodW_insert_le (h.b_mem (j + 1)) A x) (h.eps_nonneg.1 j)
    linarith
  · have := mul_le_mul_of_nonneg_left (prodW_insert_le (h.b_mem J) A x) h.eps_nonneg.2
    linarith

/-- On sets of at most `a` sites `Rw` is at most `4 β^a`. -/
theorem WeightHyp.R_le_pow (h : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) (hβ : 1 ≤ β)
    {A : Finset (Fin n)} {a : ℕ} (ha : A.card ≤ a) : Rw J eps epsK b A ≤ 4 * β ^ a := by
  have hP : ∀ j, prodW (b j) A ≤ β ^ a := fun j =>
    (prodW_bounds (h.b_mem j) A).2.trans (pow_le_pow_right₀ hβ ha)
  have h1 : ∑ j ∈ range J, eps j * prodW (b (j + 1)) A ≤ 2 * β ^ a := by
    calc _ ≤ ∑ j ∈ range J, eps j * β ^ a :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP _) (h.eps_nonneg.1 j)
      _ = (∑ j ∈ range J, eps j) * β ^ a := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h.eps_sum.1 (by positivity)
  have h2 : epsK * prodW (b J) A ≤ 1 * β ^ a :=
    mul_le_mul h.eps_sum.2 (hP J) (zero_le_one.trans (prodW_bounds (h.b_mem J) A).1) zero_le_one
  have h3 : 1 ≤ β ^ a := one_le_pow₀ hβ
  unfold Rw; linarith

end RwFacts

end StrongKDesign.ScaleChain
