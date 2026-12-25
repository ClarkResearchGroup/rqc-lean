import Misc.Designs.BlockEquilibration.WallCost.Gram

/-!
# Brickwork layers as projections, and their action on one wall

* `schedKernel_brickLayer_reverse`, `schedKernel_brickLayer_mul_self`: the kernel of a brickwork layer does not
  depend on the order of its (commuting) gates and is idempotent.
* `schedKernel_brickwork_odd`: `2P+1` layers give `A (B A)^P`, `A` and `B` the kernels of the two layers.
* `pX n k`: the character of the first `k` sites. `layer_pX_fix`, `layer_pX_move`: a layer fixes `pX n k` unless
  one of its gates is `(k-1, k)`, and then sends it to `β (pX n (k-1) + pX n (k+1))`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Gates commute and are idempotent -/

/-- The probability that the gate `e` keeps the label `x`. -/
private def stayP (q : ℝ) (e : Gate n) (x : Config n) : ℝ :=
  siteW q (x e.fst) * siteW q (x e.snd) /
    (siteW q (x e.fst) * siteW q (x e.snd) + siteW q (!x e.fst) * siteW q (!x e.snd))

private theorem mulVec_stayP {q : ℝ} (hq : 1 < q) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    (gateKernel q e).mulVec f x = stayP q e x * f x + (1 - stayP q e x) * f (e.flip x) := by
  have hR : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hq (x i)
  have h1 := siteW_pos hq (x e.fst)
  have h2 := siteW_pos hq (x e.snd)
  have h3 := siteW_pos hq (!x e.fst)
  have h4 := siteW_pos hq (!x e.snd)
  have hD : 0 < siteW q (x e.fst) * siteW q (x e.snd) + siteW q (!x e.fst) * siteW q (!x e.snd) := by
    positivity
  rw [mulVec_gate, piWeight_split q e x, piWeight_split_flip q e x, stayP]
  field_simp
  ring

theorem gateKernel_mul_self {q : ℝ} (hq : 1 < q) (e : Gate n) :
    gateKernel q e * gateKernel q e = gateKernel q e := by
  refine Matrix.mulVec_injective (funext fun f => funext fun x => ?_)
  rw [← Matrix.mulVec_mulVec]
  have h : (gateKernel q e).mulVec f (e.flip x) = (gateKernel q e).mulVec f x := by
    rw [mulVec_gate, mulVec_gate, flip_flip, add_comm (piWeight q (e.flip x) * _),
      add_comm (piWeight q (e.flip x))]
  rw [mulVec_stayP hq e ((gateKernel q e).mulVec f) x, h]
  ring

private theorem flip_of_ne (e : Gate n) (x : Config n) {i : Fin n} (h1 : i ≠ e.fst) (h2 : i ≠ e.snd) :
    e.flip x i = x i := by simp [Gate.flip, h1, h2]

theorem gateKernel_commute {q : ℝ} (hq : 1 < q) {e f : Gate n}
    (h : e.fst ≠ f.fst ∧ e.fst ≠ f.snd ∧ e.snd ≠ f.fst ∧ e.snd ≠ f.snd) :
    gateKernel q e * gateKernel q f = gateKernel q f * gateKernel q e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Matrix.mulVec_injective (funext fun g => funext fun x => ?_)
  have a1 : stayP q f (e.flip x) = stayP q f x := by
    simp only [stayP, flip_of_ne e x h1.symm h3.symm, flip_of_ne e x h2.symm h4.symm]
  have a2 : stayP q e (f.flip x) = stayP q e x := by
    simp only [stayP, flip_of_ne f x h1 h2, flip_of_ne f x h3 h4]
  have a3 : e.flip (f.flip x) = f.flip (e.flip x) := by
    funext k
    simp only [Gate.flip]
    split_ifs <;> rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [mulVec_stayP hq, a1, a2, a3]
  ring

private theorem sched_comm_aux {q : ℝ} (e : Gate n) (M : List (Gate n))
    (h : ∀ f ∈ M, gateKernel q e * gateKernel q f = gateKernel q f * gateKernel q e) :
    gateKernel q e * schedKernel q M = schedKernel q M * gateKernel q e := by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
  exact h f hf

private theorem sched_reverse_aux {q : ℝ} (M : List (Gate n))
    (h : ∀ e ∈ M, ∀ f ∈ M, gateKernel q e * gateKernel q f = gateKernel q f * gateKernel q e) :
    schedKernel q M.reverse = schedKernel q M := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [List.reverse_cons, wc_schedKernel_append, ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb]),
      wc_schedKernel_cons, wc_schedKernel_cons, wc_schedKernel_nil, mul_one]
    exact (sched_comm_aux e M fun f hf => h e (by simp) f (by simp [hf])).symm

private theorem sched_idem_aux {q : ℝ} (hq : 1 < q) (M : List (Gate n))
    (h : ∀ e ∈ M, ∀ f ∈ M, gateKernel q e * gateKernel q f = gateKernel q f * gateKernel q e) :
    schedKernel q M * schedKernel q M = schedKernel q M := by
  induction M with
  | nil => simp [wc_schedKernel_nil]
  | cons e M ih =>
    have h1 := sched_comm_aux e M fun f hf => h e (by simp) f (by simp [hf])
    have h2 := ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])
    rw [wc_schedKernel_cons]
    calc gateKernel q e * schedKernel q M * (gateKernel q e * schedKernel q M)
        = gateKernel q e * (schedKernel q M * gateKernel q e) * schedKernel q M := by
          simp only [mul_assoc]
      _ = (gateKernel q e * gateKernel q e) * (schedKernel q M * schedKernel q M) := by
          rw [← h1]; simp only [mul_assoc]
      _ = _ := by rw [gateKernel_mul_self hq, h2]

/-! ## Brickwork layers -/

theorem brickLayer_mem {par : ℕ} {g : Gate n} (hg : g ∈ brickLayer n par) :
    g.fst.val % 2 = par % 2 ∧ g.snd.val = g.fst.val + 1 := by
  unfold brickLayer at hg
  rw [List.mem_filterMap] at hg
  obtain ⟨i, -, hi⟩ := hg
  split_ifs at hi with h
  · cases hi
    exact ⟨h.1, rfl⟩

theorem brickLayer_exists {par i : ℕ} (hi : i + 1 < n) (hp : i % 2 = par % 2) :
    ∃ e ∈ brickLayer n par, e.fst.val = i ∧ e.snd.val = i + 1 := by
  refine ⟨⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, fun hc => by simpa using congrArg Fin.val hc⟩, ?_, rfl, rfl⟩
  unfold brickLayer
  rw [List.mem_filterMap]
  refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
  simp [hp, hi]

private theorem brickLayer_commute {q : ℝ} (hq : 1 < q) (par : ℕ) :
    ∀ e ∈ brickLayer n par, ∀ f ∈ brickLayer n par,
      gateKernel q e * gateKernel q f = gateKernel q f * gateKernel q e := by
  intro e he f hf
  obtain ⟨e1, e2⟩ := brickLayer_mem he
  obtain ⟨f1, f2⟩ := brickLayer_mem hf
  by_cases h : e.fst.val = f.fst.val
  · have h1 : e.fst = f.fst := Fin.ext h
    have h2 : e.snd = f.snd := Fin.ext (by omega)
    have : e = f := by cases e; cases f; simp_all
    rw [this]
  · refine gateKernel_commute hq ?_
    simp only [ne_eq, Fin.ext_iff]
    omega

theorem schedKernel_brickLayer_reverse {q : ℝ} (hq : 1 < q) (par : ℕ) :
    schedKernel q (brickLayer n par).reverse = schedKernel q (brickLayer n par) :=
  sched_reverse_aux _ (brickLayer_commute hq par)

theorem schedKernel_brickLayer_mul_self {q : ℝ} (hq : 1 < q) (par : ℕ) :
    schedKernel q (brickLayer n par) * schedKernel q (brickLayer n par) = schedKernel q (brickLayer n par) :=
  sched_idem_aux hq _ (brickLayer_commute hq par)

theorem brickLayer_congr {a b : ℕ} (h : a % 2 = b % 2) : brickLayer n a = brickLayer n b := by
  unfold brickLayer; simp only [h]

theorem brickwork_succ (L : ℕ) : brickwork n (L + 1) = brickwork n L ++ brickLayer n L := by
  simp [brickwork, List.range_succ]

theorem schedKernel_brickwork_odd (q : ℝ) (P : ℕ) :
    schedKernel q (brickwork n (2 * P + 1)) = schedKernel q (brickLayer n 0) *
      (schedKernel q (brickLayer n 1) * schedKernel q (brickLayer n 0)) ^ P := by
  induction P with
  | zero => simp [brickwork]
  | succ P ih =>
    rw [show 2 * (P + 1) + 1 = (2 * P + 1) + 1 + 1 by ring, brickwork_succ, brickwork_succ,
      wc_schedKernel_append, wc_schedKernel_append, ih,
      brickLayer_congr (show (2 * P + 1) % 2 = 1 % 2 by omega),
      brickLayer_congr (show (2 * P + 1 + 1) % 2 = 0 % 2 by omega), pow_succ]
    simp only [mul_assoc]

/-! ## One wall -/

/-- The first `k` sites. -/
def preSet (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

theorem mem_preSet {k : ℕ} {i : Fin n} : i ∈ preSet n k ↔ i.val < k := by simp [preSet]

/-- The character of the first `k` sites: the product of the first `k` signs. -/
def pX (n k : ℕ) : Config n → ℝ := charF (preSet n k)

theorem pX_zero : pX n 0 = fun _ => 1 := by
  funext x; simp [pX, charF, preSet]

theorem pX_full (x : Config n) : pX n n x = parity x := by
  simp [pX, charF, preSet, parity]

private theorem gate_pX_fix {q : ℝ} (hq : 1 < q) {e : Gate n} (he : e.snd.val = e.fst.val + 1) {k : ℕ}
    (hk : e.fst.val + 1 ≠ k) : (gateKernel q e).mulVec (pX n k) = pX n k := by
  have hc : ¬ IsCross (preSet n k) e := by
    unfold IsCross; rw [mem_preSet, mem_preSet, he]; omega
  obtain ⟨h1, h2⟩ := wc_not_cross_pullback hc
  have hc' : ¬ Crosses (preSet n k) (e.fst, e.snd) := hc
  funext x
  rw [pX, gate_char hq e _ x, h1, h2, ite_eq_right hc']
  ring

private theorem gate_pX_move {q : ℝ} (hq : 1 < q) {e : Gate n} (he : e.snd.val = e.fst.val + 1) {k : ℕ}
    (hk : e.fst.val + 1 = k) :
    (gateKernel q e).mulVec (pX n k) = beta q • (pX n (k - 1) + pX n (k + 1)) := by
  have hc : IsCross (preSet n k) e := by
    unfold IsCross; rw [mem_preSet, mem_preSet, he]; omega
  have hc' : Crosses (preSet n k) (e.fst, e.snd) := hc
  have h1 : pullback (preSet n k) e.fst e.snd = preSet n (k - 1) := by
    ext i
    simp only [pullback, mem_filter, mem_univ, true_and, relabel, Function.update_apply, id, mem_preSet]
    by_cases hi : i = e.fst
    · subst hi; simp only [ite_true]; omega
    · have : i.val ≠ e.fst.val := fun h => hi (Fin.ext h)
      simp only [hi, ite_false]; omega
  have h2 : pullback (preSet n k) e.snd e.fst = preSet n (k + 1) := by
    ext i
    simp only [pullback, mem_filter, mem_univ, true_and, relabel, Function.update_apply, id, mem_preSet]
    by_cases hi : i = e.snd
    · subst hi; simp only [ite_true]; omega
    · have : i.val ≠ e.snd.val := fun h => hi (Fin.ext h)
      simp only [hi, ite_false]; omega
  funext x
  rw [pX, gate_char hq e _ x, h1, h2, ite_eq_left hc', wc_eta_eq_two_mul_beta]
  simp only [pX, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem sched_pX_fix {q : ℝ} (hq : 1 < q) {k : ℕ} (M : List (Gate n))
    (h : ∀ e ∈ M, e.snd.val = e.fst.val + 1 ∧ e.fst.val + 1 ≠ k) :
    (schedKernel q M).mulVec (pX n k) = pX n k := by
  induction M with
  | nil => simp [wc_schedKernel_nil]
  | cons e M ih =>
    rw [wc_schedKernel_cons, ← Matrix.mulVec_mulVec, ih fun f hf => h f (by simp [hf])]
    exact gate_pX_fix hq (h e (by simp)).1 (h e (by simp)).2

private theorem sched_pX_move {q : ℝ} (hq : 1 < q) {k par : ℕ} (hk : 1 ≤ k) (M : List (Gate n))
    (h : ∀ e ∈ M, e.fst.val % 2 = par % 2 ∧ e.snd.val = e.fst.val + 1)
    (hM : ∃ e ∈ M, e.fst.val + 1 = k) :
    (schedKernel q M).mulVec (pX n k) = beta q • (pX n (k - 1) + pX n (k + 1)) := by
  induction M with
  | nil => simp at hM
  | cons e M ih =>
    obtain ⟨g, hg, hgk⟩ := hM
    have hgp := (h g hg).1
    have he := h e (by simp)
    rw [wc_schedKernel_cons, ← Matrix.mulVec_mulVec]
    by_cases hM' : ∃ e ∈ M, e.fst.val + 1 = k
    · rw [ih (fun f hf => h f (by simp [hf])) hM', Matrix.mulVec_smul, Matrix.mulVec_add,
        gate_pX_fix hq he.2 (by omega), gate_pX_fix hq he.2 (by omega)]
    · push Not at hM'
      rw [sched_pX_fix hq M fun f hf => ⟨(h f (by simp [hf])).2, hM' f hf⟩]
      rcases List.mem_cons.1 hg with rfl | hg
      · exact gate_pX_move hq he.2 hgk
      · exact absurd hgk (hM' g hg)

/-- A layer fixes a wall that sits between its gates, or outside the chain. -/
theorem layer_pX_fix {q : ℝ} (hq : 1 < q) {k par : ℕ} (h : k % 2 = par % 2 ∨ k = 0 ∨ n ≤ k) :
    (schedKernel q (brickLayer n par)).mulVec (pX n k) = pX n k := by
  refine sched_pX_fix hq _ fun e he => ?_
  obtain ⟨h1, h2⟩ := brickLayer_mem he
  have := e.snd.isLt
  exact ⟨h2, by omega⟩

/-- A layer moves a wall that sits in the middle of one of its gates. -/
theorem layer_pX_move {q : ℝ} (hq : 1 < q) {k par : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (h : (k - 1) % 2 = par % 2) :
    (schedKernel q (brickLayer n par)).mulVec (pX n k) = beta q • (pX n (k - 1) + pX n (k + 1)) := by
  refine sched_pX_move hq hk _ (fun e he => brickLayer_mem he) ?_
  obtain ⟨e, he, h1, -⟩ := brickLayer_exists (n := n) (par := par) (i := k - 1) (by omega) h
  exact ⟨e, he, by omega⟩

end BlockEquilibration
