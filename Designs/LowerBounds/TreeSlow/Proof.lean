import LowerBounds.TreeSlow.Recursion
import StrongDesign.LightconeProof
import StrongKDesign.Bridge2

/-!
# Fixed sweeps of the `b`-ary qubit tree are slow for `b ≥ 17`

Proofs of the statements in `LowerBounds/TreeSlow/Statement.lean`. The test starts a Pauli at the root and asks whether it is still
the identity on `ℓ` vertices at depth `9 ℓ + 1`. By return control (`LowerBounds/TreeSlow/Recursion.lean`) each of them is occupied
with probability at most `(2 (5/6)^9)^ℓ` after `2^ℓ` sweeps, while under Haar all `ℓ` are identity with probability
at most `4^{-ℓ}`.

## Main results

* `treeSlowWitness : TreeSlowWitness`, `treeSlowSegment : TreeSlowSegment`, `treeSlowDesign : TreeSlowDesign`.
* `exists_isTreeSweep`: every `b`-ary tree has a sweep, so the statements are not vacuous.
-/

open Finset Matrix MeasureTheory Filter
open scoped Kronecker

noncomputable section

namespace StrongDesign.TreeSlow

open StrongDesign StrongDesign.Graphical StrongKDesign

variable {n q b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ} {B : List (Edge n)}

/-! ## The support chain of a schedule is the word process of the reversed gate list -/

theorem markEx_supp : ∀ (L : ℕ) (S : Fin L → Edge n) (φ : Finset (Fin n) → ℝ) (T : Finset (Fin n)),
    markEx q L (fun m => φ (suppMap S m T)) = tsEx q (List.ofFn S).reverse φ T
  | 0, _, φ, T => by simp [markEx, wtSeq, suppMap, tsEx]
  | L + 1, S, φ, T => by
    rw [markEx_succ]
    simp only [suppMap, Fin.cons_zero, Fin.cons_succ]
    rw [← markEx_sum_comm, List.ofFn_succ, List.reverse_cons, tsEx_append,
      markEx_supp L (fun k => S k.succ) (fun U => ∑ mk, wt q mk * φ (gateS (S 0) mk U)) T]
    rfl

theorem isTreeSweep_reverse (hB : IsTreeSweep root par B) : IsTreeSweep root par B.reverse := by
  refine ⟨?_, fun z => ?_⟩
  · rw [List.map_reverse]
    exact List.nodup_reverse.2 hB.1
  · rw [List.map_reverse, List.mem_reverse]
    exact hB.2 z

/-! ## Activity at depth `9 ℓ + 1` -/

theorem post_depth_le (T : IsDaryTree b H root par ht) (hb : 17 ≤ b) (hB : IsTreeSweep root par B) {τ h N : ℕ}
    (hR : ReturnControl root par ht B τ h) {W : List (Edge n)} (hW : W = (List.replicate N B).flatten)
    (hl : W.length ≤ τ * B.length) : ∀ (m : ℕ) (x : Fin n), x ≠ root → h ≤ ht x → ht x + (m + 1) = H →
      tsPost 2 s(x, par x) x W {root} ≤ (5 / 6) ^ m * τ := by
  have hseg : Seg B W := ⟨N, hW ▸ List.infix_refl _⟩
  intro m
  induction m with
  | zero =>
    intro x _ _ _
    rw [pow_zero, one_mul]
    refine (tsPost_le_count (by norm_num) _ _ W _).trans ?_
    exact_mod_cast count_le_of_seg hB.1 _ τ W hseg hl
  | succ m ih =>
    intro x hx hhx hdepth
    have hpx : ht (par x) = ht x + 1 := T.ht_par x hx
    have hp : par x ≠ root := fun hc => by rw [hc, T.ht_root] at hpx; omega
    have h1 := ih (par x) hp (by omega) (by omega)
    obtain ⟨c, hc, hsur, hbd⟩ := tsPost_child_le T (by omega) hB hR hp (by omega : h + 1 ≤ ht (par x))
    obtain ⟨j, hj⟩ := hsur x (mem_daryChildren.2 ⟨hx, rfl⟩)
    have hroot : root ∉ darySub par (par x) := by
      intro hm
      obtain ⟨k, hk⟩ := mem_darySub.1 hm
      rw [T.iterate_root] at hk
      exact hp hk.symm
    have h2 := hbd W hseg hl {root} (disjoint_singleton_right.2 hroot) j
    rw [hj] at h2
    refine h2.trans ?_
    have h3 : (5 / 6 : ℝ) ^ (j.1 + 1) ≤ 5 / 6 := by
      simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 5 / 6 by norm_num) (by norm_num)
        (Nat.le_add_left 1 j.1)
    refine (mul_le_mul h3 h1 (tsPost_nonneg (by norm_num) _ _ _ _) (by norm_num)).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- There are at least `b ^ m` vertices at depth `m ≤ H`. -/
theorem pow_le_card_depth (T : IsDaryTree b H root par ht) :
    ∀ m ≤ H, b ^ m ≤ (univ.filter fun x => ht x + m = H).card
  | 0, _ => by
    rw [pow_zero]
    exact card_pos.2 ⟨root, mem_filter.2 ⟨mem_univ _, by rw [T.ht_root, add_zero]⟩⟩
  | m + 1, hm => by
    have ih := pow_le_card_depth T m (by omega)
    set A := univ.filter fun x => ht x + m = H with hA
    have hdisj : (A : Set (Fin n)).PairwiseDisjoint (daryChildren root par) := by
      intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro c hcx hcy
      rw [mem_daryChildren] at hcx hcy
      exact hxy (hcx.2.symm.trans hcy.2)
    have hsub : A.biUnion (daryChildren root par) ⊆ univ.filter fun x => ht x + (m + 1) = H := by
      intro c hc
      obtain ⟨x, hx, hcx⟩ := mem_biUnion.1 hc
      have h1 := T.ht_child hcx
      have h2 := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    refine le_trans ?_ (card_le_card hsub)
    have hcard : ∑ x ∈ A, (daryChildren root par x).card = ∑ _x ∈ A, b := by
      refine sum_congr rfl fun x hx => T.card_daryChildren ?_
      have := (mem_filter.1 hx).2
      omega
    rw [card_biUnion hdisj, hcard, sum_const, smul_eq_mul, pow_succ]
    exact Nat.mul_le_mul_right _ ih

/-! ## The Haar mass of strings that miss a set -/

theorem sum_pihat_miss (hn : 1 ≤ n) (V : Finset (Fin n)) :
    ∑ T, (if Disjoint V T then pihat 2 n T else 0) ≤ (1 / 4) ^ V.card := by
  have hfil : univ.filter (fun T : Finset (Fin n) => Disjoint V T) = (univ \ V).powerset := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_sdiff, subset_univ, disjoint_comm]
  rw [← sum_filter, hfil]
  simp_rw [pihat_eq]
  rw [← sum_div, sum_sub_distrib, sum_ite_eq' _ (∅ : Finset (Fin n))]
  simp only [empty_mem_powerset, ↓reduceIte]
  have hpow := Finset.sum_pow_mul_eq_add_pow (((2 : ℕ) : ℝ) ^ 2 - 1) 1 (univ \ V)
  simp only [one_pow, mul_one, sub_add_cancel] at hpow
  have hrho : ∑ T ∈ (univ \ V).powerset, rho 2 T = (4 : ℝ) ^ (n - V.card) := by
    have hc : (univ \ V).card = n - V.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [show (4 : ℝ) = ((2 : ℕ) : ℝ) ^ 2 by norm_num, ← hc, ← hpow]
    rfl
  rw [hrho]
  have hle : V.card ≤ n := by simpa using card_le_univ V
  have hZ : ((2 : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ (n - V.card) * 4 ^ V.card := by
    rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]
    norm_num
  rw [hZ]
  set x : ℝ := (4 : ℝ) ^ (n - V.card) with hx
  set y : ℝ := (4 : ℝ) ^ V.card with hy
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hxy : (4 : ℝ) ≤ x * y := by
    rw [hx, hy, ← pow_add, Nat.sub_add_cancel hle]
    exact le_self_pow₀ (by norm_num) (by omega)
  have hy1 : (1 : ℝ) ≤ y := one_le_pow₀ (by norm_num)
  rw [one_div, inv_pow, ← hy, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## The witness -/

theorem treeSlowWitness : TreeSlowWitness := by
  intro n b H ℓ root par ht T hb hH B hB L S hS
  have hn : 1 ≤ n := by have := root.2; omega
  -- the word processed by the support chain
  set W := (List.replicate (2 ^ ℓ) B.reverse).flatten with hW
  have hWS : (List.ofFn S).reverse = W := by
    rw [hS, hW, List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  have hB' := isTreeSweep_reverse hB
  have hWl : W.length ≤ 2 ^ ℓ * B.reverse.length := by simp [hW]
  have hWseg : Seg B.reverse W := ⟨2 ^ ℓ, List.infix_refl _⟩
  -- the targets
  have hdepth : 9 * ℓ + 1 ≤ H := by
    have : 9 * ℓ ≤ ℓ ^ 2 + 20 * ℓ := by omega
    omega
  have hcard : ℓ ≤ (univ.filter fun x => ht x + (9 * ℓ + 1) = H).card := by
    refine le_trans ?_ (pow_le_card_depth T _ hdepth)
    have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    have h2 : 2 ^ ℓ ≤ b ^ (9 * ℓ + 1) :=
      (Nat.pow_le_pow_left (by omega) ℓ).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  obtain ⟨V, hVsub, hVcard⟩ := exists_subset_card_eq hcard
  set δ : ℝ := (2 * (5 / 6) ^ 9) ^ ℓ with hδ
  have hocc : ∀ v ∈ V, tsEx 2 W (fun U => if v ∈ U then 1 else 0) {root} ≤ δ := by
    intro v hv
    have hvd := (mem_filter.1 (hVsub hv)).2
    have hvr : v ≠ root := fun h => by rw [h, T.ht_root] at hvd; omega
    have hroot : root ∉ darySub par v := by
      intro hm
      obtain ⟨k, hk⟩ := mem_darySub.1 hm
      rw [T.iterate_root] at hk
      exact hvr hk.symm
    have hdisj : Disjoint (darySub par v) {root} := disjoint_singleton_right.2 hroot
    have h1 := tsEx_mono (q := 2) (by norm_num) (φ := fun U : Finset (Fin n) => if v ∈ U then (1 : ℝ) else 0)
      (ψ := fun U => if Disjoint (darySub par v) U then 0 else 1) (fun U => by
        by_cases hvU : v ∈ U
        · have : ¬ Disjoint (darySub par v) U := fun hd => disjoint_left.1 hd (mem_darySub_self v) hvU
          simp [hvU, this]
        · simp only [hvU, ↓reduceIte]
          split_ifs <;> norm_num) W {root}
    have h2 := touched_le (q := 2) (by norm_num) T hvr W (treeGates_of_seg hB' hWseg) {root} hdisj
    have h3 := post_depth_le T hb hB' (returnControl_pow T hb hB' ℓ) hW hWl (9 * ℓ) v hvr
      (by omega) (by omega)
    refine h1.trans (h2.trans (h3.trans (le_of_eq ?_)))
    rw [hδ, mul_pow, ← pow_mul, Nat.cast_pow, mul_comm]
    norm_num
  -- the Pauli at the root
  let lab : Fin 2 × Fin 2 := (1, 0)
  have hlab : lab ≠ 0 := by decide
  let s : PString n 2 := fun y => if y = root then lab else 0
  have hsupp : supp s = {root} := by
    ext y
    by_cases hy : y = root <;> simp [mem_supp, s, hy, hlab]
  have hs : s ≠ 0 := by
    intro h
    have := congrFun h root
    simp [s, hlab] at this
  have h2q : (2 : ℕ) ≤ 2 := le_rfl
  have hrow : ∑ s', circuitKernel (q := 2) S s s' = ∑ s', haarKernel s s' := by
    have h1 := sum_circuitKernel_supp h2q S s (fun _ => 1)
    have h1' := suppKernel_sum 2 S (supp s) (fun _ => 1)
    have h2 := sum_haarKernel_supp h2q s hs (fun _ => 1)
    rw [markEx_one] at h1'
    simp only [mul_one] at h1 h1' h2
    rw [h1, h1', h2, sum_pihat h2q hn]
  have hin : 1 - ℓ * δ ≤ ∑ s', (if Disjoint V (supp s') then circuitKernel (q := 2) S s s' else 0) := by
    have h := sum_circuitKernel_supp h2q S s (fun U => if Disjoint V U then 1 else 0)
    have e := markEx_supp (q := 2) L S (fun U => if Disjoint V U then (1 : ℝ) else 0) (supp s)
    rw [hWS, hsupp] at e
    rw [suppKernel_sum, hsupp, e] at h
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    have hpt : ∀ U : Finset (Fin n), (1 : ℝ) ≤ (if Disjoint V U then 1 else 0) +
        ∑ v ∈ V, (if v ∈ U then 1 else 0) := by
      intro U
      have h0 : ∀ v ∈ V, (0 : ℝ) ≤ if v ∈ U then 1 else 0 := fun v _ => by split_ifs <;> norm_num
      split_ifs with hd
      · exact le_add_of_nonneg_right (sum_nonneg h0)
      · obtain ⟨v, hvV, hvU⟩ := not_disjoint_iff.1 hd
        rw [zero_add]
        exact le_trans (by rw [ite_eq_left hvU]) (single_le_sum h0 hvV)
    have hsum : ∀ (V' : Finset (Fin n)), tsEx 2 W (fun U => ∑ v ∈ V', (if v ∈ U then (1 : ℝ) else 0)) {root} =
        ∑ v ∈ V', tsEx 2 W (fun U => if v ∈ U then 1 else 0) {root} := by
      intro V'
      induction V' using Finset.induction with
      | empty => simp [tsEx_const]
      | insert a A ha ih => simp only [sum_insert ha, tsEx_add, ih]
    have h1 := tsEx_mono (q := 2) (by norm_num) hpt W {root}
    rw [tsEx_const, tsEx_add, hsum] at h1
    have h2 := sum_le_sum hocc
    rw [sum_const, hVcard, nsmul_eq_mul] at h2
    linarith
  have hout : ∑ s', (if Disjoint V (supp s') then haarKernel s s' else 0) ≤ (1 / 4) ^ ℓ := by
    have h := sum_haarKernel_supp h2q s hs (fun U => if Disjoint V U then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, ← hVcard]
    exact sum_pihat_miss hn V
  have htv := sub_le_tv (circuitKernel (q := 2) S s) (haarKernel s) hrow (fun s' => Disjoint V (supp s'))
  have htau := tv_le_tau (q := 2) S s hs
  rw [treeSlowBias, ← hδ]
  linarith

/-! ## From the witness to the design error -/

theorem advantage_le_of_sErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} [NeZero q]
    (h : SErrLe (lawAvg (q := q) S) 2 ε) (Q₁ Q₂ : Query) (x : Experiment n q (Reg n q)) :
    advantage S Q₁ Q₂ x ≤ ε := by
  let c : KComb n q 2 (Reg n q) Unit Bool :=
    { ρ := x.ρ
      ρ_psd := x.ρ_psd
      ρ_trace := x.ρ_trace
      K := fun j _ => if j = 0 then 1 else x.V
      K_tp := fun j => by
        rw [Fintype.sum_unique]
        split_ifs
        · simp
        · exact Unitary.star_mul_self_of_mem x.V_unitary
      M := fun o => if o then x.E else 1 - x.E
      M_psd := fun o => by
        cases o
        exacts [x.E_le_one, x.E_psd]
      M_sum := by simp }
  set w : Word 2 := ![Q₁, Q₂] with hw
  have hout : ∀ U, kOutput w c U = output Q₁ Q₂ x U := by
    intro U
    simp [kOutput, Fin.foldl_succ, queryStep, krausApply, output, c, hw, conjTranspose_mul, Matrix.mul_assoc]
  have hacc : ∀ U, kProb w c U true = accept Q₁ Q₂ x U := by
    intro U
    simp [kProb, accept, hout, c]
  have hfalse : ∀ U ∈ unitaryGroup (Reg n q) ℂ, kProb w c U false = 1 - kProb w c U true := by
    intro U hU
    have htr : (output Q₁ Q₂ x U).trace = 1 := by
      have hY : ((Q₂.apply U ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) * x.V *
          (Q₁.apply U ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))) ∈ unitaryGroup (Reg n q × Reg n q) ℂ :=
        mul_mem (mul_mem (kronecker_mem_unitary (query_apply_mem Q₂ hU) (one_mem _)) x.V_unitary)
          (kronecker_mem_unitary (query_apply_mem Q₁ hU) (one_mem _))
      unfold output
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hY,
        Matrix.one_mul, x.ρ_trace]
    simp only [kProb, hout, c, Bool.false_eq_true, ↓reduceIte, Matrix.sub_mul, Matrix.one_mul, trace_sub, htr,
      Complex.sub_re, Complex.one_re]
  have h1 := h 2 le_rfl w (Reg n q) Unit Bool c
  have hcont : Continuous fun g : Fin L → UG (Fin q × Fin q) => kProb w c (circuit S g) true :=
    continuous_kProb w c (continuous_circuit S) true
  have hcontH : Continuous fun U : UG (Reg n q) => kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) true :=
    continuous_kProb w c continuous_subtype_val true
  have hμ : lawAvg (q := q) S (fun U => kProb w c U false) = 1 - lawAvg (q := q) S (fun U => kProb w c U true) := by
    rw [unitarySupp_lawAvg S _ _ hfalse]
    unfold lawAvg
    rw [integral_sub (integrable_const _) (integrable_gate_of_continuous hcont), integral_const]
    simp
  have hH : haarLaw (n := n) (q := q) (fun U => kProb w c U false) =
      1 - haarLaw (n := n) (q := q) (fun U => kProb w c U true) := by
    rw [unitarySupp_haarLaw _ _ hfalse]
    unfold haarLaw
    rw [integral_sub (integrable_const _) (integrable_haar_of_continuous hcontH), integral_const]
    simp [haar_eq_haarι]
  unfold wordErr tv at h1
  simp only [Fintype.sum_bool, hμ, hH] at h1
  unfold advantage
  have e1 : lawAvg (q := q) S (fun U => kProb w c U true) =
      ∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q L := by simp only [lawAvg, hacc]
  have e2 : haarLaw (n := n) (q := q) (fun U => kProb w c U true) =
      ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q) := by simp only [haarLaw, hacc]
  rw [e1, e2] at h1
  rw [sub_sub_sub_cancel_left, abs_sub_comm (∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q))]
    at h1
  linarith

theorem everyTouched_sweeps (T : IsDaryTree b H root par ht) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (hB : IsTreeSweep root par B) {N L : ℕ} (hN : 1 ≤ N) {S : Fin L → Edge n}
    (hS : List.ofFn S = (List.replicate N B).flatten) : EveryTouched S := by
  intro k
  obtain ⟨x, hx, hk⟩ : ∃ x, x ≠ root ∧ (k = x ∨ k = par x) := by
    by_cases hkr : k = root
    · have hc : 0 < (daryChildren root par root).card := by
        rw [T.card_daryChildren (by rw [T.ht_root]; exact hH)]
        exact hb
      obtain ⟨c, hc⟩ := card_pos.1 hc
      rw [mem_daryChildren] at hc
      exact ⟨c, hc.1, Or.inr (hkr.trans hc.2.symm)⟩
    · exact ⟨k, hkr, Or.inl rfl⟩
  have hmem := (hB.2 s(x, par x)).2 ⟨x, hx, rfl⟩
  obtain ⟨e, he, hes⟩ := List.mem_map.1 hmem
  have heS : e ∈ List.ofFn S := by
    rw [hS, List.mem_flatten]
    exact ⟨B, List.mem_replicate.2 ⟨by omega, rfl⟩, he⟩
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 heS
  refine ⟨i, ?_⟩
  have hke : k ∈ s(e.1.1, e.1.2) := by
    rw [hes, Sym2.mem_iff]
    exact hk
  rw [hi]
  exact (Sym2.mem_iff.1 hke).imp Eq.symm Eq.symm

theorem treeSlowSegment : TreeSlowSegment := by
  intro n b H ℓ root par ht T hb hH B hB L S hS k ε hk hε hdes
  obtain ⟨A, C, hAC⟩ := hS
  set F := cat (cat A.get S) C.get with hF
  have hFl : List.ofFn F = (List.replicate (2 ^ ℓ) B).flatten := by
    rw [← hAC, hF, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  have h2 : SErrLe (lawAvg (q := 2) S) 2 ε := fun r hr w => hdes r (le_trans hr hk) w
  have h3 : SErrLe (lawAvg (q := 2) F) 2 ε := sErrLe_cat_sandwich A.get S C.get h2
  have htouch := everyTouched_sweeps T (by omega) (by omega) hB Nat.one_le_two_pow hFl
  have hn : 2 ≤ 2 := le_rfl
  obtain ⟨-, x, hx⟩ := theorem1Mixed n 2 hn _ F htouch Query.fwd Query.adj (by decide)
  have h4 := advantage_le_of_sErrLe h3 Query.fwd Query.adj x
  rw [hx] at h4
  have h5 := treeSlowWitness n b H ℓ root par ht T hb hH B hB _ F hFl
  simp only [tauFor] at h4
  linarith

theorem tendsto_treeSlowBias : Tendsto treeSlowBias atTop (nhds 1) := by
  have h1 : Tendsto (fun ℓ : ℕ => (1 / 4 : ℝ) ^ ℓ) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) * (2 * (5 / 6) ^ 9) ^ ℓ) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity) (by norm_num)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  simp only [sub_zero] at h
  exact h

theorem treeSlowDesign : TreeSlowDesign := by
  intro b hb
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (2 * Real.sqrt (Real.log b)), div_pos hlog2 (by positivity), fun ε hε => ?_⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (tendsto_treeSlowBias.eventually (eventually_gt_nhds hε))
  refine ⟨max 483 (4 * ℓ₀ ^ 2), fun n H root par ht T hH B hB N L S hS hN k hk => ?_⟩
  have h483 : 483 ≤ H := le_trans (le_max_left _ _) hH
  have h4ℓ : 4 * ℓ₀ ^ 2 ≤ H := le_trans (le_max_right _ _) hH
  set r := Nat.sqrt (H + 99) with hr
  have hr10 : 10 ≤ r := Nat.le_sqrt.2 (by omega)
  set ℓ := r - 10 with hℓ
  have hsq : ℓ ^ 2 + 20 * ℓ + 1 ≤ H := by
    have h1 : r * r ≤ H + 99 := Nat.sqrt_le _
    have h2 : r = ℓ + 10 := by omega
    rw [h2] at h1
    nlinarith
  set u := Real.sqrt ((H : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (H : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hu22 : 22 ≤ u := by
    have h1 : (483 : ℝ) ≤ H := by exact_mod_cast h483
    nlinarith
  have hℓu : u / 2 ≤ ℓ := by
    have h1 : H + 99 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
    have h2 : (H : ℝ) + 99 < ((r : ℝ) + 1) ^ 2 := by
      rw [sq]; exact_mod_cast h1
    have h3 : u < (r : ℝ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    have h4 : (ℓ : ℝ) = r - 10 := by rw [hℓ, Nat.cast_sub hr10]; norm_num
    linarith
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by
    have h1 : (4 : ℝ) * (ℓ₀ : ℝ) ^ 2 ≤ H := by exact_mod_cast h4ℓ
    have h2 : (ℓ₀ : ℝ) ≤ u / 2 := by
      have : (0 : ℝ) ≤ ℓ₀ := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h2.trans hℓu
  have hnb : n < b ^ (H + 1) := by
    conv_lhs => rw [T.card_eq]
    exact Nat.geomSum_lt (by omega) fun i hi => mem_range.1 hi
  have hlogn : Real.log n ≤ ((H : ℝ) + 1) * Real.log b := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from root.pos)
    have h1 : (n : ℝ) ≤ (b : ℝ) ^ (H + 1) := by exact_mod_cast hnb.le
    have h2 := Real.log_le_log hn0 h1
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2
  have hNℓ : N ≤ 2 ^ ℓ := by
    have h1 : Real.sqrt (Real.log n) ≤ u * Real.sqrt (Real.log b) := by
      rw [hu, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hlogn
    have h2 : Real.log 2 / (2 * Real.sqrt (Real.log b)) * Real.sqrt (Real.log n) ≤ (ℓ : ℝ) * Real.log 2 := by
      have hsb : 0 < Real.sqrt (Real.log b) := Real.sqrt_pos.2 hlogb
      refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
      have : Real.log 2 / (2 * Real.sqrt (Real.log b)) * (u * Real.sqrt (Real.log b)) = u / 2 * Real.log 2 := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hℓu hlog2.le
    have h3 := hN.trans (Real.exp_le_exp.2 h2)
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h3
    exact_mod_cast h3
  refine treeSlowSegment n b H ℓ root par ht T hb hsq B hB L S ?_ k ε hk (hℓ₀ ℓ hℓℓ₀)
  refine hS.trans (List.IsPrefix.isInfix ?_)
  rw [show 2 ^ ℓ = N + (2 ^ ℓ - N) by omega, List.replicate_add, List.flatten_append]
  exact List.prefix_append _ _

/-- Every `b`-ary tree has a sweep. -/
theorem exists_isTreeSweep (T : IsDaryTree b H root par ht) : ∃ B, IsTreeSweep root par B := by
  classical
  let l := (univ.erase root).toList
  have hl : ∀ x ∈ l, x ≠ root := fun x hx => ne_of_mem_erase (mem_toList.1 hx)
  let B : List (Edge n) := l.pmap (fun x hx => ⟨(x, par x), (T.par_ne_self hx).symm⟩) hl
  have hmap : B.map (fun e => s(e.1.1, e.1.2)) = l.map fun x => s(x, par x) := by
    simp only [B, List.map_pmap]
    exact List.pmap_eq_map _
  refine ⟨B, ?_, fun z => ?_⟩
  · rw [hmap]
    refine (nodup_toList _).map_on fun x hx y hy h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · have a := T.ht_par x (hl x hx)
      have c := T.ht_par y (hl y hy)
      rw [h2] at a
      rw [← h1] at c
      omega
  · rw [hmap, List.mem_map]
    simp only [l, mem_toList, mem_erase, mem_univ, and_true, eq_comm]

end StrongDesign.TreeSlow

end
