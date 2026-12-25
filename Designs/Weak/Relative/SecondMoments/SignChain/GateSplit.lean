import Designs.Weak.Relative.SecondMoments.SignChain.Defs
import Designs.Weak.Relative.SecondMoments.SignChain.Algebra

/-!
# One gate on a signed labelling

Step 2 of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`: if the two sites of `e` have the same label,
`P_e g_X = g_X`; otherwise, with `a = l(e.fst)`, `b = l(e.snd)`,
`P_e g_X = ((1−η)/2) g_{merge} + (η/2) g_{e.fst → b} + (η/2) g_{e.snd → a}`,
and the same combination of the `h`'s returns `h(X)` (`h_split`). Step 4: the merge term carries at
least the fraction `p'` of `h(X)` (`h_merge_ge`).
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

namespace SLab

/-- Generic product over labels, with `ψ` a weight on fibres (`ψ F = χ_F(x)` for `g`,
`ψ F = q^{−|F|}` for `h`). -/
def P (ψ : Finset (Fin n) → ℝ) (Y : SLab n) : ℝ := ∏ k, (1 + spin (Y.t k) * ψ (Y.fib k))

/-- The product over labels other than `a`, `b`. -/
def Pr (ψ : Finset (Fin n) → ℝ) (Y : SLab n) (a b : Fin n) : ℝ :=
  ∏ k ∈ (univ.erase a).erase b, (1 + spin (Y.t k) * ψ (Y.fib k))

theorem Pr_comm (ψ : Finset (Fin n) → ℝ) (Y : SLab n) (a b : Fin n) :
    Pr ψ Y a b = Pr ψ Y b a := by
  unfold Pr
  rw [Finset.erase_right_comm]

theorem P_split (ψ : Finset (Fin n) → ℝ) (Y : SLab n) {a b : Fin n} (hab : a ≠ b) :
    P ψ Y = (1 + spin (Y.t a) * ψ (Y.fib a)) * (1 + spin (Y.t b) * ψ (Y.fib b)) * Pr ψ Y a b := by
  unfold P Pr
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩), mul_assoc]

theorem mem_fib {X : SLab n} {k s : Fin n} : s ∈ X.fib k ↔ X.l s = k := by simp [fib]

theorem spin_beq (a b : Bool) : spin (a == b) = spin a * spin b := by
  cases a <;> cases b <;> simp [spin]

theorem merge_fib_a (X : SLab n) {a b : Fin n} (hab : a ≠ b) : (X.merge a b).fib a = ∅ := by
  ext s
  simp only [mem_fib, merge, Finset.notMem_empty, iff_false]
  split_ifs with h
  · exact hab.symm
  · exact h

theorem merge_fib_b (X : SLab n) {a b : Fin n} (_hab : a ≠ b) :
    (X.merge a b).fib b = X.fib a ∪ X.fib b := by
  ext s
  simp only [mem_fib, merge, Finset.mem_union]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem merge_fib_other (X : SLab n) {a b k : Fin n} (hka : k ≠ a) (hkb : k ≠ b) :
    (X.merge a b).fib k = X.fib k := by
  ext s
  simp only [mem_fib, merge]
  split_ifs with h
  · simp [h, Ne.symm hkb, Ne.symm hka]
  · rfl

theorem merge_t_a (X : SLab n) {a b : Fin n} : (X.merge a b).t a = true := by
  simp [merge]

theorem merge_t_b (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    (X.merge a b).t b = (X.t a == X.t b) := by
  simp [merge, Function.update_of_ne hab.symm]

theorem merge_t_other (X : SLab n) {a b k : Fin n} (hka : k ≠ a) (hkb : k ≠ b) :
    (X.merge a b).t k = X.t k := by
  simp [merge, Function.update_of_ne hka, Function.update_of_ne hkb]

theorem Pr_merge (ψ : Finset (Fin n) → ℝ) (X : SLab n) {a b : Fin n} :
    Pr ψ (X.merge a b) a b = Pr ψ X a b := by
  unfold Pr
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_erase] at hk
  rw [merge_fib_other X hk.2.1 hk.1, merge_t_other X hk.2.1 hk.1]

theorem P_merge (ψ : Finset (Fin n) → ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    P ψ (X.merge a b) = (1 + spin true * ψ ∅) *
      (1 + spin (X.t a == X.t b) * ψ (X.fib a ∪ X.fib b)) * Pr ψ X a b := by
  rw [P_split ψ _ hab, merge_fib_a X hab, merge_fib_b X hab, merge_t_a, merge_t_b X hab,
    Pr_merge]

theorem move_fib_old (X : SLab n) {i c : Fin n} (hc : c ≠ X.l i) :
    (X.move i c).fib (X.l i) = (X.fib (X.l i)).erase i := by
  ext s
  simp only [mem_fib, move, Finset.mem_erase]
  by_cases h : s = i
  · subst h; simp [hc]
  · simp [h]

theorem move_fib_new (X : SLab n) {i c : Fin n} (hc : c ≠ X.l i) :
    (X.move i c).fib c = insert i (X.fib c) := by
  ext s
  simp only [mem_fib, move, Finset.mem_insert]
  by_cases h : s = i
  · subst h; simp
  · simp [h]

theorem move_fib_other (X : SLab n) {i c k : Fin n} (hk : k ≠ X.l i) (hkc : k ≠ c) :
    (X.move i c).fib k = X.fib k := by
  ext s
  simp only [mem_fib, move]
  by_cases h : s = i
  · subst h; simp [Ne.symm hk, Ne.symm hkc]
  · simp [Function.update_of_ne h]

theorem Pr_move (ψ : Finset (Fin n) → ℝ) (X : SLab n) {i c : Fin n} :
    Pr ψ (X.move i c) (X.l i) c = Pr ψ X (X.l i) c := by
  unfold Pr
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_erase] at hk
  rw [move_fib_other X hk.2.1 hk.1]
  rfl

theorem P_move (ψ : Finset (Fin n) → ℝ) (X : SLab n) {i c : Fin n} (hc : c ≠ X.l i) :
    P ψ (X.move i c) = (1 + spin (X.t (X.l i)) * ψ ((X.fib (X.l i)).erase i)) *
      (1 + spin (X.t c) * ψ (insert i (X.fib c))) * Pr ψ X (X.l i) c := by
  rw [P_split ψ _ hc.symm, move_fib_old X hc, move_fib_new X hc, Pr_move]
  rfl

/-- Both sites in the same fibre or neither: `χ_T` is invariant under `x ↦ x^e`. -/
theorem charF_flip_inv (e : Gate n) (T : Finset (Fin n)) (x : Config n)
    (h : e.fst ∈ T ↔ e.snd ∈ T) : charF T (e.flip x) = charF T x := by
  rw [charF_split T _ e.ne, charF_split T x e.ne, flip_fst, flip_snd, charF_flip_rest]
  by_cases h1 : e.fst ∈ T
  · have h2 := h.1 h1
    simp [h1, h2, spin_not]
  · have h2 : e.snd ∉ T := fun h2 => h1 (h.2 h2)
    simp [h1, h2]

theorem charF_fst_only (e : Gate n) (T : Finset (Fin n)) (x : Config n) (hi : e.fst ∈ T)
    (hj : e.snd ∉ T) :
    charF T x = spin (x e.fst) * charF (T.erase e.fst) x ∧
    charF T (e.flip x) = spin (!x e.fst) * charF (T.erase e.fst) x ∧
    charF (T.erase e.fst) (e.flip x) = charF (T.erase e.fst) x := by
  have he : (T.erase e.fst).erase e.snd = T.erase e.fst :=
    Finset.erase_eq_of_notMem (by simp [Finset.mem_erase, hj])
  have h3 : charF (T.erase e.fst) (e.flip x) = charF (T.erase e.fst) x := by
    have := charF_flip_rest e T x
    rwa [he] at this
  refine ⟨?_, ?_, h3⟩
  · rw [charF_split T x e.ne, he]; simp [hi, hj]
  · rw [charF_split T (e.flip x) e.ne, flip_fst, he, h3]; simp [hi, hj]

theorem charF_snd_only (e : Gate n) (T : Finset (Fin n)) (x : Config n) (hi : e.fst ∉ T)
    (hj : e.snd ∈ T) :
    charF T x = spin (x e.snd) * charF (T.erase e.snd) x ∧
    charF T (e.flip x) = spin (!x e.snd) * charF (T.erase e.snd) x ∧
    charF (T.erase e.snd) (e.flip x) = charF (T.erase e.snd) x := by
  have he : (T.erase e.fst).erase e.snd = T.erase e.snd := by
    rw [Finset.erase_eq_of_notMem hi]
  have h3 : charF (T.erase e.snd) (e.flip x) = charF (T.erase e.snd) x := by
    have := charF_flip_rest e T x
    rwa [he] at this
  refine ⟨?_, ?_, h3⟩
  · rw [charF_split T x e.ne, he]; simp [hi, hj]
  · rw [charF_split T (e.flip x) e.ne, flip_snd, he, h3]; simp [hi, hj]

theorem gate_same {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) (hab : X.l e.fst = X.l e.snd) :
    (gateKernel q e).mulVec X.g = X.g := by
  funext x
  have hinv : X.g (e.flip x) = X.g x := by
    unfold g
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [charF_flip_inv e _ x (by simp [mem_fib, hab])]
  have hden : piWeight q x + piWeight q (e.flip x) ≠ 0 :=
    (add_pos (piWeight_pos hq _) (piWeight_pos hq _)).ne'
  rw [mulVec_gate, hinv, div_eq_iff hden]
  ring

/-- The `g`-identity with the labels `a = l(e.fst)`, `b = l(e.snd)` as parameters. -/
theorem gate_split_core {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) {a b : Fin n}
    (ha : X.l e.fst = a) (hb : X.l e.snd = b) (hab : a ≠ b) :
    (gateKernel q e).mulVec X.g = fun x =>
      (1 - eta q) / 2 * (X.merge a b).g x +
        eta q / 2 * (X.move e.fst b).g x + eta q / 2 * (X.move e.snd a).g x := by
  funext x
  have hi : e.fst ∈ X.fib a := mem_fib.2 ha
  have hj : e.snd ∈ X.fib b := mem_fib.2 hb
  have hia : e.fst ∉ X.fib b := fun h => hab (ha.symm.trans (mem_fib.1 h))
  have hjb : e.snd ∉ X.fib a := fun h => hab ((mem_fib.1 h).symm.trans hb) |>.elim
  have hdisj : Disjoint (X.fib a) (X.fib b) :=
    Finset.disjoint_left.2 fun s h1 h2 => hab ((mem_fib.1 h1).symm.trans (mem_fib.1 h2))
  obtain ⟨hA1, hA2, hA3⟩ := charF_fst_only e (X.fib a) x hi hjb
  obtain ⟨hB1, hB2, hB3⟩ := charF_snd_only e (X.fib b) x hia hj
  have hR : Pr (fun F => charF F (e.flip x)) X a b = Pr (fun F => charF F x) X a b := by
    unfold Pr
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    have h1 : e.fst ∉ X.fib k := fun h => hk.2.1 (ha.symm.trans (mem_fib.1 h)).symm
    have h2 : e.snd ∉ X.fib k := fun h => hk.1 (hb.symm.trans (mem_fib.1 h)).symm
    beta_reduce
    rw [charF_flip_inv e (X.fib k) x (by simp [h1, h2])]
  have hX : X.g x = (1 + spin (X.t a) * charF (X.fib a) x) * (1 + spin (X.t b) * charF (X.fib b) x) *
      Pr (fun F => charF F x) X a b := P_split (fun F => charF F x) X hab
  have hX' : X.g (e.flip x) = (1 + spin (X.t a) * charF (X.fib a) (e.flip x)) *
      (1 + spin (X.t b) * charF (X.fib b) (e.flip x)) * Pr (fun F => charF F x) X a b := by
    rw [← hR]; exact P_split (fun F => charF F (e.flip x)) X hab
  have hM : (X.merge a b).g x = (1 + spin true * charF ∅ x) *
      (1 + spin (X.t a == X.t b) * charF (X.fib a ∪ X.fib b) x) * Pr (fun F => charF F x) X a b :=
    P_merge (fun F => charF F x) X hab
  have hc : (X.move e.fst b).g x = (1 + spin (X.t a) * charF ((X.fib a).erase e.fst) x) *
      (1 + spin (X.t b) * charF (insert e.fst (X.fib b)) x) * Pr (fun F => charF F x) X a b := by
    have := P_move (fun F => charF F x) X (i := e.fst) (c := b) (by rw [ha]; exact hab.symm)
    rw [ha] at this
    exact this
  have hd : (X.move e.snd a).g x = (1 + spin (X.t b) * charF ((X.fib b).erase e.snd) x) *
      (1 + spin (X.t a) * charF (insert e.snd (X.fib a)) x) * Pr (fun F => charF F x) X a b := by
    have := P_move (fun F => charF F x) X (i := e.snd) (c := a) (by rw [hb]; exact hab)
    rw [hb] at this
    refine Eq.trans this ?_
    rw [Pr_comm]
  have hden : piWeight q x + piWeight q (e.flip x) ≠ 0 :=
    (add_pos (piWeight_pos hq _) (piWeight_pos hq _)).ne'
  have hS : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hq (x i)
  have hU : charF (X.fib a ∪ X.fib b) x = charF (X.fib a) x * charF (X.fib b) x :=
    Finset.prod_union hdisj
  have hIb : charF (insert e.fst (X.fib b)) x = spin (x e.fst) * charF (X.fib b) x :=
    Finset.prod_insert hia
  have hIa : charF (insert e.snd (X.fib a)) x = spin (x e.snd) * charF (X.fib a) x :=
    Finset.prod_insert hjb
  have hE : charF (∅ : Finset (Fin n)) x = 1 := Finset.prod_empty
  rw [mulVec_gate, div_eq_iff hden, hX, hX', hM, hc, hd, hU, hIb, hIa, hE, hA2, hB2, hA1, hB1,
    piWeight_split_flip q e x, piWeight_split q e x]
  generalize x e.fst = s
  generalize x e.snd = t
  generalize charF ((X.fib a).erase e.fst) x = α
  generalize charF ((X.fib b).erase e.snd) x = β
  generalize Pr (fun F => charF F x) X a b = R
  generalize ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) = S
  generalize X.t a = ta
  generalize X.t b = tb
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hT := siteW_true hq
  have hF := siteW_false hq
  cases s <;> cases t <;> cases ta <;> cases tb <;>
    simp [spin, hT, hF, eta] <;> field_simp <;> ring

theorem gate_split {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) (hab : X.l e.fst ≠ X.l e.snd) :
    (gateKernel q e).mulVec X.g = fun x =>
      (1 - eta q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).g x +
        eta q / 2 * (X.move e.fst (X.l e.snd)).g x + eta q / 2 * (X.move e.snd (X.l e.fst)).g x :=
  gate_split_core hq X e rfl rfl hab

/-- The `h`-values of `X`, of the merge and of the two moves, split into the parts `a`, `b` and
the common rest. -/
theorem h_forms {q : ℝ} (X : SLab n) (e : Gate n) {a b : Fin n}
    (ha : X.l e.fst = a) (hb : X.l e.snd = b) (hab : a ≠ b) :
    ∃ m m' : ℕ, 1 ≤ m + 1 ∧ (X.fib a).card = m + 1 ∧ (X.fib b).card = m' + 1 ∧
      X.h q = (1 + spin (X.t a) * q⁻¹ ^ (m + 1)) * (1 + spin (X.t b) * q⁻¹ ^ (m' + 1)) *
        Pr (fun F => q⁻¹ ^ F.card) X a b ∧
      (X.merge a b).h q = (1 + spin true * q⁻¹ ^ 0) *
        (1 + spin (X.t a == X.t b) * q⁻¹ ^ (m + 1 + (m' + 1))) *
        Pr (fun F => q⁻¹ ^ F.card) X a b ∧
      (X.move e.fst b).h q = (1 + spin (X.t a) * q⁻¹ ^ m) *
        (1 + spin (X.t b) * q⁻¹ ^ (m' + 1 + 1)) * Pr (fun F => q⁻¹ ^ F.card) X a b ∧
      (X.move e.snd a).h q = (1 + spin (X.t b) * q⁻¹ ^ m') *
        (1 + spin (X.t a) * q⁻¹ ^ (m + 1 + 1)) * Pr (fun F => q⁻¹ ^ F.card) X a b := by
  have hi : e.fst ∈ X.fib a := mem_fib.2 ha
  have hj : e.snd ∈ X.fib b := mem_fib.2 hb
  have hia : e.fst ∉ X.fib b := fun h => hab (ha.symm.trans (mem_fib.1 h))
  have hjb : e.snd ∉ X.fib a := fun h => hab ((mem_fib.1 h).symm.trans hb) |>.elim
  have hdisj : Disjoint (X.fib a) (X.fib b) :=
    Finset.disjoint_left.2 fun s h1 h2 => hab ((mem_fib.1 h1).symm.trans (mem_fib.1 h2))
  have hma := Finset.card_erase_add_one hi
  have hmb := Finset.card_erase_add_one hj
  refine ⟨_, _, le_add_self, hma.symm, hmb.symm, ?_, ?_, ?_, ?_⟩
  · have := P_split (fun F => q⁻¹ ^ F.card) X hab
    simp only [← hma, ← hmb] at this
    exact this
  · have := P_merge (fun F => q⁻¹ ^ F.card) X hab
    rw [Finset.card_union_of_disjoint hdisj, ← hma, ← hmb, Finset.card_empty] at this
    exact this
  · have := P_move (fun F => q⁻¹ ^ F.card) X (i := e.fst) (c := b) (by rw [ha]; exact hab.symm)
    rw [ha] at this
    simp only [Finset.card_insert_of_notMem hia, ← hmb] at this
    exact this
  · have := P_move (fun F => q⁻¹ ^ F.card) X (i := e.snd) (c := a) (by rw [hb]; exact hab)
    rw [hb] at this
    simp only [Finset.card_insert_of_notMem hjb, ← hma] at this
    refine Eq.trans this ?_
    rw [Pr_comm]

theorem h_split_core {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) {a b : Fin n}
    (ha : X.l e.fst = a) (hb : X.l e.snd = b) (hab : a ≠ b) :
    (1 - eta q) / 2 * (X.merge a b).h q +
        eta q / 2 * (X.move e.fst b).h q + eta q / 2 * (X.move e.snd a).h q = X.h q := by
  obtain ⟨m, m', -, -, -, hX, hM, hc, hd⟩ := h_forms (q := q) X e ha hb hab
  rw [hX, hM, hc, hd]
  generalize Pr (fun F => q⁻¹ ^ F.card) X a b = R
  generalize X.t a = ta
  generalize X.t b = tb
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [pow_succ, pow_add, pow_zero]
  generalize q⁻¹ ^ m = A
  generalize q⁻¹ ^ m' = B
  cases ta <;> cases tb <;> simp [spin, eta] <;> field_simp <;> ring

theorem h_split {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) (hab : X.l e.fst ≠ X.l e.snd) :
    (1 - eta q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).h q +
        eta q / 2 * (X.move e.fst (X.l e.snd)).h q + eta q / 2 * (X.move e.snd (X.l e.fst)).h q =
      X.h q :=
  h_split_core hq X e rfl rfl hab

theorem Pr_nonneg {q : ℝ} (hq : 1 < q) (Y : SLab n) (a b : Fin n) :
    0 ≤ Pr (fun F => q⁻¹ ^ F.card) Y a b := by
  refine Finset.prod_nonneg fun k _ => ?_
  have h0 : 0 ≤ q⁻¹ := by have : 0 < q := by linarith
                          positivity
  have h1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have h2 := pow_le_one₀ (n := (Y.fib k).card) h0 h1
  have h3 : 0 ≤ q⁻¹ ^ (Y.fib k).card := pow_nonneg h0 _
  have hs : spin (Y.t k) = 1 ∨ spin (Y.t k) = -1 := by cases Y.t k <;> simp [spin]
  rcases hs with hs | hs <;> rw [hs] <;> linarith

theorem h_merge_ge {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Gate n) (hab : X.l e.fst ≠ X.l e.snd) :
    pPrime q * X.h q ≤ (1 - eta q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).h q := by
  obtain ⟨m, m', hm, hma, hmb, hX, hM, -, -⟩ := h_forms (q := q) X e rfl rfl hab
  have hR := Pr_nonneg hq X (X.l e.fst) (X.l e.snd)
  have key := merge_weight_ge hq (m := m + 1) (m' := m' + 1) le_add_self le_add_self
    (X.t (X.l e.fst)) (X.t (X.l e.snd))
  have := mul_le_mul_of_nonneg_right key hR
  rw [hX, hM]
  have hs : spin true = 1 := by simp [spin]
  rw [hs, pow_zero]
  nlinarith [this]

end SLab

end BlockEquilibration
