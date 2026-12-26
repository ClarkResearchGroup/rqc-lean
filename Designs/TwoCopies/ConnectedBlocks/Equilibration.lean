import Designs.TwoCopies.ConnectedBlocks.ClusterProcess
import Designs.TwoCopies.ConnectedBlocks.Domination
import Designs.TwoCopies.ConnectedBlocks.VoterGenealogy

/-!
# Assembly: Steps 3, 4, 6 and the corollary

## Main results

* `Zeq η D σ τ`: the part of the partition function `ZFun η D σ τ` with one cluster; it depends on `σ` only through its
  parity (`Zeq_parity`);
* `le_Zeq`: `(1 - δ) ZFun ≤ Zeq` at every `(σ, τ)` if `Fval θ D ⊥ ≤ δ`, `θ = 4q/(q + 1)²` (comparison with percolation,
  `domination`);
* `le_sum_Zeq`: `2^n (1 - Fval η D ⊥) ≤ ∑_τ Zeq η D σ τ` with the smaller rate `η = 2q/(q² + 1)`; no comparison is
  needed for the sum over `τ`;
* `le_sectorWeight`, `sectorWeight_le`: bounds for a schedule kernel on a sector hold for the sector kernel;
* `ratio_of_Fval`, `mainTheorem`, `relErrorBound`, `depthCorollary`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Number of clusters meeting the surviving labels: `c(ω)`. -/
def clusterCount (D : List (Fin n × Fin n)) (ω : Fin D.length → Bool) : ℕ :=
  numClasses ((connS (edgeAt D id) ω).comap (labels D id))

private theorem connS_cons {m : ℕ} (h : Fin (m + 1) → Fin n × Fin n) (b : Bool)
    (ω : Fin m → Bool) :
    connS h (Fin.cons b ω : Fin (m + 1) → Bool) =
      (if b then pairS (h 0).1 (h 0).2 else ⊥) ⊔ connS (fun i => h i.succ) ω := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact le_sup_left
    · simp only [Fin.cons_succ]
      exact le_sup_of_le_right
        (le_iSup (fun j => if ω j then pairS (h j.succ).1 (h j.succ).2 else ⊥) j)
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · refine le_iSup_of_le 0 ?_
      simp
    · refine le_iSup_of_le j.succ ?_
      simp

private theorem perc_aux (p : ℝ) (D : List (Fin n × Fin n)) (l : Fin n → Fin n)
    (s : Setoid (Fin n)) :
    ∑ ω, percWeight p ω *
        ((numClasses ((s ⊔ connS (edgeAt D l) ω).comap (labels D l)) : ℝ) - 1) =
      Fval (1 - p) D (s.comap l) := by
  induction D generalizing l s with
  | nil =>
    have : IsEmpty (Fin ([] : List (Fin n × Fin n)).length) := Fin.isEmpty
    have hc : ∀ ω : Fin 0 → Bool, connS (edgeAt [] l) ω = ⊥ := fun ω => iSup_of_empty _
    change ∑ ω : Fin 0 → Bool, percWeight p ω *
      ((numClasses ((s ⊔ connS (edgeAt [] l) ω).comap l) : ℝ) - 1) = _
    simp [percWeight, hc, Fval]
  | cons e D ih =>
    obtain ⟨u, v⟩ := e
    have hedge : (fun i : Fin D.length => edgeAt ((u, v) :: D) l i.succ) =
        edgeAt D (l ∘ relabel u v) := by
      funext i
      obtain ⟨i, hi⟩ := i
      rfl
    have key : ∀ (b : Bool) (ω : Fin D.length → Bool),
        connS (edgeAt ((u, v) :: D) l) (Fin.cons b ω : Fin (D.length + 1) → Bool) =
          (if b then pairS (l u) (l v) else ⊥) ⊔ connS (edgeAt D (l ∘ relabel u v)) ω := by
      intro b ω
      have := connS_cons (m := D.length) (edgeAt ((u, v) :: D) l) b ω
      rw [hedge] at this
      exact this
    have hcomap : (s ⊔ pairS (l u) (l v)).comap (l ∘ relabel u v) =
        s.comap l ⊔ pairS u v := by
      rw [Setoid.comap_comp, comap_sup_pairS]
      exact moveS_sup_pairS _ u v
    let f : (Fin (D.length + 1) → Bool) → ℝ := fun ω => percWeight p ω *
      ((numClasses ((s ⊔ connS (edgeAt ((u, v) :: D) l) ω).comap
        (labels D (l ∘ relabel u v))) : ℝ) - 1)
    have h1 : ∑ ω' : Fin D.length → Bool, f (Fin.cons true ω') =
        p * Fval (1 - p) D (s.comap l ⊔ pairS u v) := by
      rw [← hcomap, ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [f, percWeight_cons, key, ite_true, sup_assoc, mul_assoc]
    have h2 : ∑ ω' : Fin D.length → Bool, f (Fin.cons false ω') =
        (1 - p) * Fval (1 - p) D (moveS (s.comap l) u v) := by
      have hm : moveS (s.comap l) u v = s.comap (l ∘ relabel u v) := rfl
      rw [hm, ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [f, percWeight_cons, key, mul_assoc]
    change ∑ ω, f ω = _
    rw [sum_fin_cons, h1, h2]
    simp only [Fval]
    ring

/-- `δ_d`, computed by the recursion of Step 5. -/
theorem perc_clusterCount (p : ℝ) (D : List (Fin n × Fin n)) :
    ∑ ω, percWeight p ω * ((clusterCount D ω : ℝ) - 1) = Fval (1 - p) D ⊥ := by
  have h := perc_aux p D id ⊥
  simp only [bot_sup_eq] at h
  exact h

private theorem le_joinAll (D : List (Fin n × Fin n)) (t : Setoid (Fin n)) : t ≤ joinAll D t := by
  induction D generalizing t with
  | nil => exact le_rfl
  | cons e D ih => exact le_sup_left.trans (ih _)

private theorem joinAll_rel_of_mem {D : List (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∈ D)
    (t : Setoid (Fin n)) : joinAll D t e.1 e.2 := by
  induction D generalizing t with
  | nil => cases he
  | cons d D ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact le_joinAll D _ ((le_sup_right : pairS e.1 e.2 ≤ t ⊔ pairS e.1 e.2)
        (pairS_le.1 le_rfl))
    · exact ih h _

private theorem oriented_mem {R : List (Gate n)} {D : List (Fin n × Fin n)}
    (hD : Oriented R D) : ∀ g ∈ R, ∃ d ∈ D, d = (g.fst, g.snd) ∨ d = (g.snd, g.fst) := by
  unfold Oriented at hD
  induction hD with
  | nil => simp
  | @cons a b _ _ h _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨b, by simp, h⟩
    · obtain ⟨d, hd, hd'⟩ := ih g hg
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

private theorem oriented_ne {R : List (Gate n)} {D : List (Fin n × Fin n)}
    (hD : Oriented R D) : ∀ d ∈ D, d.1 ≠ d.2 := by
  unfold Oriented at hD
  induction hD with
  | nil => simp
  | @cons a b _ _ h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases h with rfl | rfl
      · exact a.ne
      · exact a.ne.symm
    · exact ih d hd

private theorem oriented_append {A B : List (Gate n)} {D : List (Fin n × Fin n)}
    (h : Oriented (A ++ B) D) :
    ∃ D₁ D₂, D = D₁ ++ D₂ ∧ Oriented A D₁ ∧ Oriented B D₂ := by
  induction A generalizing D with
  | nil => exact ⟨[], D, rfl, List.Forall₂.nil, h⟩
  | cons a A ih =>
    obtain ⟨d, D', h1, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨D₁, D₂, rfl, h3, h4⟩ := ih h2
    exact ⟨d :: D₁, D₂, rfl, List.Forall₂.cons h1 h3, h4⟩

private theorem joinAll_top_of_connected {W : List (Gate n)} {D : List (Fin n × Fin n)}
    (hW : (gateGraph W).Connected) (hD : Oriented W.reverse D) :
    joinAll D (⊥ : Setoid (Fin n)) = ⊤ := by
  have adj : ∀ a b, (gateGraph W).Adj a b → joinAll D (⊥ : Setoid (Fin n)) a b := by
    intro a b hab
    rw [gateGraph, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨g, hg, hz⟩, _⟩ := hab
    obtain ⟨d, hd, hd'⟩ := oriented_mem hD g (List.mem_reverse.2 hg)
    have h1 : joinAll D (⊥ : Setoid (Fin n)) g.fst g.snd := by
      rcases hd' with rfl | rfl
      · exact joinAll_rel_of_mem hd _
      · exact Setoid.symm' _ (joinAll_rel_of_mem hd _)
    rcases Sym2.eq_iff.mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact Setoid.symm' _ h1
  rw [eq_top_iff]
  intro x y hxy
  clear hxy
  obtain ⟨p⟩ := hW.preconnected x y
  induction p with
  | nil => exact Setoid.refl' _ _
  | cons h _ ih => exact Setoid.trans' _ (adj _ _ h) ih

private theorem take_drop_take {α : Type*} (S : List α) {a c d : ℕ} (h : d + 1 ≤ a) :
    ((S.take a).drop c).take (d + 1 - c) = (S.drop c).take (d + 1 - c) := by
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- Windows of the schedule give windows of every orientation of its reverse. -/
theorem hasWindowsRec_of_hasDisjointWindows {S : List (Gate n)} {K : ℕ}
    (h : HasDisjointWindows S K) {D : List (Fin n × Fin n)} (hD : Oriented S.reverse D) :
    HasWindowsRec K D := by
  induction K generalizing S D with
  | zero => trivial
  | succ K ih =>
    obtain ⟨w, hw, hdis⟩ := h
    obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image univ (fun k => (w k).1) ⟨0, mem_univ _⟩
    obtain ⟨hab, hb, hconn⟩ := hw k0
    have hlt : ∀ k, k ≠ k0 → (w k).2 < (w k0).1 := by
      intro k hk
      by_contra hc
      exact Finset.disjoint_left.mp (hdis k k0 hk)
        (mem_Icc.2 ⟨hk0 k (mem_univ _), not_lt.1 hc⟩) (mem_Icc.2 ⟨le_rfl, hab⟩)
    have hpre : HasDisjointWindows (S.take (w k0).1) K := by
      refine ⟨fun k => w (k0.succAbove k), fun k => ?_, fun k l hkl => ?_⟩
      · change IsWindow _ (w (k0.succAbove k)).1 (w (k0.succAbove k)).2
        have hne := Fin.succAbove_ne k0 k
        have h1 := hlt _ hne
        obtain ⟨hcd, hd, hc⟩ := hw (k0.succAbove k)
        refine ⟨hcd, ?_, ?_⟩
        · rw [List.length_take]
          omega
        · rw [take_drop_take _ h1]
          exact hc
      · exact hdis _ _ fun e => hkl (Fin.succAbove_right_injective e)
    have hS : S = S.take (w k0).1 ++ ((S.drop (w k0).1).take ((w k0).2 + 1 - (w k0).1) ++
        S.drop ((w k0).2 + 1)) := by
      have h1 : S.drop ((w k0).2 + 1) =
          (S.drop (w k0).1).drop ((w k0).2 + 1 - (w k0).1) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [h1, List.take_append_drop, List.take_append_drop]
    have hR : S.reverse = (S.drop ((w k0).2 + 1)).reverse ++
        (((S.drop (w k0).1).take ((w k0).2 + 1 - (w k0).1)).reverse ++
          (S.take (w k0).1).reverse) := by
      conv_lhs => rw [hS]
      simp [List.reverse_append]
    rw [hR] at hD
    obtain ⟨D₁, D', rfl, h1, h'⟩ := oriented_append hD
    obtain ⟨D₂, D₃, rfl, h2, h3⟩ := oriented_append h'
    exact ⟨D₁, D₂, D₃, by simp, joinAll_top_of_connected hconn h2, ih hpre h3⟩

private theorem eta_pos {q : ℝ} (hq : 1 < q) : 0 < eta q :=
  div_pos (by linarith) (by positivity)

private theorem eta_lt_one {q : ℝ} (hq : 1 < q) : eta q < 1 :=
  (div_lt_one (by positivity)).2 (by nlinarith [sq_pos_of_pos (sub_pos.2 hq)])

private theorem theta_pos {q : ℝ} (hq : 1 < q) : 0 < theta q :=
  div_pos (by linarith) (pow_pos (by linarith) 2)

private theorem theta_lt_one {q : ℝ} (hq : 1 < q) : theta q < 1 :=
  (div_lt_one (pow_pos (by linarith) 2)).2 (by nlinarith [sq_pos_of_pos (sub_pos.2 hq)])

private theorem one_sub_perc {q : ℝ} (hq : 1 < q) :
    1 - (1 - eta q) / (1 + eta q) = theta q := by
  have h0 : q + 1 ≠ 0 := by linarith
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 1 + eta q = (q + 1) ^ 2 / (q ^ 2 + 1) := by
    unfold eta
    field_simp
    ring
  have h3 : 1 + eta q ≠ 0 := by
    rw [h2]
    positivity
  have h4 : 1 - (1 - eta q) / (1 + eta q) = 2 * eta q / (1 + eta q) := by
    field_simp
    ring
  rw [h4, h2]
  unfold eta theta
  field_simp
  ring

/-- The contribution of the configuration `ω` to `Z_d(σ, τ)`. -/
private def clW (D : List (Fin n × Fin n)) (ω : Fin D.length → Bool) (σ τ : Config n) : ℝ :=
  clusterW (connS (edgeAt D id) ω) (zeta (labels D id) σ τ)

/-- The part of `Z_d(σ, τ)` with a single cluster. -/
def Zeq (η : ℝ) (D : List (Fin n × Fin n)) (σ τ : Config n) : ℝ :=
  ∑ ω, bondWeight η ω * (if clusterCount D ω = 1 then clW D ω σ τ else 0)

private theorem bondWeight_nonneg {m : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (ω : Fin m → Bool) : 0 ≤ bondWeight η ω :=
  Finset.prod_nonneg fun i _ => by
    split_ifs <;> linarith

private theorem clW_nonneg (D : List (Fin n × Fin n)) (ω : Fin D.length → Bool)
    (σ τ : Config n) : 0 ≤ clW D ω σ τ :=
  clusterW_nonneg _ (zeta_sq _ _ _)

private theorem ZFun_eq (η : ℝ) (D : List (Fin n × Fin n)) (σ τ : Config n) :
    ZFun η D σ τ = ∑ ω, bondWeight η ω * clW D ω σ τ := by
  unfold ZFun clW
  rw [← fk_expansion]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1

theorem Zeq_le {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (D : List (Fin n × Fin n))
    (σ τ : Config n) : Zeq η D σ τ ≤ ZFun η D σ τ := by
  rw [ZFun_eq]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (bondWeight_nonneg h0 h1 ω)
  split_ifs
  · exact le_rfl
  · exact clW_nonneg D ω σ τ

theorem le_Zeq {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {δ : ℝ} {D : List (Fin n × Fin n)}
    (hF : Fval (theta q) D (⊥ : Setoid (Fin n)) ≤ δ) (σ τ : Config n) :
    (1 - δ) * ZFun (eta q) D σ τ ≤ Zeq (eta q) D σ τ := by
  have hη0 := eta_pos hq
  have hη1 := eta_lt_one hq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let c : (Fin D.length → Bool) → ℝ := fun ω => (clusterCount D ω : ℝ) - 1
  have h1 : ZFun (eta q) D σ τ - Zeq (eta q) D σ τ ≤
      ∑ ω, bondWeight (eta q) ω * clW D ω σ τ * c ω := by
    rw [ZFun_eq]
    unfold Zeq
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hc : clusterCount D ω = 1
    · simp [c, hc]
    · have hb := mul_nonneg (bondWeight_nonneg hη0 hη1 ω) (clW_nonneg D ω σ τ)
      have hp : 1 ≤ clusterCount D ω := numClasses_pos _
      have h2 : (2 : ℝ) ≤ clusterCount D ω := by
        exact_mod_cast (by omega : 2 ≤ clusterCount D ω)
      rw [ite_eq_right hc, mul_zero, sub_zero]
      exact le_mul_of_one_le_right hb (by simp only [c]; linarith)
  have hanti : Antitone c := by
    intro ω ω' hle
    have : numClasses ((connS (edgeAt D id) ω').comap (labels D id)) ≤
        numClasses ((connS (edgeAt D id) ω).comap (labels D id)) :=
      numClasses_anti fun _ _ hxy => connS_mono _ hle hxy
    have h' : (clusterCount D ω' : ℝ) ≤ clusterCount D ω := by exact_mod_cast this
    simp only [c]
    linarith
  have hdom := domination hη0 hη1 (fun ω => clW D ω σ τ) c (fun ω => clW_nonneg D ω σ τ)
    (fun ω i _ => by
      simp only [clW]
      rw [connS_update]
      exact clusterW_le_two_mul _ (zeta_sq _ _ _) _ _) hanti
  have hperc : ∑ ω, percWeight ((1 - eta q) / (1 + eta q)) ω * c ω = Fval (theta q) D ⊥ := by
    rw [← one_sub_perc hq]
    exact perc_clusterCount _ D
  rw [hperc, ← ZFun_eq] at hdom
  have hZ : 0 ≤ ZFun (eta q) D σ τ := by
    rw [ZFun_eq]
    exact Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bondWeight_nonneg hη0 hη1 ω) (clW_nonneg D ω σ τ)
  have := mul_le_mul_of_nonneg_left hF hZ
  linarith

private theorem clW_parity {D : List (Fin n × Fin n)} {ω : Fin D.length → Bool}
    (hc : clusterCount D ω = 1) {σ σ' : Config n} (hp : parity σ = parity σ') (τ : Config n) :
    clW D ω σ τ = clW D ω σ' τ := by
  unfold clW clusterW
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · rw [prod_zeta, prod_zeta]
    congr 1
    have hall : ∀ x y, labels D id x ∈ T ↔ labels D id y ∈ T := fun x y => by
      have h : (connS (edgeAt D id) ω) (labels D id x) (labels D id y) :=
        subsingleton_of_numClasses_eq_one hc x y
      exact iff_of_eq (Setoid.ker_def.mp (hT h))
    by_cases hx : ∃ x, labels D id x ∈ T
    · obtain ⟨x, hx⟩ := hx
      have : (univ.filter fun i => labels D id i ∈ T) = univ :=
        Finset.filter_true_of_mem fun y _ => (hall x y).1 hx
      rw [this]
      exact hp
    · have : (univ.filter fun i => labels D id i ∈ T) = ∅ :=
        Finset.filter_false_of_mem fun y _ h => hx ⟨y, h⟩
      rw [this]
      simp [charF]
  · rfl

theorem Zeq_parity (η : ℝ) (D : List (Fin n × Fin n)) {σ σ' : Config n}
    (hp : parity σ = parity σ') (τ : Config n) : Zeq η D σ τ = Zeq η D σ' τ := by
  unfold Zeq
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hc : clusterCount D ω = 1
  · rw [ite_eq_left hc, ite_eq_left hc, clW_parity hc hp]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-! ## The mass of the configurations with one cluster -/

private theorem sum_charF (T : Finset (Fin n)) : ∑ τ : Config n, charF T τ = if T = ∅ then (2 : ℝ) ^ n else 0 := by
  split_ifs with hT
  · subst hT; simp [charF]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hT
    have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
      (fun i b => if i ∈ T then spin b else 1)
    rw [Fintype.piFinset_univ] at h2
    have h3 : ∀ τ : Config n, charF T τ = ∏ i, if i ∈ T then spin (τ i) else 1 := fun τ => by
      unfold charF
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [h3]
    rw [← h2]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [ha, spin]

/-- Summed over `τ`, only the empty union of clusters contributes. -/
private theorem sum_clW (D : List (Fin n × Fin n)) (ω : Fin D.length → Bool) (σ : Config n) :
    ∑ τ, clW D ω σ τ = (2 : ℝ) ^ n := by
  unfold clW clusterW
  rw [Finset.sum_comm, Finset.sum_eq_single ∅]
  · have h : Sat (connS (edgeAt D id) ω) (∅ : Finset (Fin n)) := fun _ _ _ => Setoid.ker_def.mpr (by simp)
    simp only [ite_eq_left h, Finset.prod_empty]
    simp
  · intro T _ hT
    by_cases hS : Sat (connS (edgeAt D id) ω) T
    · simp only [ite_eq_left hS, prod_zeta]
      rw [← Finset.sum_mul, sum_charF, ite_eq_right hT, zero_mul]
    · simp only [ite_eq_right hS, Finset.sum_const_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The total weight of the configurations with one cluster is at least `2^n (1 - F)`, where `F = Fval η D ⊥` is the
mean number of clusters minus one under percolation of density `1 - η`. -/
theorem le_sum_Zeq {η : ℝ} (hn : 1 ≤ n) (h0 : 0 < η) (h1 : η < 1) (D : List (Fin n × Fin n)) (σ : Config n) :
    (2 : ℝ) ^ n * (1 - Fval η D (⊥ : Setoid (Fin n))) ≤ ∑ τ, Zeq η D σ τ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : ∑ ω : Fin D.length → Bool, bondWeight η ω = 1 := by
    simp only [bondWeight_eq, percWeight_sum]
  have hF : ∑ ω, bondWeight η ω * ((clusterCount D ω : ℝ) - 1) = Fval η D (⊥ : Setoid (Fin n)) := by
    have h := perc_clusterCount (1 - η) D
    rw [sub_sub_cancel] at h
    simpa only [bondWeight_eq] using h
  have hZ : ∑ τ, Zeq η D σ τ = ∑ ω, bondWeight η ω * (if clusterCount D ω = 1 then (2 : ℝ) ^ n else 0) := by
    unfold Zeq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]
    by_cases hc : clusterCount D ω = 1
    · simp only [ite_eq_left hc, sum_clW]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]
  have hL : (2 : ℝ) ^ n * (1 - Fval η D (⊥ : Setoid (Fin n))) =
      ∑ ω, bondWeight η ω * ((2 : ℝ) ^ n * (1 - ((clusterCount D ω : ℝ) - 1))) := by
    have h : ∀ ω, bondWeight η ω * ((2 : ℝ) ^ n * (1 - ((clusterCount D ω : ℝ) - 1))) =
        (2 : ℝ) ^ n * bondWeight η ω - (2 : ℝ) ^ n * (bondWeight η ω * ((clusterCount D ω : ℝ) - 1)) :=
      fun ω => by ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hF]
    ring
  rw [hL, hZ]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (bondWeight_nonneg h0 h1 ω)
  by_cases hc : clusterCount D ω = 1
  · rw [ite_eq_left hc, hc, Nat.cast_one]
    exact le_of_eq (by ring)
  · have hp : 1 ≤ clusterCount D ω := numClasses_pos _
    have h2 : (2 : ℝ) ≤ clusterCount D ω := by exact_mod_cast (by omega : 2 ≤ clusterCount D ω)
    rw [ite_eq_right hc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-! ## The sector measure is stationary -/

private theorem sum_sector_mul_sched {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (τ : Config n) :
    ∑ y : Config n with parity y = parity τ, piWeight q y * schedKernel q S y τ = piWeight q τ := by
  rw [← sched_stationary hq S τ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rfl
  · rw [sched_parity hq S h, mul_zero]

private theorem sum_sector_pos {q : ℝ} (hq : 1 < q) (τ : Config n) :
    0 < ∑ y : Config n with parity y = parity τ, piWeight q y :=
  Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩

/-- A lower bound for the column `τ` of a schedule kernel on the sector of `τ` is one for the sector kernel. -/
theorem le_sectorWeight {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (τ : Config n) {c : ℝ}
    (h : ∀ y, parity y = parity τ → c ≤ schedKernel q S y τ) : c ≤ sectorWeight q τ := by
  unfold sectorWeight
  rw [le_div_iff₀ (sum_sector_pos hq τ), ← sum_sector_mul_sched hq S τ, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h y (Finset.mem_filter.1 hy).2) (piWeight_pos hq y).le

/-- An upper bound for the column `τ` of a schedule kernel on the sector of `τ` is one for the sector kernel. -/
theorem sectorWeight_le {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (τ : Config n) {c : ℝ}
    (h : ∀ y, parity y = parity τ → schedKernel q S y τ ≤ c) : sectorWeight q τ ≤ c := by
  unfold sectorWeight
  rw [div_le_iff₀ (sum_sector_pos hq τ), ← sum_sector_mul_sched hq S τ, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h y (Finset.mem_filter.1 hy).2) (piWeight_pos hq y).le

/-- Step 6 of the sketch, for any bound `δ < 1` on `Fval θ D ⊥` over the orientations `D` of `S^rev`:
every same-sector ratio of `P_S` lies in `[1 - δ, 1/(1 - δ)]`. -/
theorem ratio_of_Fval {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {S : List (Gate n)} {δ : ℝ} (hδ : δ < 1)
    (hF : ∀ D, Oriented S.reverse D → Fval (theta q) D (⊥ : Setoid (Fin n)) ≤ δ)
    (σ τ : Config n) (hστ : parity σ = parity τ) :
    1 - δ ≤ schedKernel q S σ τ / sectorWeight q τ ∧
      schedKernel q S σ τ / sectorWeight q τ ≤ 1 / (1 - δ) := by
  have hδ' : 0 < 1 - δ := by linarith
  have hη0 := eta_pos hq
  have hη1 := eta_lt_one hq
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hs : 0 < sectorWeight q τ := div_pos (piWeight_pos hq τ) (sum_sector_pos hq τ)
  obtain ⟨C, hC⟩ : ∃ C, C = avgDir S.reverse (fun D => Zeq (eta q) D τ τ) / 2 ^ n := ⟨_, rfl⟩
  have hup : ∀ y, parity y = parity τ → C ≤ schedKernel q S y τ := by
    intro y h
    rw [hC, div_le_iff₀ h2, mul_comm, voter_identity hq]
    refine avgDir_mono fun D _ => ?_
    rw [← Zeq_parity _ D h τ]
    exact Zeq_le hη0 hη1 D y τ
  have hlo : ∀ y, parity y = parity τ → schedKernel q S y τ ≤ C / (1 - δ) := by
    intro y h
    rw [le_div_iff₀ hδ', hC, le_div_iff₀ h2,
      show schedKernel q S y τ * (1 - δ) * 2 ^ n = (1 - δ) * (2 ^ n * schedKernel q S y τ) by ring,
      voter_identity hq, ← avgDir_const_mul]
    refine avgDir_mono fun D hD => ?_
    rw [← Zeq_parity _ D h τ]
    exact le_Zeq hn hq (hF D hD) y τ
  have h4 : C ≤ sectorWeight q τ := le_sectorWeight hq S τ hup
  have h5 : sectorWeight q τ ≤ C / (1 - δ) := sectorWeight_le hq S τ hlo
  have hu := hup σ hστ
  have hl := hlo σ hστ
  rw [le_div_iff₀ hδ'] at h5 hl
  constructor
  · rw [le_div_iff₀ hs]
    linarith
  · rw [div_le_div_iff₀ hs hδ']
    linarith

theorem mainTheorem : MainTheorem := by
  intro n q S K hn hq hK hw hδ σ τ hστ
  refine ratio_of_Fval hn hq hδ (fun D hD => ?_) σ τ hστ
  have := Fval_bot_le (V := Fin n) (theta_pos hq).le (theta_lt_one hq).le
    (by simpa using hn) hK (hasWindowsRec_of_hasDisjointWindows hw hD) (oriented_ne hD)
  simpa [delta] using this

private theorem windows_le {S : List (Gate n)} {K : ℕ} (h : HasDisjointWindows S K) :
    K ≤ S.length := by
  obtain ⟨w, hw, hd⟩ := h
  have hlt : ∀ k, (w k).1 < S.length := fun k => lt_of_le_of_lt (hw k).1 (hw k).2.1
  let f : Fin K → Fin S.length := fun k => ⟨(w k).1, hlt k⟩
  have hf : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have he : (w k).1 = (w l).1 := congrArg Fin.val hkl
    exact Finset.disjoint_left.mp (hd k l hne) (mem_Icc.2 ⟨le_rfl, (hw k).1⟩)
      (mem_Icc.2 ⟨he.ge, he.le.trans (hw l).1⟩)
  simpa using Fintype.card_le_of_injective f hf

private theorem windowNumber_mem (S : List (Gate n)) :
    HasDisjointWindows S (windowNumber S) :=
  Nat.sSup_mem (s := {K | HasDisjointWindows S K})
    ⟨0, ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩⟩
    ⟨S.length, fun _ hK => windows_le hK⟩

theorem relErrorBound : RelErrorBound := by
  intro n q S hn hq hK hδ
  have hmain := mainTheorem n q S _ hn hq hK (windowNumber_mem S) hδ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 ≤ delta n q (windowNumber S) :=
    mul_nonneg (by linarith) (pow_nonneg (theta_pos hq).le _)
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = delta n q (windowNumber S) := ⟨_, rfl⟩
  rw [← hδdef] at hmain hδ hδ0 ⊢
  unfold relError
  have : Nonempty {p : Config n × Config n // parity p.1 = parity p.2} :=
    ⟨⟨(fun _ => true, fun _ => true), rfl⟩⟩
  refine ciSup_le fun p => ?_
  obtain ⟨h1, h2⟩ := hmain p.1.1 p.1.2 p.2
  have hd : 0 < 1 - δ := by linarith
  have e : 1 / (1 - δ) - 1 = δ / (1 - δ) := by
    field_simp
    ring
  have h3 : δ ≤ δ / (1 - δ) := by
    rw [le_div_iff₀ hd]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

theorem depthCorollary : DepthCorollary := by
  intro n q ε S hn hq hε hε1 hK
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hθ0 := theta_pos hq
  have hθ1 := theta_lt_one hq
  have hL : Real.log ((q + 1) ^ 2 / (4 * q)) = -Real.log (theta q) := by
    rw [theta, ← Real.log_inv, inv_div]
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log ((q + 1) ^ 2 / (4 * q)) := ⟨_, rfl⟩
  rw [← hLdef] at hK hL
  have hLpos : 0 < L := by
    rw [hL]
    linarith [Real.log_neg hθ0 hθ1]
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  obtain ⟨K, hKdef⟩ : ∃ K, K = windowNumber S := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hKL : 2 * (Real.log n + Real.log (1 / ε)) ≤ K * L := by
    have := mul_le_mul_of_nonneg_right hK hLpos.le
    have e : 2 / L * (Real.log n + Real.log (1 / ε)) * L =
        2 * (Real.log n + Real.log (1 / ε)) := by
      field_simp
    rwa [e] at this
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hKL
      simp only [Nat.cast_zero, zero_mul] at hKL
      linarith
    · exact h
  have hθK : theta q ^ K ≤ ε / (2 * n) := by
    apply (Real.log_le_log_iff (pow_pos hθ0 K) (by positivity)).mp
    rw [Real.log_pow, Real.log_div hε.ne' (by positivity), Real.log_mul (by norm_num) hnpos.ne']
    have h1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hc : (K : ℝ) * Real.log (theta q) = -(K * L) := by
      rw [hL]
      ring
    rw [hc]
    rw [h1] at hKL hA
    linarith
  have hθKpos : 0 ≤ theta q ^ K := (pow_pos hθ0 K).le
  have hδ0 : 0 ≤ delta n q K := mul_nonneg (by linarith) hθKpos
  have hδle : delta n q K ≤ ε / 2 := by
    have h1 : delta n q K ≤ n * theta q ^ K :=
      mul_le_mul_of_nonneg_right (by linarith) hθKpos
    have h2 := mul_le_mul_of_nonneg_left hθK hnpos.le
    have e : (n : ℝ) * (ε / (2 * n)) = ε / 2 := by
      field_simp
    linarith
  have hb := relErrorBound n q S hn hq (by rw [← hKdef]; exact hK1)
    (by rw [← hKdef]; linarith)
  rw [← hKdef] at hb
  refine hb.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1 / 2 - delta n q K)]

end BlockEquilibration
