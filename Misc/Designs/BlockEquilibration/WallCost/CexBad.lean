import Misc.Designs.BlockEquilibration.WallCost.CexBadPhases

/-!
# Proposition 8(b): the bad order

`cexBadOrder : CexBadOrder`: `cexDirs` orients `cexList`, and
`fixValue θ (cexDirs M r Q) ⊥ = (1 - ρ_r)^M` (Note 9(b), "Genealogy").

Proof. `busy(X) busy(Y)` act deterministically (`cb_fixValue_busy`, `cb_busyXY`); the rest of the process is
percolation on its genealogy (`cb_fixValue_eq_perc`), whose edges are, up to self-loops, order and orientation, the
bundles of the `M` chains `x_0 – u_{c,1} – ⋯ – u_{c,r} – y_0` with multiplicities `r + 1, r, …, 1`
(`cb_phases`, `cb_edges`); the final labels are `x_0` and `y_0`, so `c_A - 1` is the indicator that `x_0` and `y_0`
are disconnected (`cb_numClasses_two`), whose expectation is `(1 - ρ_r)^M` (`cb_perc_chains`).
-/

open Finset

noncomputable section

namespace BlockEquilibration

theorem cb_perm_interleave {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap f ++ l.flatMap g).Perm (l.flatMap fun a => f a ++ g a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (f a) ?_
    exact (List.perm_append_comm_assoc _ _ _).trans (ih.append_left _)

/-- The bundle indices of one chain, in the order of `P_M`, are a permutation of `0^{r+1} 1^r ⋯ r^1`. -/
theorem cb_idx_perm {r : ℕ} (hr : 1 ≤ r) :
    (List.range (r + 1) ++ ((List.range (r - 1)).reverse.map (· + 1)).flatMap
        (fun s => List.replicate (r - s) s) ++ List.replicate r 0).Perm
      ((List.range (r + 1)).flatMap fun k => List.replicate (r + 1 - k) k) := by
  set h : ℕ → List ℕ := fun k => List.replicate (r - (k + 1)) (k + 1) with hh
  have hT : ((List.range (r + 1)).flatMap fun k => List.replicate (r + 1 - k) k) =
      (List.range (r + 1)).flatMap fun k => [k] ++ List.replicate (r - k) k := by
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [show r + 1 - k = (r - k) + 1 by omega, List.replicate_succ]
    rfl
  have h2 : ((List.range (r + 1)).flatMap fun k => List.replicate (r - k) k) =
      List.replicate r 0 ++ (List.range (r - 1)).flatMap h := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.sub_zero]
    congr 1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp [hh]
  have h3 : (((List.range (r - 1)).reverse.map (· + 1)).flatMap fun s => List.replicate (r - s) s).Perm
      ((List.range (r - 1)).flatMap h) := by
    rw [List.flatMap_map]
    exact (List.reverse_perm _).flatMap_right _
  rw [hT]
  refine List.Perm.trans ?_ (cb_perm_interleave _ (fun k => [k]) (fun k => List.replicate (r - k) k))
  rw [List.flatMap_singleton', h2, List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact (h3.append_right _).trans List.perm_append_comm

theorem cb_perc_map_swap {V : Type*} (th : ℝ) (L : List (V × V)) (s : Setoid V) (F : Setoid V → ℝ) :
    cb_perc th (L.map Prod.swap) s F = cb_perc th L s F :=
  cb_perc_map th Prod.swap (fun _ _ => cb_pairS_comm _ _) s F

variable {M r : ℕ}

/-- The genealogy edges, reordered and reoriented, are the chain bundles. -/
theorem cb_edges (hr : 1 ≤ r) (th : ℝ) (s : Setoid ℕ) (F : Setoid ℕ → ℝ) :
    cb_perc th
        (((cexCs M).flatMap fun c => (List.range (r + 1)).map fun i => (cb_v M r c i, cb_v M r c (i + 1))) ++
        ((cexCs M).flatMap fun c => ((List.range (r - 1)).reverse.map (· + 1)).flatMap
          (fun s => List.replicate (r - s) (cb_v M r c (s + 1), cb_v M r c s))) ++
        ((cexCs M).map (fun c => (cb_v M r c 1, 0)) ++
          (cexCs M).flatMap fun c => (List.range (r - 1)).map fun _ => (cb_v M r c 1, 0))) s F =
      cb_perc th ((cexCs M).flatMap fun c => cb_bundles (cb_v M r c) (fun k => r + 1 - k) 0 (r + 1)) s F := by
  set ed : ℕ → ℕ → ℕ × ℕ := fun c k => (cb_v M r c k, cb_v M r c (k + 1)) with hed
  set Z : List ℕ := ((List.range (r - 1)).reverse.map (· + 1)).flatMap (fun s => List.replicate (r - s) s)
  have hA : ((cexCs M).flatMap fun c => (List.range (r + 1)).map fun i => (cb_v M r c i, cb_v M r c (i + 1))) =
      (cexCs M).flatMap fun c => (List.range (r + 1)).map (ed c) := rfl
  have hB : ((cexCs M).flatMap fun c => ((List.range (r - 1)).reverse.map (· + 1)).flatMap
      (fun s => List.replicate (r - s) (cb_v M r c (s + 1), cb_v M r c s))) =
      ((cexCs M).flatMap fun c => Z.map (ed c)).map Prod.swap := by
    simp only [Z, List.map_flatMap, List.map_replicate, hed, Prod.swap_prod_mk]
  have hC : ((cexCs M).map (fun c => (cb_v M r c 1, 0)) ++
      (cexCs M).flatMap fun c => (List.range (r - 1)).map fun _ => (cb_v M r c 1, 0)).Perm
      (((cexCs M).flatMap fun c => (List.replicate r 0).map (ed c)).map Prod.swap) := by
    rw [← List.flatMap_pure_eq_map]
    refine (cb_perm_interleave _ _ _).trans (List.Perm.of_eq ?_)
    rw [List.map_flatMap]
    refine List.flatMap_congr fun c _ => ?_
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp [hed, cb_v_zero, List.map_const', List.replicate_succ]
  have hT : ((cexCs M).flatMap fun c => cb_bundles (cb_v M r c) (fun k => r + 1 - k) 0 (r + 1)) =
      (cexCs M).flatMap fun c =>
        ((List.range (r + 1)).flatMap fun k => List.replicate (r + 1 - k) k).map (ed c) := by
    refine List.flatMap_congr fun c _ => ?_
    simp only [cb_bundles, List.map_flatMap, List.map_replicate, ← List.range_eq_range', hed]
  rw [hA, hB, cb_perc_perm th ((hC.append_left _)) s F, cb_perc_append, cb_perc_append]
  simp only [cb_perc_map_swap]
  rw [← cb_perc_append, ← cb_perc_append, hT]
  refine cb_perc_perm th ?_ s F
  refine ((cb_perm_interleave _ _ _).append_right _).trans ((cb_perm_interleave _ _ _).trans ?_)
  refine List.Perm.flatMap_left _ fun c _ => ?_
  rw [← List.map_append, ← List.map_append]
  exact (cb_idx_perm hr).map _

theorem cb_rho (th : ℝ) (r : ℕ) :
    ∏ k ∈ range (r + 1), (1 - th ^ (r + 1 - k)) = ∏ m ∈ Icc 1 (r + 1), (1 - th ^ m) := by
  have h1 : ∏ k ∈ range (r + 1), (1 - th ^ (r + 1 - k)) = ∏ k ∈ range (r + 1), (1 - th ^ (k + 1)) := by
    rw [← Finset.prod_range_reflect (fun k => 1 - th ^ (k + 1)) (r + 1)]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 2
    omega
  have h2 : ∀ N, ∏ k ∈ range N, (1 - th ^ (k + 1)) = ∏ m ∈ Icc 1 N, (1 - th ^ m) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega)]
  rw [h1, h2]

theorem cb_bot_fin (n : ℕ) : (⊥ : Setoid (Fin n)) = (⊥ : Setoid ℕ).comap (id ∘ Fin.val) := by
  refine le_antisymm bot_le ?_
  intro x y h
  have h' : (⊥ : Setoid ℕ) x.val y.val := h
  rw [Setoid.bot_def] at h' ⊢
  exact Fin.ext h'

/-- **Proposition 8(b)**. -/
theorem cexBadOrder : CexBadOrder := by
  intro M r Q q hM hr hQ _
  refine ⟨cb_orient _ _, ?_⟩
  set n := cexSites M r with hn
  set th := theta q
  set B := busyPairs Q (cexXs M) 0 ++ busyPairs Q (cexYs M) (cexY M 0)
  set R := cb_R M r Q
  have hvalid := cb_valid hM hr Q
  rw [cb_cexPairs] at hvalid
  have hvB : ∀ p ∈ B, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => hvalid p (List.mem_append_left _ hp)
  have hvR : ∀ p ∈ R, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => hvalid p (List.mem_append_right _ hp)
  have hXY := cb_busyXY (M := M) Q hQ
  have hOK : cb_busyOK (pairDirs n B) (id ∘ Fin.val) :=
    cb_busyOK_comp Fin.val_injective (by rw [cb_pairDirs_map hvB]; exact hXY.2)
  have hlabB : cb_lab (pairDirs n B) (id ∘ Fin.val) = cb_l0 M ∘ Fin.val := by
    rw [cb_lab_comp Fin.val_injective, cb_pairDirs_map hvB, hXY.1]
  rw [cexDirs, cb_cexPairs, cb_pairDirs_append, cb_bot_fin, cb_fixValue_busy _ _ _ _ hOK, hlabB,
    cb_fixValue_eq_perc, cb_gen_comp Fin.val_injective, cb_lab_comp Fin.val_injective, cb_pairDirs_map hvR]
  obtain ⟨⟨L, hgen, hL⟩, hfin, h0, h1⟩ := cb_phases hM hr Q hQ
  have hn1 : M + 1 < n := by
    rw [hn, cexSites]; have : (r + 2) * M = r * M + 2 * M := by ring
    omega
  have hF : (fun s' : Setoid ℕ =>
      (numClasses (s'.comap (cb_lab R (cb_l0 M) ∘ (Fin.val : Fin n → ℕ))) : ℝ) - 1) =
      cb_sep 0 (M + 1) := by
    funext s'
    exact cb_numClasses_two (L := cb_lab R (cb_l0 M) ∘ (Fin.val : Fin n → ℕ)) (fun x => hfin x.1 x.2)
      (xa := ⟨0, by omega⟩) (xb := ⟨M + 1, hn1⟩) h0 h1 s'
  have hloop : (fun s' => cb_perc th L s' (cb_sep 0 (M + 1))) = cb_sep 0 (M + 1) :=
    funext fun s' => cb_perc_loops th s' (fun e he => by rw [hL e he]) _
  rw [hF, hgen, cb_perc_append, hloop]
  rw [cb_edges hr]
  rw [cb_perc_chains th r (fun c => cb_v M r c) (fun k => r + 1 - k) (cexCs M) (cb_Cs_nodup M)
    (fun c _ => cb_v_zero c) (fun c _ => cb_v_last c)
    (fun c hc i hi hir c' hc' k hk he => cb_v_inj (cb_mem_Cs.1 hc).1 (cb_mem_Cs.1 hc').1 hi hir hk he)
    ⊥ (fun c _ i _ _ => cb_single_bot _)]
  have hsep : cb_sep 0 (M + 1) (⊥ : Setoid ℕ) = 1 := by
    simp only [cb_sep, Setoid.bot_def]
    simp
  rw [hsep, mul_one, cb_rho]
  simp [cexCs, rhoCex, th]

end BlockEquilibration
