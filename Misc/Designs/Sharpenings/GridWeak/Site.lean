import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.GridWeak.Local
import Misc.Designs.Sharpenings.GridWeak.Shells

/-!
# The flip of one grid edge

`near_site`: for a grid edge `d = {x, y}` the normalized values at a label and at the label with `d` flipped differ by
at most the fraction `9 θ + 3^(-m)` of their sum. Around `x` there are `m` disjoint shells. If the core of one of them gets
into one part, the inside of the shell decouples from the outside and `local_bound` applies (`near_good`); each shell
fails with weight at most `1/3` (`near_shells`).
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

/-! ## Lists of layers -/

private theorem app_append (q : ℝ) (A B : List (Edge n)) (h : Config n → ℝ) :
    app q (A ++ B) h = app q B (app q A h) := by
  simp only [app, List.map_append, List.reverse_append, schedKernel, List.prod_append, Matrix.mulVec_mulVec]

private theorem near_congr {q lam : ℝ} {ς : Config n} {d : Gate n} {R R' : List (Edge n)} {X : SLab n}
    (h : ∀ f, app q R f = app q R' f) (hR : Near q ς d lam R X) : Near q ς d lam R' X := by
  have hv : ∀ Z, val q ς R Z = val q ς R' Z := fun Z => congrFun (h Z.g) ς
  unfold Near at hR ⊢
  simpa only [hv] using hR

private theorem near_mono {q lam lam' : ℝ} (hq : 1 < q) {ς : Config n} {d : Gate n} {R : List (Edge n)} {X : SLab n}
    (hl : lam ≤ lam') (h : Near q ς d lam R X) : Near q ς d lam' R X := by
  have h1 := (abs_nonneg _).trans (near_one hq ς d R X)
  rw [one_mul] at h1
  exact h.trans (mul_le_mul_of_nonneg_right hl h1)

private theorem flatMap_blocks {α : Type} (f : ℕ → List α) (k a w : ℕ) :
    ((List.range' a w).flatMap fun j => (List.range' (k * j) k).flatMap f) =
      (List.range' (k * a) (k * w)).flatMap f := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range'_1_concat, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ, ← List.range'_append_1,
      List.flatMap_append, Nat.mul_add]

private theorem slab_append (σ : ℕ → Fin D × Fin 2) (a s s' : ℕ) :
    slab L D σ a (s + s') = slab L D σ a s ++ slab L D σ (a + s) s' := by
  unfold slab
  rw [← List.range'_append_1, List.flatMap_append]

/-! ## The shells -/

/-- The shell between the radii `a` and `c` that is left after `t` layers. -/
private def shell (x : Fin (L ^ D)) (a c t : ℕ) : Finset (Fin (L ^ D)) := box x (c - t) \ box x (a + t)

private theorem shell_anti (x : Fin (L ^ D)) (a c : ℕ) {t t' : ℕ} (h : t ≤ t') : shell x a c t' ⊆ shell x a c t :=
  sdiff_subset_sdiff (box_mono x (by omega)) (box_mono x (by omega))

private theorem mem_shell_of_adj {x u v : Fin (L ^ D)} {a c t : ℕ} (ht : t + 1 ≤ c) (h : gridDAdj L D u v)
    (hu : u ∈ shell x a c (t + 1)) : v ∈ shell x a c t := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
  refine mem_sdiff.2 ⟨?_, fun hv => h2 (mem_box_of_adj (GridD.gridDAdj_symm h) hv)⟩
  have h3 := mem_box_of_adj h h1
  rwa [show c - (t + 1) + 1 = c - t by omega] at h3

/-- A gate that is not inside the shell is on one side of it. -/
private theorem sides_of_adj {x u v : Fin (L ^ D)} {a c t s : ℕ} (hts : t + 1 ≤ s) (hsc : s ≤ c)
    (h : gridDAdj L D u v) (hn : ¬(u ∈ shell x a c t ∧ v ∈ shell x a c t)) :
    (u ∈ box x (a + s) ∧ v ∈ box x (a + s)) ∨ (u ∈ univ \ box x (c - s) ∧ v ∈ univ \ box x (c - s)) := by
  have h' := GridD.gridDAdj_symm h
  have in1 : ∀ {u v}, gridDAdj L D u v → u ∈ box x (a + t) → u ∈ box x (a + s) ∧ v ∈ box x (a + s) := fun h hu =>
    ⟨box_mono x (by omega) hu, box_mono x (by omega) (mem_box_of_adj h hu)⟩
  have out1 : ∀ {u v}, gridDAdj L D u v → u ∉ box x (c - t) →
      u ∈ univ \ box x (c - s) ∧ v ∈ univ \ box x (c - s) := fun h hu => by
    refine ⟨mem_sdiff.2 ⟨mem_univ _, fun h1 => hu (box_mono x (by omega) h1)⟩, mem_sdiff.2 ⟨mem_univ _, fun h1 => ?_⟩⟩
    exact hu (box_mono x (by omega) (mem_box_of_adj (GridD.gridDAdj_symm h) h1))
  by_cases h1 : u ∈ box x (a + t)
  · exact Or.inl (in1 h h1)
  by_cases h2 : v ∈ box x (a + t)
  · exact Or.inl (in1 h' h2).symm
  by_cases h3 : u ∈ box x (c - t)
  · by_cases h4 : v ∈ box x (c - t)
    · exact absurd ⟨mem_sdiff.2 ⟨h3, h1⟩, mem_sdiff.2 ⟨h4, h2⟩⟩ hn
    · exact Or.inr (out1 h' h4).symm
  · exact Or.inr (out1 h h3)

/-- After a shell whose core is in one part the flip changes little. -/
private theorem near_good {q B : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) {w₁ w₂ P T₀ r : ℕ} (hT : T₀ = 2 * D * (w₁ + w₂ + (P + 1)))
    (hB : 2 * (r : ℝ) + 3 ≤ B) (hBL : B ≤ L) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1)
    {x y : Fin (L ^ D)} (hxy : gridDAdj L D x y) {θ : ℝ}
    (hθ : eta q ^ (if (cuts x r).card = D then D * P else 4 * (D - (cuts x r).card) * P) ≤ θ) (hθ' : θ ≤ 1 / 6)
    {a c : ℕ} (ha : 1 ≤ a) (hac : c = a + (2 * T₀ + 2)) (hcr : c + T₀ ≤ r) {R₁ : List (Edge (L ^ D))}
    (h₁ : ∀ e ∈ R₁, (e.1.1 ∈ box x (a + 2 * D * w₁) ∧ e.1.2 ∈ box x (a + 2 * D * w₁)) ∨
      (e.1.1 ∈ univ \ box x (c - 2 * D * w₁) ∧ e.1.2 ∈ univ \ box x (c - 2 * D * w₁)))
    {X : SLab (L ^ D)} (hX : Single ⟨x, y, GridD.gridDAdj_ne hxy⟩ X)
    (hl : ∀ u ∈ shell x a c (2 * D * w₁), ∀ v ∈ shell x a c (2 * D * w₁), X.l u = X.l v) (ς : Config (L ^ D)) :
    Near q ς ⟨x, y, GridD.gridDAdj_ne hxy⟩ (2 * (3 * θ))
      (R₁ ++ slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1)))) X := by
  have hq1 : 1 < q := by linarith
  have hT' : T₀ = 2 * D * w₁ + 2 * D * w₂ + 2 * D * (P + 1) := by rw [hT]; ring
  have hrL : 2 * r + 3 ≤ L := by exact_mod_cast hB.trans hBL
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + 2 * D * (P + 1) := ⟨r - 2 * D * (P + 1), by omega⟩
  set I := box x (a + 2 * D * w₁) with hI
  have hxI : x ∈ box x 0 := mem_filter.2 ⟨mem_univ _, fun i => ⟨le_rfl, le_rfl⟩⟩
  have hsub : I ⊆ box x (c - 2 * D * w₁) := box_mono x (by omega)
  -- the layers after the shell
  set Bs := (List.range' w₁ w₂).map (GridDBrick.period L D σ) with hBs
  have hflat : Bs.flatten = slab L D σ (2 * D * w₁) (2 * D * w₂) := by
    rw [hBs, ← List.flatMap_def]
    exact flatMap_blocks _ (2 * D) w₁ w₂
  have htail : slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1))) =
      Bs.flatten ++ slab L D σ (2 * D * (w₁ + w₂)) (2 * D * (P + 1)) := by
    rw [hflat, Nat.mul_add, slab_append, ← Nat.mul_add]
  have hcone : cone I Bs.flatten ⊆ box x ρ := by
    rw [hflat]
    exact (cone_box x _ _ _).trans (box_mono x (by omega))
  obtain ⟨x₀, hx₀⟩ := exists_notMem_box (by omega) x (ρ := ρ) (by omega)
  refine near_of_shell hq1 (by linarith) (I := I) (S := shell x a c (2 * D * w₁)) (O := univ \ box x (c - 2 * D * w₁))
    ?_ disjoint_sdiff ?_ ?_ ?_ (box_mono x (Nat.zero_le _) hxI)
    (box_mono x (by omega) (mem_box_of_adj hxy hxI)) h₁ ?_ ?_ hX hl ς
  · ext u
    simp only [shell, mem_union, mem_sdiff, mem_univ, true_and, iff_true]
    tauto
  · exact disjoint_left.2 fun u hu hu' => (mem_sdiff.1 hu').2 (hsub hu)
  · exact disjoint_left.2 fun u hu hu' => (mem_sdiff.1 hu').2 (mem_sdiff.1 hu).1
  · exact (shell_connected hD (z := x) (by omega) (by omega) (fun _ => ()) fun _ _ _ _ _ => rfl).1
  · have hO := cone_compl_box (σ := σ) x (c - T₀) (2 * D * w₁) (2 * D * (w₂ + (P + 1)))
    rw [show c - T₀ + 2 * D * (w₂ + (P + 1)) = c - 2 * D * w₁ by rw [Nat.mul_add]; omega] at hO
    refine (hO.mono_right ?_).symm
    exact (cone_box x _ _ _).trans (box_mono x (by rw [Nat.mul_add]; omega))
  · intro h h0 hh ς'
    rw [htail]
    refine local_bound hq ⟨x, box_mono x (Nat.zero_le _) hxI⟩ (fun A hA => ?_) (fun h => hx₀ (hcone h))
      (fun A hA hAb => ?_) ?_ h0 hh ς'
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
      exact GridD.isWindow_of_gridD (by omega) (GridDBrick.isGridDWindow_period hσ k)
    · exact (wt_grid_le (eta_nonneg hq1) (eta_le_one hq1) hD hσ hpair x (by omega) hA (hAb.trans hcone)).trans hθ
    · have hc : (I.card : ℝ) + 1 ≤ B ^ D := by
        have h1 := (card_box_le x (a + 2 * D * w₁)).trans_lt
          (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega : D ≠ 0))
        have h2 : (I.card : ℝ) + 1 ≤ ((2 * (a + 2 * D * w₁) + 1 + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast h1
        have h3 : 2 * (a + 2 * D * w₁) + 1 + 1 ≤ 2 * (ρ + 2 * D * (P + 1)) + 3 := by omega
        refine h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ hB) D)
        exact_mod_cast h3
      have hp : 0 ≤ (1 - pPrime q / 2) ^ w₂ := pow_nonneg (by linarith [pPrime_le_one hq1]) _
      rw [show Bs.length = w₂ by simp [hBs]]
      refine le_trans ?_ hw₂
      exact mul_le_mul_of_nonneg_right (by linarith) hp

/-- The induction over the shells; `G` is what is left of the first layers. -/
private theorem near_shells {q B : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) {w₁ w₂ P T₀ r : ℕ} (hT : T₀ = 2 * D * (w₁ + w₂ + (P + 1)))
    (hB : 2 * (r : ℝ) + 3 ≤ B) (hBL : B ≤ L) (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3)
    (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) {x y : Fin (L ^ D)} (hxy : gridDAdj L D x y) {θ : ℝ}
    (hθ : eta q ^ (if (cuts x r).card = D then D * P else 4 * (D - (cuts x r).card) * P) ≤ θ) (hθ' : θ ≤ 1 / 6)
    (i : ℕ) : ∀ (a : ℕ) (G : ℕ → List (Edge (L ^ D))), (∀ t, (G t).Sublist (brickLayer L D (σ t).1 (σ t).2)) →
      (∀ t, ∀ e ∈ brickLayer L D (σ t).1 (σ t).2, e.1.1 ∉ box x a → e ∈ G t) → 1 ≤ a →
      a + i * (2 * T₀ + 2) + T₀ ≤ r → ∀ (ς : Config (L ^ D)) (X : SLab (L ^ D)),
      Single ⟨x, y, GridD.gridDAdj_ne hxy⟩ X →
      Near q ς ⟨x, y, GridD.gridDAdj_ne hxy⟩ (9 * θ + (1 / 3) ^ i)
        ((List.range (2 * D * w₁)).flatMap G ++ slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1)))) X := by
  have hq1 : 1 < q := by linarith
  have hθ0 : 0 ≤ θ := (pow_nonneg (eta_nonneg hq1) _).trans hθ
  have hT' : T₀ = 2 * D * w₁ + 2 * D * w₂ + 2 * D * (P + 1) := by rw [hT]; ring
  have hrL : 2 * r + 3 ≤ L := by exact_mod_cast hB.trans hBL
  induction i with
  | zero => exact fun a G _ _ _ _ ς X _ => near_mono hq1 (by rw [pow_zero]; linarith) (near_one hq1 ς _ _ X)
  | succ i ih =>
    intro a G hG hGa ha har ς X hX
    obtain ⟨c, hac⟩ : ∃ c, c = a + (2 * T₀ + 2) := ⟨_, rfl⟩
    rw [Nat.succ_mul] at har
    have hadj : ∀ {t e}, e ∈ G t → gridDAdj L D e.1.1 e.1.2 := fun he =>
      GridDBrick.gridDAdj_of_mem_brickLayer ((hG _).subset he)
    set p : ℕ → Edge (L ^ D) → Bool := fun t e => decide (e.1.1 ∈ shell x a c t ∧ e.1.2 ∈ shell x a c t) with hp
    set C : ℕ → List (Edge (L ^ D)) := fun t => (G t).filter (p t) with hC
    set E : ℕ → List (Edge (L ^ D)) := fun t => (G t).filter fun e => !p t e with hE
    have memC : ∀ {t e}, e ∈ C t ↔ e ∈ G t ∧ e.1.1 ∈ shell x a c t ∧ e.1.2 ∈ shell x a c t := by simp [hC, hp]
    have memE : ∀ {t e}, e ∈ E t ↔ e ∈ G t ∧ ¬(e.1.1 ∈ shell x a c t ∧ e.1.2 ∈ shell x a c t) := by
      simp only [hE, hp, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, implies_true]
    have hcw : 2 * D * w₁ ≤ c := by omega
    -- the gates inside the shell first
    have hsplit : ∀ f, app q ((List.range (2 * D * w₁)).flatMap C ++ (List.range (2 * D * w₁)).flatMap E) f =
        app q ((List.range (2 * D * w₁)).flatMap G) f := fun f => by
      refine (app_split hq1 G C E _ (fun t _ => (GridDBrick.brickLayer_pairwise _ _).sublist (hG t))
        (fun t _ => (List.filter_append_perm (p t) (G t)).symm) (fun t' ht' t htt d hd e he => ?_) f).symm
      have key : ∀ {u v}, gridDAdj L D u v → u ∈ shell x a c t' → u ∈ shell x a c t ∧ v ∈ shell x a c t :=
        fun h hu => ⟨shell_anti x a c htt.le hu, mem_shell_of_adj (by omega) h (shell_anti x a c htt hu)⟩
      obtain ⟨hd1, hd2⟩ := memE.1 hd
      obtain ⟨-, he1, he2⟩ := memC.1 he
      have h1 : d.1.1 ∉ shell x a c t' := fun h => hd2 (key (hadj hd1) h)
      have h2 : d.1.2 ∉ shell x a c t' := fun h => hd2 (key (GridD.gridDAdj_symm (hadj hd1)) h).symm
      exact ⟨fun h => h1 (h ▸ he1), fun h => h1 (h ▸ he2), fun h => h2 (h ▸ he1), fun h => h2 (h ▸ he2)⟩
    have hblocks : (List.range (2 * D * w₁)).flatMap C =
        (List.range w₁).flatMap fun j => (List.range' (2 * D * j) (2 * D)).flatMap C := by
      rw [List.range_eq_range', List.range_eq_range', flatMap_blocks C (2 * D) 0 w₁, Nat.mul_zero]
    refine near_congr (R := (List.range w₁).flatMap (fun j => (List.range' (2 * D * j) (2 * D)).flatMap C) ++
      ((List.range (2 * D * w₁)).flatMap E ++ slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1))))) (fun f => ?_) ?_
    · rw [← hblocks, ← List.append_assoc, app_append, hsplit, ← app_append]
    have memW : ∀ {j e}, e ∈ (List.range' (2 * D * j) (2 * D)).flatMap C ↔
        ∃ t, (2 * D * j ≤ t ∧ t < 2 * D * j + 2 * D) ∧ e ∈ C t := by simp [List.mem_range'_1]
    have hstep := near_step (q := q) (κ := 2 * (3 * θ)) (lam := 9 * θ + (1 / 3) ^ i) (p := 1 / 3) hq1 (by linarith)
      (by positivity) (d := ⟨x, y, GridD.gridDAdj_ne hxy⟩) (fun j => shell x a c (2 * D * j))
      (fun j => (List.range' (2 * D * j) (2 * D)).flatMap C) w₁
      (shell_connected hD (z := x) (by omega) (by omega) (fun _ => ()) fun _ _ _ _ _ => rfl).1
      (fun j _ => shell_anti x a c (Nat.mul_le_mul_left _ (Nat.le_succ j)))
      (fun j _ e he => ?_) (fun j hj f hf => ?_) ?_ ?_ ?_
      (R := (List.range (2 * D * w₁)).flatMap E ++ slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1)))) (σ := ς)
      (fun Y hY => ?_) (fun Y hY hl => ?_) hX
    · refine near_mono hq1 (le_of_eq ?_) hstep
      rw [pow_succ]
      ring
    · obtain ⟨t, ht, het⟩ := memW.1 he
      obtain ⟨-, h1, h2⟩ := memC.1 het
      exact ⟨shell_anti x a c ht.1 h1, shell_anti x a c ht.1 h2⟩
    · -- a period connects the next shell
      have hjw : 2 * D * (j + 1) ≤ 2 * D * w₁ := Nat.mul_le_mul_left _ hj
      refine (shell_connected hD (z := x) (by omega) (by omega) f fun u hu v hv huv => ?_).2
      obtain ⟨e, he, hes⟩ := (GridDBrick.isGridDWindow_period hσ j).2 u v huv
      obtain ⟨t, ht, het⟩ := List.mem_flatMap.1 he
      rw [List.mem_range'_1] at ht
      have hsh : shell x a c (2 * D * (j + 1)) ⊆ shell x a c t := shell_anti x a c (by rw [Nat.mul_succ]; omega)
      have hends : (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := by
        simpa [edgeSym, Prod.ext_iff] using hes
      have hin : e.1.1 ∈ shell x a c t ∧ e.1.2 ∈ shell x a c t := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact ⟨hsh hu, hsh hv⟩
        · exact ⟨hsh hv, hsh hu⟩
      have heG : e ∈ G t := hGa t e het fun h => (mem_sdiff.1 hin.1).2 (box_mono x (by omega) h)
      have hfe := hf e (memW.2 ⟨t, ht, memC.2 ⟨heG, hin⟩⟩)
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hfe]
      · rw [← h1, ← h2, hfe]
    · have hxI : x ∈ box x 0 := mem_filter.2 ⟨mem_univ _, fun i => ⟨le_rfl, le_rfl⟩⟩
      exact fun h => (mem_sdiff.1 h).2 (box_mono x (by omega) hxI)
    · have hxI : x ∈ box x 0 := mem_filter.2 ⟨mem_univ _, fun i => ⟨le_rfl, le_rfl⟩⟩
      exact fun h => (mem_sdiff.1 h).2 (box_mono x (by omega) (mem_box_of_adj hxy hxI))
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [pPrime_le_one hq1]) _)) hw₁
      have h1 := (card_le_card (sdiff_subset (s := box x (c - 2 * D * 0)) (t := box x (a + 2 * D * 0)))).trans
        (card_box_le x _)
      have h2 : ((shell x a c (2 * D * 0)).card : ℝ) ≤ ((2 * (c - 2 * D * 0) + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast h1
      refine h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ hB) D)
      exact_mod_cast (by omega : 2 * (c - 2 * D * 0) + 1 ≤ 2 * r + 3)
    · refine ih c E (fun t => List.filter_sublist.trans (hG t)) (fun t e he hec => memE.2 ⟨?_, fun h => ?_⟩)
        (by omega) (by omega) ς Y hY
      · exact hGa t e he fun h => hec (box_mono x (by omega) h)
      · exact hec (box_mono x (by omega) (mem_sdiff.1 h.1).1)
    · refine near_good hq hD hσ hpair hT hB hBL hw₂ hxy hθ hθ' ha hac (by omega) (fun e he => ?_) hY hl ς
      obtain ⟨t, ht, het⟩ := List.mem_flatMap.1 he
      obtain ⟨h1, h2⟩ := memE.1 het
      exact sides_of_adj (List.mem_range.1 ht) hcw (hadj h1) h2

/-- The bound for the flip of a grid edge. -/
theorem near_site {q B : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) {w₁ w₂ P m T₀ : ℕ} (hT : T₀ = 2 * D * (w₁ + w₂ + (P + 1)))
    (hB : 2 * (rad m T₀ : ℝ) + 3 ≤ B) (hBL : B ≤ L) (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3)
    (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) {x y : Fin (L ^ D)} (hxy : gridDAdj L D x y) {θ : ℝ}
    (hθ : eta q ^ (if (cuts x (rad m T₀)).card = D then D * P else 4 * (D - (cuts x (rad m T₀)).card) * P) ≤ θ)
    (hθ' : θ ≤ 1 / 6) (τ ς : Config (L ^ D)) :
    Near q ς ⟨x, y, GridD.gridDAdj_ne hxy⟩ (9 * θ + (1 / 3) ^ m) (slab L D σ 0 T₀) (SLab.init τ) := by
  have h := near_shells hq hD hσ hpair hT hB hBL hw₁ hw₂ hxy hθ hθ' m 1
    (fun t => brickLayer L D (σ t).1 (σ t).2) (fun _ => List.Sublist.refl _) (fun _ _ he _ => he) le_rfl le_rfl ς
    (SLab.init τ) ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  have e : slab L D σ 0 T₀ = (List.range (2 * D * w₁)).flatMap (fun t => brickLayer L D (σ t).1 (σ t).2) ++
      slab L D σ (2 * D * w₁) (2 * D * (w₂ + (P + 1))) := by
    rw [hT, Nat.add_assoc, Nat.mul_add, slab_append, Nat.zero_add, List.range_eq_range']
    rfl
  rwa [e]

end StrongDesign.GridWeak

end
