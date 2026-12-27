import Misc.Designs.Sharpenings.GridWeak.Boxes
import Misc.Designs.Sharpenings.GridWeak.Local
import Misc.Designs.Sharpenings.GridWeak.Shells

/-!
# The flip of one edge

`near_site`: for an edge `d = {x, y}` of a graph with boxes and connected shells (`ShellGeom`) the normalized values at
a label and at the label with `d` flipped differ by at most the fraction `9 θ + 3^(-m)` of their sum. Here `θ` bounds
the weight, over the last `s` layers, of the sets in a box around `x`. Around `x` there are `m` disjoint shells. If the
core of one of them gets into one part, the inside of the shell decouples from the outside and `local_bound` applies
(`near_good`); each shell fails with weight at most `1/3` (`near_shells`).
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration

variable {n D R N : ℕ}

/-! ## Lists of layers -/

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

/-- Consecutive layers. -/
theorem flatMap_range'_add {α : Type} (f : ℕ → List α) (a s s' : ℕ) : (List.range' a (s + s')).flatMap f =
    (List.range' a s).flatMap f ++ (List.range' (a + s) s').flatMap f := by
  rw [← List.range'_append_1, List.flatMap_append]

/-- The weight is nonnegative. -/
theorem wt_nonneg {q : ℝ} (hq : 1 < q) (W : List (Edge n)) (A : Finset (Fin n)) : 0 ≤ wt q W A := by
  have h := (abs_nonneg _).trans (app_charF_sub_le hq W A (fun _ => true) fun _ => true)
  linarith only [h]

/-! ## The shells -/

/-- The shell between the radii `a` and `c` that is left after `t` layers. -/
private def shell (G : ShellGeom n D R N) (x : Fin n) (a c t : ℕ) : Finset (Fin n) :=
  G.box x (c - t) \ G.box x (a + t)

private theorem shell_anti (G : ShellGeom n D R N) (x : Fin n) (a c : ℕ) {t t' : ℕ} (h : t ≤ t') :
    shell G x a c t' ⊆ shell G x a c t :=
  sdiff_subset_sdiff (G.mono x (by omega)) (G.mono x (by omega))

private theorem mem_shell_of_adj {G : ShellGeom n D R N} {x u v : Fin n} {a c t : ℕ} (ht : t + 1 ≤ c)
    (h : G.adj u v) (hu : u ∈ shell G x a c (t + 1)) : v ∈ shell G x a c t := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
  refine mem_sdiff.2 ⟨?_, fun hv => h2 (G.step (G.adj_symm h) hv)⟩
  have h3 := G.step h h1
  rwa [show c - (t + 1) + 1 = c - t by omega] at h3

/-- A gate that is not inside the shell is on one side of it. -/
private theorem sides_of_adj {G : ShellGeom n D R N} {x u v : Fin n} {a c t s : ℕ} (hts : t + 1 ≤ s) (hsc : s ≤ c)
    (h : G.adj u v) (hn : ¬(u ∈ shell G x a c t ∧ v ∈ shell G x a c t)) :
    (u ∈ G.box x (a + s) ∧ v ∈ G.box x (a + s)) ∨
      (u ∈ univ \ G.box x (c - s) ∧ v ∈ univ \ G.box x (c - s)) := by
  have h' := G.adj_symm h
  have in1 : ∀ {u v}, G.adj u v → u ∈ G.box x (a + t) → u ∈ G.box x (a + s) ∧ v ∈ G.box x (a + s) := fun h hu =>
    ⟨G.mono x (by omega) hu, G.mono x (by omega) (G.step h hu)⟩
  have out1 : ∀ {u v}, G.adj u v → u ∉ G.box x (c - t) →
      u ∈ univ \ G.box x (c - s) ∧ v ∈ univ \ G.box x (c - s) := fun h hu => by
    refine ⟨mem_sdiff.2 ⟨mem_univ _, fun h1 => hu (G.mono x (by omega) h1)⟩, mem_sdiff.2 ⟨mem_univ _, fun h1 => ?_⟩⟩
    exact hu (G.mono x (by omega) (G.step (G.adj_symm h) h1))
  by_cases h1 : u ∈ G.box x (a + t)
  · exact Or.inl (in1 h h1)
  by_cases h2 : v ∈ G.box x (a + t)
  · exact Or.inl (in1 h' h2).symm
  by_cases h3 : u ∈ G.box x (c - t)
  · by_cases h4 : v ∈ G.box x (c - t)
    · exact absurd ⟨mem_sdiff.2 ⟨h3, h1⟩, mem_sdiff.2 ⟨h4, h2⟩⟩ hn
    · exact Or.inr (out1 h' h4).symm
  · exact Or.inr (out1 h h3)

/-- After a shell whose core is in one part the flip changes little. -/
private theorem near_good (G : ShellGeom n D R N) {q B : ℝ} (hq : 2 ≤ q) (hD : 1 ≤ D) {w₁ w₂ s T₀ r : ℕ}
    (hT : T₀ = N * (w₁ + w₂) + s) (hB : 2 * (r : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) {x y : Fin n} (hxy : G.adj x y) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (r - s) →
      wt q ((List.range' (N * (w₁ + w₂)) s).flatMap G.lay) A ≤ θ) (hθ' : θ ≤ 1 / 6)
    {a c : ℕ} (ha : 1 ≤ a) (hac : c = a + (2 * T₀ + 2)) (hcr : c + T₀ ≤ r) {R₁ : List (Edge n)}
    (h₁ : ∀ e ∈ R₁, (e.1.1 ∈ G.box x (a + N * w₁) ∧ e.1.2 ∈ G.box x (a + N * w₁)) ∨
      (e.1.1 ∈ univ \ G.box x (c - N * w₁) ∧ e.1.2 ∈ univ \ G.box x (c - N * w₁)))
    {X : SLab n} (hX : Single ⟨x, y, G.adj_ne hxy⟩ X)
    (hl : ∀ u ∈ shell G x a c (N * w₁), ∀ v ∈ shell G x a c (N * w₁), X.l u = X.l v) (ς : Config n) :
    Near q ς ⟨x, y, G.adj_ne hxy⟩ (2 * (3 * θ))
      (R₁ ++ (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay) X := by
  have hq1 : 1 < q := by linarith
  have hT' : T₀ = N * w₁ + N * w₂ + s := by rw [hT]; ring
  have hrR : 2 * r + 3 ≤ R := by exact_mod_cast hB.trans hBR
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r - s := ⟨_, rfl⟩
  rw [← hρ] at hθ
  set I := G.box x (a + N * w₁) with hI
  have hxI : x ∈ G.box x 0 := G.self_mem x
  have hsub : I ⊆ G.box x (c - N * w₁) := G.mono x (by omega)
  -- the layers after the shell
  set Bs := (List.range' w₁ w₂).map (fun k => (List.range' (N * k) N).flatMap G.lay) with hBs
  have hflat : Bs.flatten = (List.range' (N * w₁) (N * w₂)).flatMap G.lay := by
    rw [hBs, ← List.flatMap_def]
    exact flatMap_blocks _ N w₁ w₂
  have htail : (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay =
      Bs.flatten ++ (List.range' (N * (w₁ + w₂)) s).flatMap G.lay := by
    rw [hflat, Nat.mul_add, flatMap_range'_add]
  have hcone : cone Bs.flatten I ⊆ G.box x ρ := by
    rw [hflat]
    exact (cone_box G x _ _ _).trans (G.mono x (by omega))
  obtain ⟨x₀, hx₀⟩ := G.exists_notMem hD x (ρ := ρ) (by omega)
  refine near_of_shell hq1 (by linarith) (I := I) (S := shell G x a c (N * w₁)) (O := univ \ G.box x (c - N * w₁))
    ?_ disjoint_sdiff ?_ (G.mono x (Nat.zero_le _) hxI)
    (G.mono x (by omega) (G.step hxy hxI)) h₁ ?_ ?_ hX hl ς
  · ext u
    simp only [shell, mem_union, mem_sdiff, mem_univ, true_and, iff_true]
    tauto
  · exact disjoint_left.2 fun u hu hu' => (mem_sdiff.1 hu').2 (hsub hu)
  · have hO := cone_compl_box G x (c - T₀) (N * w₁) (N * w₂ + s)
    rw [show c - T₀ + (N * w₂ + s) = c - N * w₁ by omega] at hO
    refine (hO.mono_right ?_).symm
    exact (cone_box G x _ _ _).trans (G.mono x (by omega))
  · intro h h0 hh ς'
    rw [htail]
    refine local_bound hq ⟨x, G.mono x (Nat.zero_le _) hxI⟩ (fun A hA => ?_) (fun h => hx₀ (hcone h))
      (fun A hA hAb => hθ A hA (hAb.trans hcone)) ?_ h0 hh ς'
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
      exact G.isWindow_period ((Nat.zero_le _).trans_lt x.2) k
    · have hc : (I.card : ℝ) + 1 ≤ B ^ D := by
        have h1 := (G.card_le x (a + N * w₁)).trans_lt
          (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega : D ≠ 0))
        have h2 : (I.card : ℝ) + 1 ≤ ((2 * (a + N * w₁) + 1 + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast h1
        have h3 : 2 * (a + N * w₁) + 1 + 1 ≤ 2 * r + 3 := by omega
        refine h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ hB) D)
        exact_mod_cast h3
      have hp : 0 ≤ (1 - pPrime q / 2) ^ w₂ := pow_nonneg (by linarith [pPrime_le_one hq1]) _
      rw [show Bs.length = w₂ by simp [hBs]]
      refine le_trans ?_ hw₂
      exact mul_le_mul_of_nonneg_right (by linarith) hp

/-- The induction over the shells; `F` is what is left of the first layers. -/
private theorem near_shells (G : ShellGeom n D R N) {q B : ℝ} (hq : 2 ≤ q) (hD : 1 ≤ D) {w₁ w₂ s T₀ r : ℕ}
    (hT : T₀ = N * (w₁ + w₂) + s) (hB : 2 * (r : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1)
    {x y : Fin n} (hxy : G.adj x y) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (r - s) →
      wt q ((List.range' (N * (w₁ + w₂)) s).flatMap G.lay) A ≤ θ) (hθ' : θ ≤ 1 / 6)
    (i : ℕ) : ∀ (a : ℕ) (F : ℕ → List (Edge n)), (∀ t, (F t).Sublist (G.lay t)) →
      (∀ t, ∀ e ∈ G.lay t, e.1.1 ∉ G.box x a → e ∈ F t) → 1 ≤ a →
      a + i * (2 * T₀ + 2) + T₀ ≤ r → ∀ (ς : Config n) (X : SLab n), Single ⟨x, y, G.adj_ne hxy⟩ X →
      Near q ς ⟨x, y, G.adj_ne hxy⟩ (9 * θ + (1 / 3) ^ i)
        ((List.range (N * w₁)).flatMap F ++ (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay) X := by
  have hq1 : 1 < q := by linarith
  have hθ0 : 0 ≤ θ := (wt_nonneg (n := n) hq1 _ {x}).trans
    (hθ {x} (singleton_nonempty x) (singleton_subset_iff.2 (G.mono x (Nat.zero_le _) (G.self_mem x))))
  have hT' : T₀ = N * w₁ + N * w₂ + s := by rw [hT]; ring
  have hrR : 2 * r + 3 ≤ R := by exact_mod_cast hB.trans hBR
  induction i with
  | zero => exact fun a F _ _ _ _ ς X _ => near_mono hq1 (by rw [pow_zero]; linarith) (near_one hq1 ς _ _ X)
  | succ i ih =>
    intro a F hF hFa ha har ς X hX
    obtain ⟨c, hac⟩ : ∃ c, c = a + (2 * T₀ + 2) := ⟨_, rfl⟩
    rw [Nat.succ_mul] at har
    have hadj : ∀ {t e}, e ∈ F t → G.adj e.1.1 e.1.2 := fun he => G.lay_adj _ _ ((hF _).subset he)
    set p : ℕ → Edge n → Bool := fun t e => decide (e.1.1 ∈ shell G x a c t ∧ e.1.2 ∈ shell G x a c t) with hp
    set C : ℕ → List (Edge n) := fun t => (F t).filter (p t) with hC
    set E : ℕ → List (Edge n) := fun t => (F t).filter fun e => !p t e with hE
    have memC : ∀ {t e}, e ∈ C t ↔ e ∈ F t ∧ e.1.1 ∈ shell G x a c t ∧ e.1.2 ∈ shell G x a c t := by simp [hC, hp]
    have memE : ∀ {t e}, e ∈ E t ↔ e ∈ F t ∧ ¬(e.1.1 ∈ shell G x a c t ∧ e.1.2 ∈ shell G x a c t) := by
      simp only [hE, hp, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, implies_true]
    have hcw : N * w₁ ≤ c := by omega
    -- the gates inside the shell first
    have hsplit : ∀ f, app q ((List.range (N * w₁)).flatMap C ++ (List.range (N * w₁)).flatMap E) f =
        app q ((List.range (N * w₁)).flatMap F) f := fun f => by
      refine (app_split hq1 F C E _ (fun t _ => (G.lay_pairwise _).sublist (hF t))
        (fun t _ => (List.filter_append_perm (p t) (F t)).symm) (fun t' ht' t htt d hd e he => ?_) f).symm
      have key : ∀ {u v}, G.adj u v → u ∈ shell G x a c t' → u ∈ shell G x a c t ∧ v ∈ shell G x a c t :=
        fun h hu => ⟨shell_anti G x a c htt.le hu, mem_shell_of_adj (by omega) h (shell_anti G x a c htt hu)⟩
      obtain ⟨hd1, hd2⟩ := memE.1 hd
      obtain ⟨-, he1, he2⟩ := memC.1 he
      have h1 : d.1.1 ∉ shell G x a c t' := fun h => hd2 (key (hadj hd1) h)
      have h2 : d.1.2 ∉ shell G x a c t' := fun h => hd2 (key (G.adj_symm (hadj hd1)) h).symm
      exact ⟨fun h => h1 (h ▸ he1), fun h => h1 (h ▸ he2), fun h => h2 (h ▸ he1), fun h => h2 (h ▸ he2)⟩
    have hblocks : (List.range (N * w₁)).flatMap C =
        (List.range w₁).flatMap fun j => (List.range' (N * j) N).flatMap C := by
      rw [List.range_eq_range', List.range_eq_range', flatMap_blocks C N 0 w₁, Nat.mul_zero]
    refine near_congr (R := (List.range w₁).flatMap (fun j => (List.range' (N * j) N).flatMap C) ++
      ((List.range (N * w₁)).flatMap E ++ (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay)) (fun f => ?_) ?_
    · rw [← hblocks, ← List.append_assoc, app_append, hsplit, ← app_append]
    have memW : ∀ {j e}, e ∈ (List.range' (N * j) N).flatMap C ↔
        ∃ t, (N * j ≤ t ∧ t < N * j + N) ∧ e ∈ C t := by simp [List.mem_range'_1]
    have hstep := near_step (q := q) (κ := 2 * (3 * θ)) (lam := 9 * θ + (1 / 3) ^ i) (p := 1 / 3) hq1 (by linarith)
      (by positivity) (d := ⟨x, y, G.adj_ne hxy⟩) (fun j => shell G x a c (N * j))
      (fun j => (List.range' (N * j) N).flatMap C) w₁
      (G.shell x (a := a + N * w₁) (b := c - N * w₁) (by omega) (by omega)).1
      (fun j _ => shell_anti G x a c (Nat.mul_le_mul_left _ (Nat.le_succ j)))
      (fun j _ e he => ?_) (fun j hj f hf => ?_) ?_ ?_ ?_
      (R := (List.range (N * w₁)).flatMap E ++ (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay) (σ := ς)
      (fun Y hY => ?_) (fun Y hY hl => ?_) hX
    · refine near_mono hq1 (le_of_eq ?_) hstep
      rw [pow_succ]
      ring
    · obtain ⟨t, ht, het⟩ := memW.1 he
      obtain ⟨-, h1, h2⟩ := memC.1 het
      exact ⟨shell_anti G x a c ht.1 h1, shell_anti G x a c ht.1 h2⟩
    · -- a period connects the next shell
      have hjw : N * (j + 1) ≤ N * w₁ := Nat.mul_le_mul_left _ hj
      refine (G.shell x (a := a + N * (j + 1)) (b := c - N * (j + 1)) (by omega) (by omega)).2 f
        fun u hu v hv huv => ?_
      obtain ⟨t, ht, e, het, hes⟩ := G.adj_gate j huv
      have hsh : shell G x a c (N * (j + 1)) ⊆ shell G x a c t :=
        shell_anti G x a c (by rw [Nat.mul_succ]; omega)
      have hends := ends_of_edgeSym hes
      have hin : e.1.1 ∈ shell G x a c t ∧ e.1.2 ∈ shell G x a c t := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact ⟨hsh hu, hsh hv⟩
        · exact ⟨hsh hv, hsh hu⟩
      have heF : e ∈ F t := hFa t e het fun h => (mem_sdiff.1 hin.1).2 (G.mono x (by omega) h)
      have hfe := hf e (memW.2 ⟨t, ht, memC.2 ⟨heF, hin⟩⟩)
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hfe]
      · rw [← h1, ← h2, hfe]
    · exact fun h => (mem_sdiff.1 h).2 (G.mono x (by omega) (G.self_mem x))
    · exact fun h => (mem_sdiff.1 h).2 (G.mono x (by omega) (G.step hxy (G.self_mem x)))
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [pPrime_le_one hq1]) _)) hw₁
      have h1 := (card_le_card (sdiff_subset (s := G.box x (c - N * 0)) (t := G.box x (a + N * 0)))).trans
        (G.card_le x _)
      have h2 : ((shell G x a c (N * 0)).card : ℝ) ≤ ((2 * (c - N * 0) + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast h1
      refine h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ hB) D)
      exact_mod_cast (by omega : 2 * (c - N * 0) + 1 ≤ 2 * r + 3)
    · refine ih c E (fun t => List.filter_sublist.trans (hF t)) (fun t e he hec => memE.2 ⟨?_, fun h => ?_⟩)
        (by omega) (by omega) ς Y hY
      · exact hFa t e he fun h => hec (G.mono x (by omega) h)
      · exact hec (G.mono x (by omega) (mem_sdiff.1 h.1).1)
    · refine near_good G hq hD hT hB hBR hw₂ hxy hθ hθ' ha hac (by omega) (fun e he => ?_) hY hl ς
      obtain ⟨t, ht, het⟩ := List.mem_flatMap.1 he
      obtain ⟨h1, h2⟩ := memE.1 het
      exact sides_of_adj (List.mem_range.1 ht) hcw (hadj h1) h2

/-- The bound for the flip of an edge. -/
theorem near_site (G : ShellGeom n D R N) {q B : ℝ} (hq : 2 ≤ q) (hD : 1 ≤ D) {w₁ w₂ s m T₀ : ℕ}
    (hT : T₀ = N * (w₁ + w₂) + s) (hB : 2 * (rad m T₀ : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1)
    {x y : Fin n} (hxy : G.adj x y) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m T₀ - s) →
      wt q ((List.range' (N * (w₁ + w₂)) s).flatMap G.lay) A ≤ θ) (hθ' : θ ≤ 1 / 6) (τ ς : Config n) :
    Near q ς ⟨x, y, G.adj_ne hxy⟩ (9 * θ + (1 / 3) ^ m) ((List.range' 0 T₀).flatMap G.lay) (SLab.init τ) := by
  have h := near_shells G hq hD hT hB hBR hw₁ hw₂ hxy hθ hθ' m 1 G.lay (fun _ => List.Sublist.refl _)
    (fun _ _ he _ => he) le_rfl le_rfl ς (SLab.init τ) ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  have hT' : T₀ = N * w₁ + (N * w₂ + s) := by rw [hT]; ring
  have e : (List.range' 0 T₀).flatMap G.lay =
      (List.range (N * w₁)).flatMap G.lay ++ (List.range' (N * w₁) (N * w₂ + s)).flatMap G.lay := by
    rw [hT', flatMap_range'_add, Nat.zero_add, List.range_eq_range']
  rwa [e]

end StrongDesign.GridWeak

end
