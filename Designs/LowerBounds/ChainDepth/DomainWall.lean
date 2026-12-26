import Designs.Strong.Relative.BrickworkNorm
import Designs.TwoCopies.Criteria.ScheduleAverages
import Results.LowerBounds.ChainDepth

/-!
# The voter model from an initial segment of the open chain is one domain wall

All gates act on neighbouring sites of the open chain. If the voter model starts at the first `m` sites, it stays an
initial segment, and only a gate on the sites `m - 1` and `m` changes it: to the first `m + 1` sites with probability
`p = q²/(q² + 1)` and to the first `m - 1` sites with probability `1 - p`. A layer of disjoint gates has at most one such
gate, and after it no other gate of the layer acts at the new wall. So a layer moves the wall by at most one site.

## Main results

* `ex_layer`: one layer either leaves the wall where it is or moves it by one step of the biased walk.
* `ex_le_of_isLayered`: if `φ m ≤ lam * φ m`, `p φ (m + 1) + (1 - p) φ (m - 1) ≤ lam * φ m` and `F ≤ φ` on the initial
  segments, then after `T` layers the expectation of `F` is at most `lam ^ T * φ m`.
* `onChain_chainBrickwork`: brickwork is a circuit on the open chain.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

namespace ChainWall

variable {n : ℕ}

/-! ## Initial segments -/

/-- The first `m` sites. -/
def leftSites (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => x.1 < m

theorem mem_leftSites {m : ℕ} {x : Fin n} : x ∈ leftSites n m ↔ x.1 < m := by
  unfold leftSites
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩

theorem leftSites_one {x : Fin n} (hx : x.1 = 0) : leftSites n 1 = {x} := by
  ext y
  rw [mem_leftSites, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- The gate `e` acts on the sites `m - 1` and `m`. -/
def AtWall (m : ℕ) (e : Edge n) : Prop :=
  (e.1.1.val + 1 = m ∧ e.1.2.val = m) ∨ (e.1.2.val + 1 = m ∧ e.1.1.val = m)

theorem isConflict_leftSites_iff {m : ℕ} {e : Edge n}
    (he : e.1.1.val + 1 = e.1.2.val ∨ e.1.2.val + 1 = e.1.1.val) :
    IsConflict (leftSites n m) e ↔ AtWall m e := by
  unfold IsConflict AtWall
  simp only [mem_leftSites]
  omega

theorem step_leftSites_true {m : ℕ} {e : Edge n} (h : AtWall m e) (hc : IsConflict (leftSites n m) e) :
    Coins.step (leftSites n m) e true = leftSites n (m + 1) := by
  rw [Coins.step_true hc]
  unfold AtWall at h
  ext x
  simp only [Finset.mem_insert, mem_leftSites, Fin.ext_iff]
  omega

theorem step_leftSites_false {m : ℕ} {e : Edge n} (h : AtWall m e) (hc : IsConflict (leftSites n m) e) :
    Coins.step (leftSites n m) e false = leftSites n (m - 1) := by
  rw [Coins.step_false hc]
  unfold AtWall at h
  ext x
  simp only [Finset.mem_erase, ne_eq, mem_leftSites, Fin.ext_iff]
  omega

/-! ## One layer -/

/-- A list of gates without a gate at the wall leaves the wall where it is. -/
theorem ex_idle (q : ℕ) (G : Finset (Fin n) → ℝ) {m : ℕ} {M : List (Edge n)} (hM : OnChain M)
    (h : ∀ e ∈ M, ¬ AtWall m e) : Coins.ex q M (leftSites n m) G = G (leftSites n m) := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    have hc : ¬ IsConflict (leftSites n m) e := fun hc =>
      h e List.mem_cons_self ((isConflict_leftSites_iff (hM e List.mem_cons_self)).1 hc)
    have hM' : OnChain M := fun f hf => hM f (List.mem_cons_of_mem e hf)
    have hr : Coins.ex q M (leftSites n m) G = G (leftSites n m) :=
      ih hM' fun f hf => h f (List.mem_cons_of_mem e hf)
    rw [Coins.ex_cons, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc, hr]
    ring

/-- **One layer** of disjoint gates: the wall stays, or it makes one step of the biased walk. -/
theorem ex_layer (q : ℕ) (G : Finset (Fin n) → ℝ) (m : ℕ) {M : List (Edge n)} (hM : OnChain M)
    (hdis : M.Pairwise GateDisjoint) :
    Coins.ex q M (leftSites n m) G = G (leftSites n m) ∨
      (1 ≤ m ∧ m < n ∧ Coins.ex q M (leftSites n m) G =
        coefP q * G (leftSites n (m + 1)) + (1 - coefP q) * G (leftSites n (m - 1))) := by
  induction M with
  | nil => exact Or.inl rfl
  | cons e M ih =>
    have he : e.1.1.val + 1 = e.1.2.val ∨ e.1.2.val + 1 = e.1.1.val := hM e List.mem_cons_self
    have hM' : OnChain M := fun f hf => hM f (List.mem_cons_of_mem e hf)
    rw [List.pairwise_cons] at hdis
    by_cases hw : AtWall m e
    · right
      have hc : IsConflict (leftSites n m) e := (isConflict_leftSites_iff he).2 hw
      -- the other gates of the layer do not act on the sites `m - 1` and `m`
      have hoff : ∀ f ∈ M, ¬ AtWall (m + 1) f ∧ ¬ AtWall (m - 1) f := by
        intro f hf
        obtain ⟨h1, h2, h3, h4⟩ := hdis.1 f hf
        have k1 : e.1.1.val ≠ f.1.1.val := fun h => h1 (Fin.ext h)
        have k2 : e.1.1.val ≠ f.1.2.val := fun h => h2 (Fin.ext h)
        have k3 : e.1.2.val ≠ f.1.1.val := fun h => h3 (Fin.ext h)
        have k4 : e.1.2.val ≠ f.1.2.val := fun h => h4 (Fin.ext h)
        unfold AtWall at hw ⊢
        omega
      have hm : 1 ≤ m ∧ m < n := by
        have l1 : e.1.1.val < n := e.1.1.2
        have l2 : e.1.2.val < n := e.1.2.2
        unfold AtWall at hw
        omega
      have r1 : Coins.ex q M (leftSites n (m + 1)) G = G (leftSites n (m + 1)) :=
        ex_idle q G hM' fun f hf => (hoff f hf).1
      have r2 : Coins.ex q M (leftSites n (m - 1)) G = G (leftSites n (m - 1)) :=
        ex_idle q G hM' fun f hf => (hoff f hf).2
      refine ⟨hm.1, hm.2, ?_⟩
      rw [Coins.ex_cons, step_leftSites_true hw hc, step_leftSites_false hw hc, r1, r2]
    · have hc : ¬ IsConflict (leftSites n m) e := fun h => hw ((isConflict_leftSites_iff he).1 h)
      have hstep : Coins.ex q (e :: M) (leftSites n m) G = Coins.ex q M (leftSites n m) G := by
        rw [Coins.ex_cons, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc]
        ring
      rw [hstep]
      exact ih hM' hdis.2

/-! ## Many layers -/

/-- `ex_le_of_isLayered` for an explicit list of layers. -/
theorem ex_layers_le (q : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {φ : ℕ → ℝ} {F : Finset (Fin n) → ℝ}
    (h0 : ∀ m, m ≤ n → φ m ≤ lam * φ m)
    (h1 : ∀ m, 1 ≤ m → m < n → coefP q * φ (m + 1) + (1 - coefP q) * φ (m - 1) ≤ lam * φ m)
    (hF : ∀ m, m ≤ n → F (leftSites n m) ≤ φ m) (layers : List (List (Edge n)))
    (hdis : ∀ M ∈ layers, M.Pairwise GateDisjoint) (hch : ∀ M ∈ layers, OnChain M) :
    ∀ m, m ≤ n → Coins.ex q layers.flatten (leftSites n m) F ≤ lam ^ layers.length * φ m := by
  induction layers with
  | nil =>
    intro m hm
    rw [List.flatten_nil, Coins.ex_nil, List.length_nil, pow_zero, one_mul]
    exact hF m hm
  | cons M layers ih =>
    intro m hm
    have ih' : ∀ m, m ≤ n → Coins.ex q layers.flatten (leftSites n m) F ≤ lam ^ layers.length * φ m :=
      ih (fun M' hM' => hdis M' (List.mem_cons_of_mem M hM')) fun M' hM' => hch M' (List.mem_cons_of_mem M hM')
    have hpow : 0 ≤ lam ^ layers.length := pow_nonneg hlam _
    rw [List.flatten_cons, Coins.ex_append, List.length_cons, pow_succ, mul_assoc]
    rcases ex_layer q (fun V => Coins.ex q layers.flatten V F) m (hch M List.mem_cons_self)
      (hdis M List.mem_cons_self) with h | ⟨hm1, hmn, h⟩
    · exact (le_of_eq h).trans ((ih' m hm).trans (mul_le_mul_of_nonneg_left (h0 m hm) hpow))
    · have e1 := mul_le_mul_of_nonneg_left (ih' (m + 1) hmn) (Coins.coefP_nonneg q)
      have e2 := mul_le_mul_of_nonneg_left (ih' (m - 1) (by omega)) (Coins.one_sub_coefP_nonneg q)
      have e3 := mul_le_mul_of_nonneg_left (h1 m hm1 hmn) hpow
      refine (le_of_eq h).trans ?_
      calc coefP q * Coins.ex q layers.flatten (leftSites n (m + 1)) F +
            (1 - coefP q) * Coins.ex q layers.flatten (leftSites n (m - 1)) F
          ≤ coefP q * (lam ^ layers.length * φ (m + 1)) +
              (1 - coefP q) * (lam ^ layers.length * φ (m - 1)) := add_le_add e1 e2
        _ = lam ^ layers.length * (coefP q * φ (m + 1) + (1 - coefP q) * φ (m - 1)) := by ring
        _ ≤ lam ^ layers.length * (lam * φ m) := e3

/-- **The wall after `T` layers.** If `φ` is a weight on the positions of the wall that grows by at most the factor `lam`
in every layer, and `F ≤ φ` on the initial segments, then the expectation of `F` after `T` layers is at most
`lam ^ T * φ m`. The functions `F` and `φ` may be negative. -/
theorem ex_le_of_isLayered (q : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {φ : ℕ → ℝ} {F : Finset (Fin n) → ℝ}
    (h0 : ∀ m, m ≤ n → φ m ≤ lam * φ m)
    (h1 : ∀ m, 1 ≤ m → m < n → coefP q * φ (m + 1) + (1 - coefP q) * φ (m - 1) ≤ lam * φ m)
    (hF : ∀ m, m ≤ n → F (leftSites n m) ≤ φ m) {S : List (Edge n)} {T : ℕ} (hS : IsLayered S.get T)
    (hch : OnChain S) {m : ℕ} (hm : m ≤ n) :
    Coins.ex q S (leftSites n m) F ≤ lam ^ T * φ m := by
  obtain ⟨layers, rfl, hdis, hflat⟩ := hS
  rw [List.ofFn_get] at hflat
  subst hflat
  exact ex_layers_le q hlam h0 h1 hF layers hdis
    (fun M hM e he => hch e (List.mem_flatten.2 ⟨M, hM, he⟩)) m hm

/-! ## Averages over the schedule -/

theorem mean_le_of_forall (X : RandomSchedule n) {f : List (Edge n) → ℝ} {c : ℝ} (h : ∀ ω, f (X.sched ω) ≤ c) :
    X.mean f ≤ c := by
  have h1 : X.mean f ≤ X.mean fun _ => c :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (X.prob_nonneg ω)
  exact h1.trans_eq (X.mean_const c)

theorem le_mean_of_forall (X : RandomSchedule n) {f : List (Edge n) → ℝ} {c : ℝ} (h : ∀ ω, c ≤ f (X.sched ω)) :
    c ≤ X.mean f := by
  have h1 : (X.mean fun _ => c) ≤ X.mean f :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (X.prob_nonneg ω)
  exact (X.mean_const c).symm.trans_le h1

/-! ## Brickwork -/

/-- The gates of one-dimensional brickwork act on neighbouring sites. -/
theorem onChain_chainBrickwork (n s T : ℕ) : OnChain (chainBrickwork n s T) := by
  intro e he
  unfold chainBrickwork at he
  obtain ⟨t, -, he⟩ := List.mem_flatMap.1 he
  unfold chainLayer at he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact Or.inl rfl

end ChainWall

end StrongKDesign

end
