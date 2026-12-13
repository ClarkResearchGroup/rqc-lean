import Misc.PcgLean.Cert.Table
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor

/-!
# Computable branch-and-bound checker for `G ≥ 0` on `[0,1]²` (exact rationals)

`G(s,p) = θ D(s‖a_s) + C[(1-s) D(t₀‖a₀) + s D(t₁‖a₁)] − D(σ‖a_σ)`,
`t_i = tilt a_i p`, `σ = (1-s) t₀ + s t₁`.

Logs are used only at grid points `k/256` (`logTbl`) and at the reference values (`refTbl`).
Per box two tests:
* `testM` : tangent-line lower bounds (D convex) for the positive terms, chord upper bound for
  `D(σ‖a_σ)`, using that `t_a` is increasing in `p` and `σ` is increasing in `s` and `p`
  (needs `a₀ ≤ a₁`).
* `testQ` : near the zero `P* = (a_s, 1/2)`: `(b-a)²/(2 max f) ≤ D(b‖a) ≤ (b-a)²/(2 min f)`,
  `f(w) = w(1-w)`, exact linearisation `t_a(p) − a = g e/(1 − k e)`, `σ − a_σ = κ u + e T`, and a
  2×2 PSD test.
`check` tries both tests and otherwise bisects the longer side (with fuel).
-/

namespace PCG.Cert

def NN : ℕ := 256
def SC : ℚ := 2 ^ 64

/-- Lower/upper bounds for `log (k/256)`, `1 ≤ k ≤ 255`. -/
def lgLo (k : ℕ) : ℚ := ((logTbl.getD (k - 1) (0, 0)).1 : ℚ) / SC
def lgHi (k : ℕ) : ℚ := ((logTbl.getD (k - 1) (0, 0)).2 : ℚ) / SC

/-- Lower/upper bounds for `log a`, `a` in `refTbl`. -/
def refLo (a : ℚ) : ℚ := match refTbl.find? (fun r => r.1 == a) with
  | some r => (r.2.1 : ℚ) / SC
  | none => 0
def refHi (a : ℚ) : ℚ := match refTbl.find? (fun r => r.1 == a) with
  | some r => (r.2.2 : ℚ) / SC
  | none => 0

/-- Bounds for `D(k/256 ‖ a)`, `0 ≤ k ≤ 256`. -/
def Dlo (a : ℚ) (k : ℕ) : ℚ :=
  if k = 0 then -refHi (1 - a) else if k = NN then -refHi a else
  let g : ℚ := (k : ℚ) / NN
  g * lgLo k + (1 - g) * lgLo (NN - k) - g * refHi a - (1 - g) * refHi (1 - a)
def Dhi (a : ℚ) (k : ℕ) : ℚ :=
  if k = 0 then -refLo (1 - a) else if k = NN then -refLo a else
  let g : ℚ := (k : ℚ) / NN
  g * lgHi k + (1 - g) * lgHi (NN - k) - g * refLo a - (1 - g) * refLo (1 - a)

/-- Bounds for `∂_b D(b‖a)` at `b = k/256`, `1 ≤ k ≤ 255`:
`log g − log(1-g) − log a + log(1-a)`. -/
def DpLo (a : ℚ) (k : ℕ) : ℚ := lgLo k - lgHi (NN - k) - refHi a + refLo (1 - a)
def DpHi (a : ℚ) (k : ℕ) : ℚ := lgHi k - lgLo (NN - k) - refLo a + refHi (1 - a)

/-- `⌊256 x⌋` as a natural number (for `0 ≤ x`). -/
def flr (x : ℚ) : ℕ := (Rat.floor (x * NN)).toNat
/-- Grid index nearest to `x`, clamped to `[1, 255]`. -/
def nearIdx (x : ℚ) : ℕ := min (max (Rat.floor (x * NN + 1 / 2)).toNat 1) (NN - 1)

/-- Tangent-line lower bound for `D(y‖a)` at grid index `k` (`1 ≤ k ≤ 255`). -/
def tanLow (a : ℚ) (k : ℕ) (y : ℚ) : ℚ :=
  let g : ℚ := (k : ℚ) / NN
  Dlo a k + (y - g) * (if g ≤ y then DpLo a k else DpHi a k)

/-- Lower bound for `D(·‖a)` on `[lo, hi]`. -/
def rangeLow (a lo hi : ℚ) : ℚ :=
  if lo ≤ a ∧ a ≤ hi then 0 else
  let k := nearIdx (if hi < a then hi else lo)
  max 0 (min (tanLow a k lo) (tanLow a k hi))

/-- Chord upper bound for `D(x‖a)`, `x ∈ [0,1]`. -/
def chordUp (a x : ℚ) : ℚ :=
  let k := flr x
  if NN ≤ k then Dhi a NN else
  let l : ℚ := x * NN - k
  (1 - l) * Dhi a k + l * Dhi a (k + 1)

def tilt (a p : ℚ) : ℚ := a * p / (a * p + (1 - a) * (1 - p))

/-- A case: `G = θ D(s‖a_s) + C[(1-s) D(t_{a₀}(p)‖a₀) + s D(t_{a₁}(p)‖a₁)] − D(σ‖a_σ)`. -/
structure Case where
  th : ℚ
  C : ℚ
  as : ℚ
  a0 : ℚ
  a1 : ℚ
  asg : ℚ

def sig (cs : Case) (s p : ℚ) : ℚ := (1 - s) * tilt cs.a0 p + s * tilt cs.a1 p

def testM (cs : Case) (s1 s2 p1 p2 : ℚ) : Bool :=
  let ms := rangeLow cs.as s1 s2
  let X := rangeLow cs.a0 (tilt cs.a0 p1) (tilt cs.a0 p2)
  let Y := rangeLow cs.a1 (tilt cs.a1 p1) (tilt cs.a1 p2)
  let Ms := max (chordUp cs.asg (sig cs s1 p1)) (chordUp cs.asg (sig cs s2 p2))
  let br := min ((1 - s1) * X + s1 * Y) ((1 - s2) * X + s2 * Y)
  decide (0 ≤ cs.th * ms + cs.C * br - Ms)

/-- `max_{[lo,hi]} w(1-w)`. -/
def fmax (lo hi : ℚ) : ℚ :=
  if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then 1 / 4 else
  let w := if hi < 1 / 2 then hi else lo
  w * (1 - w)
/-- `min_{[lo,hi]} w(1-w)`. -/
def fmin (lo hi : ℚ) : ℚ := min (lo * (1 - lo)) (hi * (1 - hi))

def testQ (cs : Case) (s1 s2 p1 p2 : ℚ) : Bool :=
  let Ws := fmax (min cs.as s1) (max cs.as s2)
  let t0l := tilt cs.a0 p1
  let t0h := tilt cs.a0 p2
  let t1l := tilt cs.a1 p1
  let t1h := tilt cs.a1 p2
  let W0 := fmax (min cs.a0 t0l) (max cs.a0 t0h)
  let W1 := fmax (min cs.a1 t1l) (max cs.a1 t1h)
  let sA := sig cs s1 p1
  let sB := sig cs s2 p2
  let Wg := fmin (min cs.asg sA) (max cs.asg sB)
  let k0 := |1 - 2 * cs.a0|
  let k1 := |1 - 2 * cs.a1|
  let g0 := 2 * cs.a0 * (1 - cs.a0)
  let g1 := 2 * cs.a1 * (1 - cs.a1)
  let kap := cs.a1 - cs.a0
  let E := max |2 * p1 - 1| |2 * p2 - 1|
  let M0 := g0 / (1 - k0 * E)
  let M1 := g1 / (1 - k1 * E)
  let Thi := max ((1 - s1) * M0 + s1 * M1) ((1 - s2) * M0 + s2 * M1)
  let α := cs.th / (2 * Ws) - kap ^ 2 / (2 * Wg)
  let gam0 := cs.C * ((1 - s2) * g0 ^ 2 / ((1 + k0 * E) ^ 2 * 2 * W0)
                + s1 * g1 ^ 2 / ((1 + k1 * E) ^ 2 * 2 * W1))
  let γ := gam0 - Thi ^ 2 / (2 * Wg)
  let c := kap * Thi / (2 * Wg)
  decide (0 < Wg) && decide (0 < α) && decide (c ^ 2 ≤ α * γ)

/-- Branch and bound with fuel `n`: box `[s1,s2] × [p1,p2]`. -/
def check (cs : Case) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, s1, s2, p1, p2 => testQ cs s1 s2 p1 p2 || testM cs s1 s2 p1 p2
  | n + 1, s1, s2, p1, p2 =>
    testQ cs s1 s2 p1 p2 || testM cs s1 s2 p1 p2 ||
      (if p2 - p1 ≤ s2 - s1 then
        check cs n s1 ((s1 + s2) / 2) p1 p2 && check cs n ((s1 + s2) / 2) s2 p1 p2
      else
        check cs n s1 s2 p1 ((p1 + p2) / 2) && check cs n s1 s2 ((p1 + p2) / 2) p2)

/-- The two q = 2 cases with constants (J1) (1/2, 2), (J2) (9/40, 40). -/
def caseJ1 : Case := ⟨1 / 2, 2, 1 / 4, 1 / 4, 3 / 4, 3 / 8⟩
def caseJ2 : Case := ⟨9 / 40, 40, 3 / 8, 1 / 10, 1 / 2, 1 / 4⟩

end PCG.Cert
