import Designs.Strong.Additive.SecondMoments.Trees.Local.Star

/-!
# Certificates

* `hasCert_of_lt`: `d q⁴ > (q² + 1 + d)²` suffices (an active site reaches a given neighbour before it dies with
  probability at least `q²/(q² + 1 + d)`).
* `hasCert_two`: for `q = 2`, `2 ≤ d ≤ 22`, by an explicit rational table for the star, checked in the kernel.
-/

noncomputable section

namespace StrongDesign.Local

theorem hasCert_of_lt {q d : ℕ} (hq : 2 ≤ q) (h : (q ^ 2 + 1 + d) ^ 2 < d * q ^ 4) : HasCert q d := by
  have hint0 : (((q ^ 2 + 1 + d) ^ 2 + 1 : ℕ) : ℝ) ≤ ((d * q ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt h
  push_cast at hint0
  set X : ℝ := (q : ℝ) ^ 2 + 1 + d with hX
  set Q : ℝ := (q : ℝ) ^ 2 + 1 with hQ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : 0 < Q := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hX1 : 1 ≤ X := by
    rw [hX]
    nlinarith only [hq2, hd0]
  have hX0 : 0 < X := by linarith only [hX1]
  set μ : ℝ := 1 / (3 * X * Q) with hμ
  have hμ0 : 0 < μ := by positivity
  set D : ℝ := (μ + 1) * Q + d with hD
  have hDX : D = X + 1 / (3 * X) := by
    have e : X = Q + d := by rw [hX, hQ]
    have h0 : Q + (d : ℝ) ≠ 0 := by positivity
    rw [hD, hμ, e]
    field_simp
    ring
  have hD0 : 0 < D := by positivity
  set β : ℝ := (q : ℝ) ^ 2 / D with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβD : β * D = (q : ℝ) ^ 2 := by
    rw [hβ]
    field_simp
  have hqD : (q : ℝ) ^ 2 ≤ D := by
    have h1 : 0 ≤ 1 / (3 * X) := by positivity
    have e : X = (q : ℝ) ^ 2 + 1 + d := hX
    linarith only [h1, hd0, hDX, e]
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hD0]
    exact hqD
  have hp : coefP q = (q : ℝ) ^ 2 / Q := by
    rw [hQ]
    rfl
  have hp' : 1 - coefP q = 1 / Q := by
    have h0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    rw [hp, hQ]
    field_simp
    ring
  have hp0 : 0 ≤ coefP q := by
    rw [hp]
    positivity
  have hp1 : 0 ≤ 1 - coefP q := by
    rw [hp']
    positivity
  have key : β * (μ + 1 + (1 - coefP q) * d) = coefP q := by
    have e : μ + 1 + (1 - coefP q) * d = D / Q := by
      rw [hp', hD]
      field_simp
    rw [e, hp, ← hβD]
    ring
  refine ⟨μ, fun _ => 0, fun _ => β, ⟨hμ0, fun _ => le_rfl, fun _ => hβ0, fun _ => hβ1, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun k _ => ?_, fun k _ => ?_⟩, ?_⟩
  · have h1 : 0 ≤ (k : ℝ) * ((1 - coefP q) * β) := mul_nonneg (by positivity) (mul_nonneg hp1 hβ0)
    linear_combination h1 + key
  · have h1 : 0 ≤ (k : ℝ) * (coefP q * β) := mul_nonneg (by positivity) (mul_nonneg hp0 hβ0)
    simp only [sub_zero, mul_zero, add_zero]
    exact h1
  · have hD2 : D ^ 2 < (d : ℝ) * (q : ℝ) ^ 4 := by
      have h1 : D ^ 2 = X ^ 2 + 2 / 3 + 1 / (9 * X ^ 2) := by
        rw [hDX]
        field_simp
        ring
      have h2 : 1 / (9 * X ^ 2) ≤ 1 / 9 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith only [hX1]
      linarith only [h1, h2, hint0]
    change 1 < (d : ℝ) * β ^ 2
    rw [hβ, div_pow, ← mul_div_assoc, one_lt_div (by positivity)]
    calc D ^ 2 < (d : ℝ) * (q : ℝ) ^ 4 := hD2
      _ = (d : ℝ) * ((q : ℝ) ^ 2) ^ 2 := by ring

/-- Entry `min k d` of a row of numerators. -/
def certVal (d : ℕ) (g : List ℕ) (k : ℕ) : ℤ := (g.getD (min k d) 0 : ℕ)

/-- The certificate inequalities for `q = 2`, `μ = 10⁻⁴`, in integers: `G0 k = g0[min k d] / 10⁷`, and `G1`
likewise. -/
def certCheck (d : ℕ) (g0 g1 : List ℕ) : Bool :=
  let a := certVal d g0
  let b := certVal d g1
  ((List.range (d + 1)).all fun k =>
    decide (a k ≤ b k) && decide (b k ≤ 10000000) &&
    decide (5 * b k ≤ 10000 * (4 * (10000000 - b k) + (a k - b k) +
      ((d : ℤ) - k) * (4 * (b (k + 1) - b k) + (a k - b k)) + k * d * (b (k - 1) - b k))) &&
    decide (5 * a k ≤ 10000 * (k * (4 * (b k - a k) + (a (k - 1) - a k)) + k * d * (a (k - 1) - a k)))) &&
  ((List.range d).all fun k => decide (a k ≤ a (k + 1)) && decide (b k ≤ b (k + 1))) &&
  decide (100000000000000 < (d : ℤ) * b 1 ^ 2)

/-- A table that passes `certCheck` gives a certificate. -/
theorem hasCert_of_certCheck {d : ℕ} {g0 g1 : List ℕ} (h : certCheck d g0 g1 = true) : HasCert 2 d := by
  unfold certCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hmain, hmono⟩, hbig⟩ := h
  have hsat : ∀ (g : List ℕ) k, certVal d g (min k d) = certVal d g k := fun g k => by
    simp only [certVal, min_assoc, min_self]
  have hsa : ∀ k, certVal d g0 (min k d) = certVal d g0 k := hsat g0
  have hsb : ∀ k, certVal d g1 (min k d) = certVal d g1 k := hsat g1
  have h0a : ∀ k, 0 ≤ certVal d g0 k := fun k => Int.natCast_nonneg _
  generalize certVal d g0 = a at *
  generalize certVal d g1 = b at *
  have hmin : ∀ k, min k d < d + 1 := fun k => Nat.lt_succ_of_le (min_le_right k d)
  have hp : coefP 2 = 4 / 5 := by
    unfold coefP
    norm_num
  refine ⟨1 / 10000, fun k => (a k : ℝ) / 10000000, fun k => (b k : ℝ) / 10000000,
    ⟨by norm_num, fun k => ?_, fun k => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun k hk => ?_⟩, ?_⟩
  · have h1 : (0 : ℝ) ≤ a k := by exact_mod_cast h0a k
    positivity
  · have h1 := (hmain _ (hmin k)).1.1.1
    rw [hsa, hsb] at h1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)
  · have h1 := (hmain _ (hmin k)).1.1.2
    rw [hsb] at h1
    have h2 : (b k : ℝ) ≤ 10000000 := by exact_mod_cast h1
    rw [div_le_one (by norm_num)]
    exact h2
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (hmono k hk).1) (by norm_num)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (hmono k hk).2) (by norm_num)
  · have h1 := (hmain k (Nat.lt_succ_of_le hk)).1.2
    have h2 := (Int.cast_le (R := ℝ)).2 h1
    push_cast at h2
    rw [hp]
    linarith only [h2]
  · have h1 := (hmain k (Nat.lt_succ_of_le hk)).2
    have h2 := (Int.cast_le (R := ℝ)).2 h1
    push_cast at h2
    rw [hp]
    linarith only [h2]
  · have h2 : (100000000000000 : ℝ) < (d : ℝ) * (b 1 : ℝ) ^ 2 := by exact_mod_cast hbig
    change 1 < (d : ℝ) * ((b 1 : ℝ) / 10000000) ^ 2
    linarith only [h2]

/-- Numerators over `10⁷` of `(G0, G1)` for `q = 2`, one row for each `d = 2, …, 22`. -/
def certTable : List (List ℕ × List ℕ) := [
  -- d = 2
  ([0, 4717459, 7105368],
   [7070416, 8261450, 8900740]),
  -- d = 3
  ([0, 3819031, 6057622, 7385927],
   [6584055, 7642835, 8300000, 8717310]),
  -- d = 4
  ([0, 3133443, 5159653, 6483381, 7358920],
   [6113443, 7054165, 7695640, 8140742, 8455643]),
  -- d = 5
  ([0, 2599528, 4402652, 5664212, 6555767, 7193156],
   [5667101, 6502069, 7110090, 7558912, 7895148, 8151037]),
  -- d = 6
  ([0, 2177734, 3769591, 4941756, 5812076, 6464327, 6958234],
   [5250559, 5991492, 6557696, 6995105, 7336952, 7607381, 7824020]),
  -- d = 7
  ([0, 1840775, 3241925, 4315169, 5142993, 5786440, 6290783, 6689695],
   [4866630, 5524626, 6046253, 6463453, 6800250, 7074779, 7300781, 7488714]),
  -- d = 8
  ([0, 1569011, 2802247, 3776840, 4551613, 5171510, 5670941, 6076308, 6407920],
   [4515942, 5101249, 5578780, 5971248, 6296275, 6567572, 6795842, 6989470, 7155046]),
  -- d = 9
  ([0, 1347929, 2435261, 3316531, 4034439, 4622473, 5106945, 5508565, 5843669, 6125172],
   [4197575, 4719437, 5155114, 5521088, 5830469, 6093714, 6319188, 6513599, 6682344, 6829777]),
  -- d = 10
  ([0, 1166609, 2128003, 2923568, 3584825, 4137038, 4600486, 4991477, 5323142, 5606081, 5848862],
   [3909640, 4376244, 4773168, 5112589, 5404401, 5656657, 5875929, 6067591, 6236053, 6384940, 6517241]),
  -- d = 11
  ([0, 1016742, 1869720, 2587929, 3195008, 3710251, 4149431, 4525456, 4848911, 5128486, 5371329, 5583330],
   [3649738, 4068239, 4429822, 4743635, 5017242, 5256909, 5467834, 5654341, 5820033, 5967922, 6100529, 6219970]),
  -- d = 12
  ([0, 891942, 1651601, 2300697, 2857216, 3336073, 3749647, 4108228, 4420381, 4693241, 4932768, 5143942, 5330933],
   [3415273, 3791872, 4121526, 4411215, 4666796, 4893191, 5094545, 5274352, 5435566, 5580690, 5711847, 5830840,
    5939210]),
  -- d = 13
  ([0, 787269, 1466488, 2054183, 2564229, 3008287, 3396165, 3736123, 4035127, 4299059, 4532887, 4740822, 4926430,
    5092741],
   [3203661, 3543698, 3844669, 4111971, 4350193, 4563241, 4754444, 4926644, 5082274, 5223415, 5351855, 5469133,
    5576572, 5675316]),
  -- d = 14
  ([0, 698871, 1308577, 1841876, 2309607, 2720985, 3083852, 3404890, 3689797, 3943438, 4169970, 4372954, 4555438,
    4720038, 4869004],
   [3012448, 3320512, 3595792, 3842516, 4064320, 4264332, 4445246, 4609391, 4758774, 4895138, 5019990, 5134640,
    5240227, 5337744, 5428058]),
  -- d = 15
  ([0, 623724, 1173173, 1658325, 2087746, 2468793, 2807794, 3110192, 3380676, 3623291, 3841526, 4038397, 4216513,
    4378132, 4525215, 4659461],
   [2839373, 3119401, 3371700, 3599624, 3806082, 3993601, 4164381, 4320338, 4463142, 4594253, 4714946, 4826340,
    4929415, 5025032, 5113950, 5196835]),
  -- d = 16
  ([0, 559440, 1056471, 1498990, 1893840, 2246953, 2563475, 2847875, 3104036, 3335335, 3544713, 3734733, 3907631,
    4065358, 4209622, 4341915, 4463547],
   [2682393, 2937763, 3169510, 3380320, 3572545, 3748245, 3909229, 4057083, 4193203, 4318819, 4435014, 4542744,
    4642854, 4736091, 4823118, 4904524, 4980831]),
  -- d = 17
  ([0, 504121, 955382, 1360103, 1723806, 2051316, 2346853, 2614111, 2856324, 3076328, 3276613, 3459362, 3626497,
    3779706, 3920477, 4050122, 4169797, 4280525],
   [2539685, 2773299, 2986652, 3181915, 3361009, 3525624, 3677259, 3817236, 3946729, 4066777, 4178303, 4282128,
    4378980, 4469510, 4554298, 4633861, 4708662, 4779116]),
  -- d = 18
  ([0, 456247, 867390, 1238540, 1574192, 1878305, 2154366, 2405448, 2634264, 2843205, 3034388, 3209681, 3370738,
    3519025, 3655841, 3782336, 3899535, 4008347, 4109579],
   [2409638, 2623995, 2820862, 3002015, 3169031, 3323312, 3466104, 3598519, 3721548, 3836073, 3942884, 4042686,
    4136112, 4223728, 4306040, 4383506, 4456535, 4525495, 4590721]),
  -- d = 19
  ([0, 414594, 790439, 1131705, 1442084, 1724851, 1982906, 2218825, 2434893, 2633140, 2815370, 2983191, 3138030,
    3281162, 3413723, 3536724, 3651072, 3757576, 3856959, 3949869],
   [2290832, 2488087, 2670157, 2838503, 2994433, 3139116, 3273597, 3398816, 3515612, 3624739, 3726876, 3822632,
    3912554, 3997138, 4076828, 4152028, 4223099, 4290371, 4354141, 4414680]),
  -- d = 20
  ([0, 378171, 722839, 1037439, 1325027, 1588331, 1829782, 2051548, 2255569, 2443573, 2617109, 2777561, 2926168,
    3064041, 3192173, 3311459, 3422699, 3526614, 3623852, 3714994, 3800566],
   [2182023, 2364041, 2532802, 2689518, 2835281, 2971074, 3097778, 3216190, 3327027, 3430936, 3528501, 3620250,
    3706661, 3788165, 3865155, 3937985, 4006978, 4072427, 4134599, 4193736, 4250058]),
  -- d = 21
  ([0, 346167, 663198, 953942, 1220950, 1466508, 1692666, 1901264, 2093953, 2272215, 2437382, 2590653, 2733105,
    2865708, 2989337, 3104780, 3212748, 3313882, 3408762, 3497912, 3581807, 3660876],
   [2082121, 2250521, 2407285, 2553430, 2689873, 2817443, 2936890, 3048894, 3154068, 3252970, 3346107, 3433936,
    3516875, 3595303, 3669565, 3739976, 3806821, 3870363, 3930840, 3988470, 4043452, 4095971]),
  -- d = 22
  ([0, 317920, 610363, 879708, 1128100, 1357469, 1569554, 1765923, 1947989, 2117029, 2274194, 2420525, 2556963,
    2684358, 2803481, 2915028, 3019631, 3117862, 3210241, 3297240, 3379287, 3456771, 3530048],
   [1990171, 2146360, 2292289, 2428813, 2556708, 2676681, 2789370, 2895357, 2995174, 3089301, 3178177, 3262205,
    3341748, 3417140, 3488687, 3556666, 3621333, 3682921, 3741645, 3797700, 3851268, 3902513, 3951588])]

/-- Every row of `certTable` passes `certCheck`. -/
theorem certTable_check : ((List.range 21).all fun i =>
    certCheck (i + 2) (certTable.getD i ([], [])).1 (certTable.getD i ([], [])).2) = true := by
  decide +kernel

theorem hasCert_two {d : ℕ} (h2 : 2 ≤ d) (h22 : d ≤ 22) : HasCert 2 d := by
  have h := List.all_eq_true.1 certTable_check (d - 2) (List.mem_range.2 (by omega))
  rw [Nat.sub_add_cancel h2] at h
  exact hasCert_of_certCheck h

end StrongDesign.Local

end
