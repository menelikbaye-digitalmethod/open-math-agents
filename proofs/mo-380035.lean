import OMAStatements.S_mo_380035

/-!
# mo-380035: the greedy algorithm for cutting disks fails, already for two disks

The region is the convex octagon `R = {|x| ≤ 2, |y| ≤ 1, 40|x| + 399|y| ≤ 401}`, scaled to area 1
(`Rg l`, with the scale `l` chosen by `exists_unit`). Since `40² + 399² = 401²`, its four slanted
sides are tangent to the unit circle.

* A disk `(c, r)` lies in `R` iff `|c₀| + r ≤ 2`, `|c₁| + r ≤ 1` and
  `40|c₀| + 399|c₁| + 401 r ≤ 401` (`ball_sub_Rg`, `Rg_of_ball_sub`).
* The third inequality gives `r ≤ 1`, with equality only at `c = 0`. So the first greedy disk is the
  unit disk at the origin (`canCut_zero_le`, `canCut_zero_eq`).
* A second disk must keep its centre at distance `≥ 1 + r` from the origin, inside
  `|c₀| ≤ 2 − r`, `|c₁| ≤ 1 − r`. Hence `(1 + r)² ≤ (2 − r)² + (1 − r)²`, and with `r ≤ 1` this
  gives `r ≤ 4/7` (`canCut_one_le`). Greedy takes off at most `π (1 + 16/49) = 65π/49`
  (`greedy_bound`).
* Greedy runs exist: the second step maximizes the radius over a compact set (`greedy_exists`).
* Two disks of radius `9/10` at `(±1, 0)` fit (`40 + 401 · 9/10 = 400.9 ≤ 401`) and take off
  `81π/50 > 65π/49` (`better_isCutting`, `better_takenOff`).
-/

namespace Sol380035

open MeasureTheory Set OMA.S_mo_380035

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)`. -/
def pt (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

/-! ### Shared helpers (proved here; use freely) -/

@[simp] lemma pt_apply_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]

@[simp] lemma pt_apply_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma eq_pt (x : E2) : x = pt (x 0) (x 1) := by
  ext i
  fin_cases i <;> simp [pt]

lemma dist_sq (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-! ### The region: `|x| ≤ 2l`, `|y| ≤ l`, `40|x| + 399|y| ≤ 401 l` (note `40² + 399² = 401²`) -/

/-- The convex octagon at scale `l`; its four slanted sides are tangent to the circle of radius `l`. -/
def Rg (l : ℝ) : Set E2 := {p | |p 0| ≤ 2 * l ∧ |p 1| ≤ l ∧ 40 * |p 0| + 399 * |p 1| ≤ 401 * l}

/-! ### Disks in the region (workers B and C) -/

/-- (worker B) A disk satisfying the three inequalities lies in the region. -/
lemma ball_sub_Rg {l : ℝ} {c : E2} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |c 0| + r ≤ 2 * l) (h1 : |c 1| + r ≤ l)
    (h2 : 40 * |c 0| + 399 * |c 1| + 401 * r ≤ 401 * l) :
    Metric.closedBall c r ⊆ Rg l := by
  intro p hp
  rw [Metric.mem_closedBall] at hp
  have hd := dist_sq p c
  have hdn : 0 ≤ dist p c := dist_nonneg
  have hsq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
    rw [← hd]; exact pow_le_pow_left₀ hdn hp 2
  have hu2 : |p 0 - c 0| ^ 2 = (p 0 - c 0) ^ 2 := sq_abs _
  have hv2 : |p 1 - c 1| ^ 2 = (p 1 - c 1) ^ 2 := sq_abs _
  have hau : 0 ≤ |p 0 - c 0| := abs_nonneg _
  have hav : 0 ≤ |p 1 - c 1| := abs_nonneg _
  have hU : |p 0 - c 0| ≤ r := by
    refine (pow_le_pow_iff_left₀ hau hr two_ne_zero).mp ?_
    nlinarith [sq_nonneg (p 1 - c 1)]
  have hV : |p 1 - c 1| ≤ r := by
    refine (pow_le_pow_iff_left₀ hav hr two_ne_zero).mp ?_
    nlinarith [sq_nonneg (p 0 - c 0)]
  have hW : 40 * |p 0 - c 0| + 399 * |p 1 - c 1| ≤ 401 * r := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    nlinarith [sq_nonneg (399 * |p 0 - c 0| - 40 * |p 1 - c 1|)]
  have t0 : |p 0| ≤ |c 0| + |p 0 - c 0| := by
    have h := abs_add_le (c 0) (p 0 - c 0)
    rwa [add_sub_cancel] at h
  have t1 : |p 1| ≤ |c 1| + |p 1 - c 1| := by
    have h := abs_add_le (c 1) (p 1 - c 1)
    rwa [add_sub_cancel] at h
  refine ⟨by linarith, by linarith, by linarith⟩

lemma sgn_exists (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * x = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg hx]⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_neg hx]⟩

lemma sgn_mul_le_abs {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) : s * x ≤ |x| := by
  rcases hs with rfl | rfl
  · rw [one_mul]; exact le_abs_self x
  · rw [neg_one_mul]; exact neg_le_abs x

lemma sgn_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma shift_mem_ball {c : E2} {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    pt (c 0 + a) (c 1 + b) ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall]
  have hd := dist_sq (pt (c 0 + a) (c 1 + b)) c
  simp only [pt_apply_zero, pt_apply_one, add_sub_cancel_left] at hd
  have hn := dist_nonneg (x := pt (c 0 + a) (c 1 + b)) (y := c)
  nlinarith

/-- (worker C) A disk in the region satisfies the three inequalities. -/
lemma Rg_of_ball_sub {l : ℝ} {c : E2} {r : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall c r ⊆ Rg l) :
    |c 0| + r ≤ 2 * l ∧ |c 1| + r ≤ l ∧ 40 * |c 0| + 399 * |c 1| + 401 * r ≤ 401 * l := by
  obtain ⟨s0, hs0, e0⟩ := sgn_exists (c 0)
  obtain ⟨s1, hs1, e1⟩ := sgn_exists (c 1)
  have q0 := sgn_sq hs0
  have q1 := sgn_sq hs1
  have m1 : pt (c 0 + s0 * r) (c 1 + 0) ∈ Rg l :=
    h (shift_mem_ball hr _ _ (by nlinarith))
  have m2 : pt (c 0 + 0) (c 1 + s1 * r) ∈ Rg l :=
    h (shift_mem_ball hr _ _ (by nlinarith))
  have m3 : pt (c 0 + s0 * (40 * r / 401)) (c 1 + s1 * (399 * r / 401)) ∈ Rg l :=
    h (shift_mem_ball hr _ _ (by nlinarith))
  have a1 : |c 0 + s0 * r| ≤ 2 * l := by
    have := m1.1
    simpa only [pt_apply_zero] using this
  have a2 : |c 1 + s1 * r| ≤ l := by
    have := m2.2.1
    simpa only [pt_apply_one] using this
  have a3 : 40 * |c 0 + s0 * (40 * r / 401)| + 399 * |c 1 + s1 * (399 * r / 401)| ≤ 401 * l := by
    have := m3.2.2
    simpa only [pt_apply_zero, pt_apply_one] using this
  have b1 := sgn_mul_le_abs hs0 (c 0 + s0 * r)
  have b2 := sgn_mul_le_abs hs1 (c 1 + s1 * r)
  have b3 := sgn_mul_le_abs hs0 (c 0 + s0 * (40 * r / 401))
  have b4 := sgn_mul_le_abs hs1 (c 1 + s1 * (399 * r / 401))
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-! ### The region is a convex body, and some scale has area one (worker A) -/

open scoped Pointwise

lemma Rg_isClosed (l : ℝ) : IsClosed (Rg l) := by
  have c0 : Continuous fun p : E2 => p 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun p : E2 => p 1 := PiLp.continuous_apply 2 _ 1
  have h1 : IsClosed {p : E2 | |p 0| ≤ 2 * l} := isClosed_le c0.abs continuous_const
  have h2 : IsClosed {p : E2 | |p 1| ≤ l} := isClosed_le c1.abs continuous_const
  have h3 : IsClosed {p : E2 | 40 * |p 0| + 399 * |p 1| ≤ 401 * l} :=
    isClosed_le ((c0.abs.const_mul 40).add (c1.abs.const_mul 399)) continuous_const
  exact h1.inter (h2.inter h3)

lemma Rg_sub_closedBall (l : ℝ) : Rg l ⊆ Metric.closedBall 0 (3 * |l|) := by
  intro p hp
  obtain ⟨h0, h1, -⟩ := hp
  rw [Metric.mem_closedBall]
  have hl : 0 ≤ l := (abs_nonneg _).trans h1
  have hd := dist_sq p 0
  simp only [PiLp.zero_apply, sub_zero] at hd
  rw [abs_of_nonneg hl]
  obtain ⟨a0, b0⟩ := abs_le.mp h0
  obtain ⟨a1, b1⟩ := abs_le.mp h1
  have hn : 0 ≤ dist p 0 := dist_nonneg
  nlinarith [mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr b0),
    mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1), mul_nonneg hl hl, mul_nonneg hn hl]

lemma Rg_isCompact (l : ℝ) : IsCompact (Rg l) := by
  exact Metric.isCompact_of_isClosed_isBounded (Rg_isClosed l)
    (Metric.isBounded_closedBall.subset (Rg_sub_closedBall l))

lemma Rg_convex (l : ℝ) : Convex ℝ (Rg l) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have e : ∀ i, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    intro i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have e0 := e 0
  have e1 := e 1
  have hab' : a * l + b * l = l := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx0 ha, mul_le_mul_of_nonneg_left hy0 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

lemma smul_mem_Rg {l : ℝ} (hl : 0 < l) (q : E2) : l • q ∈ Rg l ↔ q ∈ Rg 1 := by
  have e : ∀ i, |(l • q) i| = l * |q i| := by
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl]
  show (|(l • q) 0| ≤ 2 * l ∧ |(l • q) 1| ≤ l ∧ 40 * |(l • q) 0| + 399 * |(l • q) 1| ≤ 401 * l) ↔
    (|q 0| ≤ 2 * 1 ∧ |q 1| ≤ 1 ∧ 40 * |q 0| + 399 * |q 1| ≤ 401 * 1)
  rw [e 0, e 1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma Rg_eq_smul {l : ℝ} (hl : 0 < l) : Rg l = l • Rg 1 := by
  ext p
  rw [Set.mem_smul_set]
  constructor
  · intro hp
    refine ⟨l⁻¹ • p, ?_, smul_inv_smul₀ hl.ne' p⟩
    rw [← smul_mem_Rg hl, smul_inv_smul₀ hl.ne' p]
    exact hp
  · rintro ⟨y, hy, rfl⟩
    exact (smul_mem_Rg hl y).mpr hy

lemma exists_unit : ∃ l : ℝ, 0 < l ∧ volume (Rg l) = 1 := by
  have hsub : Metric.closedBall (0 : E2) 1 ⊆ Rg 1 :=
    ball_sub_Rg zero_le_one (by norm_num) (by norm_num) (by norm_num)
  have hv0 : volume (Rg 1) ≠ 0 :=
    ((Metric.measure_closedBall_pos volume (0 : E2) one_pos).trans_le (measure_mono hsub)).ne'
  have hvt : volume (Rg 1) ≠ ⊤ := (Rg_isCompact 1).measure_lt_top.ne
  have ht : 0 < (volume (Rg 1)).toReal := ENNReal.toReal_pos hv0 hvt
  have hl : (0 : ℝ) < 1 / Real.sqrt (volume (Rg 1)).toReal :=
    one_div_pos.mpr (Real.sqrt_pos.mpr ht)
  refine ⟨1 / Real.sqrt (volume (Rg 1)).toReal, hl, ?_⟩
  rw [Rg_eq_smul hl, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hl _),
    div_pow, one_pow, Real.sq_sqrt ht.le]
  calc ENNReal.ofReal (1 / (volume (Rg 1)).toReal) * volume (Rg 1)
      = ENNReal.ofReal (1 / (volume (Rg 1)).toReal) * ENNReal.ofReal (volume (Rg 1)).toReal := by
        rw [ENNReal.ofReal_toReal hvt]
    _ = ENNReal.ofReal (1 / (volume (Rg 1)).toReal * (volume (Rg 1)).toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = 1 := by rw [one_div_mul_cancel ht.ne', ENNReal.ofReal_one]

/-! ### What the greedy algorithm can do (worker D) -/

lemma canCut_zero {l : ℝ} (hl : 0 < l) (cs : ℕ → E2) (rs : ℕ → ℝ) :
    CanCut (Rg l) cs rs 0 0 l := by
  refine ⟨hl, ball_sub_Rg hl.le ?_ ?_ ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · simp only [PiLp.zero_apply, abs_zero]; linarith
  · simp only [PiLp.zero_apply, abs_zero]; linarith
  · simp only [PiLp.zero_apply, abs_zero]; linarith

lemma canCut_zero_le {l : ℝ} (hl : 0 < l) {cs : ℕ → E2} {rs : ℕ → ℝ} {c : E2} {r : ℝ}
    (h : CanCut (Rg l) cs rs 0 c r) : r ≤ l := by
  obtain ⟨hr, hsub, -⟩ := h
  obtain ⟨-, h1, -⟩ := Rg_of_ball_sub hr.le hsub
  have _ := hl
  linarith [abs_nonneg (c 1)]

lemma canCut_zero_eq {l : ℝ} (hl : 0 < l) {cs : ℕ → E2} {rs : ℕ → ℝ} {c : E2}
    (h : CanCut (Rg l) cs rs 0 c l) : c = 0 := by
  obtain ⟨hr, hsub, -⟩ := h
  obtain ⟨-, -, h2⟩ := Rg_of_ball_sub hr.le hsub
  have _ := hl
  have n0 := abs_nonneg (c 0)
  have n1 := abs_nonneg (c 1)
  have e0 : c 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) n0)
  have e1 : c 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) n1)
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1

lemma canCut_one_le {l : ℝ} (hl : 0 < l) {cs : ℕ → E2} {rs : ℕ → ℝ} {c : E2} {r : ℝ}
    (hc0 : cs 0 = 0) (hr0 : rs 0 = l) (h : CanCut (Rg l) cs rs 1 c r) : r ≤ 4 * l / 7 := by
  obtain ⟨hr, hsub, hd⟩ := h
  have hd0 := hd 0 (by norm_num)
  rw [hc0, hr0] at hd0
  obtain ⟨h0, h1, -⟩ := Rg_of_ball_sub hr.le hsub
  have hsq := dist_sq 0 c
  simp only [PiLp.zero_apply, zero_sub, neg_sq] at hsq
  have e1 : (l + r) ^ 2 ≤ dist (0 : E2) c ^ 2 := pow_le_pow_left₀ (by linarith) hd0 2
  have a0 : c 0 ^ 2 ≤ (2 * l - r) ^ 2 := by
    rw [← sq_abs (c 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have a1 : c 1 ^ 2 ≤ (l - r) ^ 2 := by
    rw [← sq_abs (c 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hrl : r ≤ l := by linarith [abs_nonneg (c 1)]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrl)]

lemma greedy_bound {l : ℝ} (hl : 0 < l) {cs : ℕ → E2} {rs : ℕ → ℝ}
    (h : IsGreedyRun (Rg l) 2 cs rs) : takenOff 2 rs ≤ Real.pi * (65 / 49) * l ^ 2 := by
  have h0 := h 0 (by norm_num)
  have hrs0 : rs 0 = l :=
    le_antisymm (canCut_zero_le hl h0.1) (h0.2 0 l (canCut_zero hl cs rs))
  have h0' := h0.1
  rw [hrs0] at h0'
  have hc0 : cs 0 = 0 := canCut_zero_eq hl h0'
  have h1 := h 1 (by norm_num)
  have hb := canCut_one_le hl hc0 hrs0 h1.1
  have hp := h1.1.1
  simp only [takenOff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hrs0]
  have hs : rs 1 ^ 2 ≤ (4 * l / 7) ^ 2 := pow_le_pow_left₀ hp.le hb 2
  have hm := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  nlinarith [Real.pi_pos]

/-! ### A greedy run of length two exists (worker E) -/

/-- The pairs `(c, r)` of disks cuttable after the disk `(0, l)`, with `r ≥ 0` allowed. -/
def greedyT (l : ℝ) : Set (E2 × ℝ) :=
  {q | 0 ≤ q.2 ∧ |q.1 0| + q.2 ≤ 2 * l ∧ |q.1 1| + q.2 ≤ l ∧
    40 * |q.1 0| + 399 * |q.1 1| + 401 * q.2 ≤ 401 * l ∧ l + q.2 ≤ dist 0 q.1}

lemma greedyT_isClosed (l : ℝ) : IsClosed (greedyT l) := by
  have hx : Continuous fun q : E2 × ℝ => q.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have hy : Continuous fun q : E2 × ℝ => q.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_fst
  have hd : Continuous fun q : E2 × ℝ => dist (0 : E2) q.1 :=
    continuous_const.dist continuous_fst
  unfold greedyT
  simp only [Set.ofPred_and]
  refine IsClosed.inter (isClosed_le continuous_const continuous_snd) ?_
  refine IsClosed.inter (isClosed_le (hx.abs.add continuous_snd) continuous_const) ?_
  refine IsClosed.inter (isClosed_le (hy.abs.add continuous_snd) continuous_const) ?_
  refine IsClosed.inter (isClosed_le ?_ continuous_const) ?_
  · exact ((continuous_const.mul hx.abs).add (continuous_const.mul hy.abs)).add
      (continuous_const.mul continuous_snd)
  · exact isClosed_le (continuous_const.add continuous_snd) hd

lemma greedyT_isBounded {l : ℝ} (hl : 0 < l) : Bornology.IsBounded (greedyT l) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨3 * l, fun q hq => ?_⟩
  obtain ⟨h0, h1, h2, _, _⟩ := hq
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.fst_zero, Prod.snd_zero]
  have ha0 := abs_nonneg (q.1 0)
  have ha1 := abs_nonneg (q.1 1)
  constructor
  · have hsq := dist_sq q.1 0
    have hdn := dist_nonneg (x := q.1) (y := 0)
    simp only [PiLp.zero_apply, sub_zero] at hsq
    have e0 : (q.1 0) ^ 2 = |q.1 0| ^ 2 := (sq_abs _).symm
    have e1 : (q.1 1) ^ 2 = |q.1 1| ^ 2 := (sq_abs _).symm
    nlinarith
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith

lemma greedyT_isCompact {l : ℝ} (hl : 0 < l) : IsCompact (greedyT l) :=
  Metric.isCompact_of_isClosed_isBounded (greedyT_isClosed l) (greedyT_isBounded hl)

lemma greedyT_mem {l : ℝ} (hl : 0 < l) : (pt (3 * l / 2) 0, l / 4) ∈ greedyT l := by
  have hsq := dist_sq (0 : E2) (pt (3 * l / 2) 0)
  have hdn := dist_nonneg (x := (0 : E2)) (y := pt (3 * l / 2) 0)
  simp only [PiLp.zero_apply, pt_apply_zero, pt_apply_one, sub_zero, zero_sub] at hsq
  have habs : |3 * l / 2| = 3 * l / 2 := abs_of_pos (by positivity)
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [pt_apply_zero, habs]; linarith
  · simp only [pt_apply_one, abs_zero]; linarith
  · simp only [pt_apply_zero, pt_apply_one, habs, abs_zero]; linarith
  · nlinarith

lemma greedy_exists {l : ℝ} (hl : 0 < l) : ∃ cs rs, IsGreedyRun (Rg l) 2 cs rs := by
  obtain ⟨q, hqT, hmax⟩ :=
    (greedyT_isCompact hl).exists_isMaxOn ⟨_, greedyT_mem hl⟩ continuous_snd.continuousOn
  have hq4 : l / 4 ≤ q.2 := hmax (greedyT_mem hl)
  refine ⟨fun k => if k = 0 then 0 else q.1, fun k => if k = 0 then l else q.2, ?_⟩
  intro k hk
  interval_cases k
  · refine ⟨?_, ?_⟩
    · simpa using canCut_zero hl (fun k => if k = 0 then 0 else q.1)
        (fun k => if k = 0 then l else q.2)
    · intro c r h
      simpa using canCut_zero_le hl h
  · obtain ⟨h0, h1, h2, h3, h4⟩ := hqT
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [one_ne_zero, if_false]; linarith
    · simp only [one_ne_zero, if_false]; exact ball_sub_Rg h0 h1 h2 h3
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using h4
    · rintro c r ⟨hr, hsub, hdist⟩
      have hR := Rg_of_ball_sub hr.le hsub
      have hd := hdist 0 (by norm_num)
      simp only [if_true] at hd
      have hcT : (c, r) ∈ greedyT l := ⟨hr.le, hR.1, hR.2.1, hR.2.2, hd⟩
      simpa using hmax hcT

/-! ### A better cutting: two disks of radius `9l/10` at `(±l, 0)` (worker F) -/

/-- Centres of the better cutting. -/
def bcs (l : ℝ) (k : ℕ) : E2 := if k = 0 then pt (-l) 0 else pt l 0

/-- Radii of the better cutting. -/
def brs (l : ℝ) (_k : ℕ) : ℝ := 9 * l / 10

lemma better_isCutting {l : ℝ} (hl : 0 < l) : IsCutting (Rg l) 2 (bcs l) (brs l) := by
  intro k hk
  have hr : (0:ℝ) ≤ 9 * l / 10 := by positivity
  have hr' : (0:ℝ) < 9 * l / 10 := by positivity
  have e0 : bcs l 0 = pt (-l) 0 := if_pos rfl
  have e1 : bcs l 1 = pt l 0 := if_neg one_ne_zero
  interval_cases k
  · refine ⟨hr', ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [e0]
    simp only [brs]
    apply ball_sub_Rg hr
    · simp [abs_of_pos hl]; linarith
    · simp; linarith
    · simp [abs_of_pos hl]; linarith
  · refine ⟨hr', ?_, ?_⟩
    · rw [e1]
      simp only [brs]
      apply ball_sub_Rg hr
      · simp [abs_of_pos hl]; linarith
      · simp; linarith
      · simp [abs_of_pos hl]; linarith
    · intro i hi
      interval_cases i
      rw [e0, e1]
      simp only [brs]
      have h := dist_sq (pt (-l) 0) (pt l 0)
      simp only [pt_apply_zero, pt_apply_one] at h
      have hd := dist_nonneg (x := pt (-l) 0) (y := pt l 0)
      nlinarith

lemma better_takenOff (l : ℝ) : takenOff 2 (brs l) = Real.pi * (81 / 50) * l ^ 2 := by
  simp only [takenOff, Finset.sum_range_succ, Finset.sum_range_zero, brs]
  ring

end

end Sol380035

open Sol380035 in
theorem OMA.solution : type_of% @OMA.S_mo_380035.main := by
  obtain ⟨l, hl, hvol⟩ := exists_unit
  refine ⟨Rg l, Rg_isCompact l, Rg_convex l, hvol, 2, greedy_exists hl, bcs l, brs l,
    better_isCutting hl, fun cs rs hG => ?_⟩
  have h1 := greedy_bound hl hG
  rw [better_takenOff]
  have hl2 : 0 < l ^ 2 := by positivity
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos hl2]
