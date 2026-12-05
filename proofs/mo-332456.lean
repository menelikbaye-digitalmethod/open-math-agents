import OMAStatements.S_mo_332456

/-
Disproof of mo-332456 (continuity of the argmin map). The instance is n = 2, m = 1,
g x = (x 0 - 1)^2 + (x 1)^2, A p = [-p^2, 1], b p = 1, box [0,1]^2.
The constraint -p^2 x0 + x1 = 1 with x1 <= 1 and x0 >= 0 forces x1 = 1 and p^2 x0 = 0:
the feasible set is the single point (0,1) for p <> 0 and the segment [0,1] x {1} for p = 0,
where the minimiser of g is (1,1). So the argmin map jumps at p = 0.
-/

namespace OMA.P_mo_332456

open OMA.S_mo_332456 Filter Topology

/-- Objective of the instance: `g x = (x 0 - 1)^2 + (x 1)^2` on `ℝ^2`. -/
def g0 (x : Fin 2 → ℝ) : ℝ := (x 0 - 1) ^ 2 + (x 1) ^ 2

/-- Constraint matrix `A(p) = [-p^2, 1]` (a `1 × 2` matrix of rank one). -/
def A0 (p : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![-p ^ 2, 1]

/-- Right-hand side `b(p) = 1`. -/
def b0 (_ : ℝ) : Fin 1 → ℝ := fun _ => 1

/-- Lower bound `x_min = (0, 0)`. -/
def xmin0 : Fin 2 → ℝ := fun _ => 0

/-- Upper bound `x_max = (1, 1)`. -/
def xmax0 : Fin 2 → ℝ := fun _ => 1

/-- The argmin map: `(1, 1)` at `p = 0` and `(0, 1)` for `p ≠ 0`. -/
noncomputable def s0 (p : ℝ) : Fin 2 → ℝ := if p = 0 then ![1, 1] else ![0, 1]

theorem g0_strict : StrictConvexOn ℝ Set.univ g0 := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hne : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have h1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    apply hxy
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have key : a • g0 x + (1 - a) • g0 y - g0 (a • x + (1 - a) • y) =
      a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpos : 0 < a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have : 0 < a * (1 - a) := mul_pos ha hb
    positivity
  linarith

theorem g0_contDiff : ContDiff ℝ 1 g0 := by
  unfold g0
  fun_prop

theorem A0_rank (p : ℝ) : (A0 p).rank = 1 := by
  have hsurj : Function.Surjective (A0 p).mulVecLin := by
    intro v
    refine ⟨![0, v 0], ?_⟩
    funext i
    fin_cases i
    simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold Matrix.rank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  simp

theorem A0_entries : ∀ i j, ContDiff ℝ 1 fun p => A0 p i j := by
  intro i j
  fin_cases i
  fin_cases j <;> simp [A0] <;> fun_prop

theorem b0_entries : ∀ i, ContDiff ℝ 1 fun p => b0 p i := by
  intro i
  exact contDiff_const

theorem mem_feasible_iff (p : ℝ) (x : Fin 2 → ℝ) :
    x ∈ feasibleSet (A0 p) (b0 p) xmin0 xmax0 ↔
      -p ^ 2 * x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  have hmv : (A0 p).mulVec x = b0 p ↔ -p ^ 2 * x 0 + x 1 = 1 := by
    constructor
    · intro h
      have e := congrFun h 0
      simpa [A0, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e
    · intro h
      funext i
      fin_cases i
      simpa [A0, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hle : xmin0 ≤ x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
    simp [Pi.le_def, xmin0, Fin.forall_fin_two]
  have hge : x ≤ xmax0 ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 := by
    simp [Pi.le_def, xmax0, Fin.forall_fin_two]
  show (A0 p).mulVec x = b0 p ∧ xmin0 ≤ x ∧ x ≤ xmax0 ↔ _
  rw [hmv, hle, hge]
  tauto

theorem s0_mem (p : ℝ) : s0 p ∈ feasibleSet (A0 p) (b0 p) xmin0 xmax0 := by
  rw [mem_feasible_iff]
  by_cases hp : p = 0
  · subst hp
    simp [s0]
  · simp [s0, hp]

theorem s0_min (p : ℝ) : IsMinOn g0 (feasibleSet (A0 p) (b0 p) xmin0 xmax0) (s0 p) := by
  rw [isMinOn_iff]
  intro x hx
  rw [mem_feasible_iff] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  by_cases hp : p = 0
  · subst hp
    have hx1 : x 1 = 1 := by simpa using h1
    simp only [s0, g0, if_true, hx1]
    simp
    nlinarith [sq_nonneg (x 0 - 1)]
  · have hp2 : 0 < p ^ 2 := by positivity
    have hx0 : x 0 = 0 := by nlinarith [mul_nonneg hp2.le h2]
    have hx1 : x 1 = 1 := by nlinarith
    simp [s0, g0, hp, hx0, hx1]

theorem s0_not_continuous : ¬ Continuous s0 := by
  intro h
  have h0 : Continuous fun p => s0 p 0 := (continuous_apply 0).comp h
  have h1 : Tendsto (fun p => s0 p 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h0' : Tendsto (fun p => s0 p 0) (𝓝 0) (𝓝 (s0 0 0)) := h0.tendsto 0
    have e : s0 0 0 = 1 := by simp [s0]
    rw [e] at h0'
    exact h0'.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p => s0 p 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [s0, show p ≠ 0 from hp]
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

/-- Control for the omitted hypothesis A.1b: the objective of the instance is `C^2`. -/
theorem controls_smooth : ContDiff ℝ 2 g0 := by
  unfold g0
  fun_prop

/-- Control for the omitted hypothesis A.1b: the objective of the instance is strongly convex
(modulus `2`, for the sup norm of `ℝ^2`), as a sum of squares. -/
theorem controls_strongly_convex : StrongConvexOn Set.univ 2 g0 := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : a • g0 x + (1 - a) • g0 y - g0 (a • x + (1 - a) • y) =
      a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsq : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by positivity
  have hnorm : ‖x - y‖ ≤ Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 1 - y 1)])
    · simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 0 - y 0)])
  have hnorm2 : ‖x - y‖ ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    calc ‖x - y‖ ^ 2 ≤ (Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) ^ 2 := by
          gcongr
      _ = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := Real.sq_sqrt hsq
  have hab0 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
  have := mul_le_mul_of_nonneg_left hnorm2 hab0
  simp only [smul_eq_mul] at key ⊢
  nlinarith

/-- Controls: the data of the instance, evaluated. -/
theorem controls :
    s0 0 = ![1, 1] ∧ s0 1 = ![0, 1] ∧ g0 ![1, 1] = 1 ∧ g0 ![0, 1] = 2 ∧
      (A0 3) 0 0 = -9 ∧ (A0 3) 0 1 = 1 := by
  refine ⟨by simp [s0], by simp [s0], by simp [g0], by norm_num [g0], by norm_num [A0], by simp [A0]⟩

end OMA.P_mo_332456

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332456.main) := by
  intro h
  exact OMA.P_mo_332456.s0_not_continuous
    (h 2 1 OMA.P_mo_332456.g0 OMA.P_mo_332456.A0 OMA.P_mo_332456.b0 OMA.P_mo_332456.xmin0
      OMA.P_mo_332456.xmax0 OMA.P_mo_332456.s0
      ⟨OMA.P_mo_332456.g0_strict, OMA.P_mo_332456.g0_contDiff⟩ OMA.P_mo_332456.A0_rank
      ⟨OMA.P_mo_332456.A0_entries, OMA.P_mo_332456.b0_entries⟩
      (fun p => ⟨OMA.P_mo_332456.s0 p, OMA.P_mo_332456.s0_mem p⟩)
      (fun p => ⟨OMA.P_mo_332456.s0_mem p, OMA.P_mo_332456.s0_min p⟩))
