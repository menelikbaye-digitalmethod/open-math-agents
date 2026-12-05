import OMAStatements.S_mo_195117
import Mathlib
open MeasureTheory Set OMA.S_mo_195117
noncomputable section
private abbrev q := Q (1/4) 1 1
private def f (s : ℝ) := -expNegInvGlue (1/4-s)
private abbrev u := f ∘ q
private lemma hs : tsupport u ⊆ {x | q x ≤ 1/4} := by
  apply closure_minimal _ (isClosed_le (by unfold q Q; fun_prop) continuous_const)
  intro x hx
  change q x ≤ 1/4
  by_contra! hn
  apply hx
  change -expNegInvGlue (1/4-q x) = 0
  rw [expNegInvGlue.zero_of_nonpos (by linarith : 1/4-q x ≤ 0),neg_zero]
private lemma bounds {y : E} (h : q y ≤ 1/4) : |y.1| ≤ 1 ∧ |y.2.1| ≤ 1 ∧ |y.2.2| ≤ 1 := by
  unfold q Q at h
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2.1]
private lemma hc : HasCompactSupport u := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc ((-1,-1,-1):E) (1,1,1)) isCompact_Icc
  intro y hy
  obtain ⟨h,i,j⟩ := bounds (hs (subset_closure hy))
  exact ⟨⟨(abs_le.mp h).1,(abs_le.mp i).1,(abs_le.mp j).1⟩,⟨(abs_le.mp h).2,(abs_le.mp i).2,(abs_le.mp j).2⟩⟩
private lemma smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) u := by
  unfold u f q Q
  exact (expNegInvGlue.contDiff.comp (by fun_prop)).neg
private def g (x y : E) := u y / Real.sqrt (max 1 (D x y))
private lemma cg (x : E) : Continuous (g x) := by
  apply smooth.continuous.div
  · unfold D; fun_prop
  · intro y; exact ne_of_gt (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left ..)))
private lemma kg (x : E) : HasCompactSupport (g x) := by
  apply hc.mono'
  intro y hy
  apply subset_closure
  contrapose! hy
  simp_all [g,Function.mem_support]
private lemma compareV (p : E) (hp : ∀ y, q y ≤ 1/4 → 1 ≤ D (0,10,0) y ∧ D (0,10,0) y < D p y) : V u (0,10,0) < V u p := by
  let m : E := (0,10,0)
  have eqv (x : E) (hh : ∀ y, q y ≤ 1/4 → 1 ≤ D x y) : V u x = ∫ y, g x y := by
    apply integral_congr_ae; filter_upwards with y
    by_cases h : u y = 0
    · change u y / Real.sqrt (D x y) = u y / Real.sqrt (max 1 (D x y))
      rw [h, zero_div, zero_div]
    · simp [g, max_eq_right (hh y (hs (subset_closure h)))]
  rw [eqv _ (fun y h => (hp y h).1),eqv _ (fun y h => (hp y h).1.trans (hp y h).2.le)]
  have pos (y : E) (hy : u y ≠ 0) : 0 < g p y - g m y := by
    obtain ⟨a,b⟩ := hp y (hs (subset_closure hy))
    have hu : u y < 0 := lt_of_le_of_ne (neg_nonpos.mpr (expNegInvGlue.nonneg _)) hy
    simp only [g,m,max_eq_right a,max_eq_right (a.trans b.le),sub_pos]
    exact (div_lt_div_iff₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))).2 (mul_lt_mul_of_neg_left (Real.sqrt_lt_sqrt (by linarith) b) hu)
  have z : u (0:E) ≠ 0 := by norm_num [u,f,q,Q,ne_of_gt (expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/4))]
  have nn : 0 ≤ g p - g m := by
    intro y; change 0 ≤ g p y - g m y
    by_cases h : u y = 0
    · change u y / Real.sqrt (max 1 (D p y)) - u y / Real.sqrt (max 1 (D m y)) ≥ 0
      rw [h,zero_div,zero_div]; norm_num
    · exact (pos y h).le
  have H := ((cg p).sub (cg m)).integral_pos_of_hasCompactSupport_nonneg_nonzero ((kg p).sub (kg m)) nn (ne_of_gt (pos 0 z)) (μ := volume)
  change 0 < ∫ y, g p y - g m y at H
  rw [integral_sub ((cg p).integrable_of_hasCompactSupport (kg p)) ((cg m).integrable_of_hasCompactSupport (kg m)),sub_pos] at H
  exact H
private lemma far (r s : ℝ) (hr : r = 20 ∨ r = -20) : V u (0,10,0) < V u (r,s,0) := by
  apply compareV; intro y h
  obtain ⟨i,j,k⟩ := bounds h
  rw [abs_le] at i j k
  unfold D; dsimp
  rcases hr with rfl|rfl <;> constructor <;> nlinarith [sq_nonneg y.1,sq_nonneg y.2.2,sq_nonneg (s-y.2.1),mul_nonneg (by linarith : 0 ≤ 1-y.2.1) (by linarith : 0 ≤ 1+y.2.1)]
theorem OMA.solution : type_of% @OMA.S_mo_195117.main := by
  have sub : tsupport u ⊆ {x | q x < 1} := by
    intro x hx
    exact lt_of_le_of_lt (show q x ≤ 1/4 from hs hx) (by norm_num : (1:ℝ)/4 < 1)
  refine ⟨1/4,1,1,f,u,⟨by norm_num,zero_lt_one,zero_lt_one,rfl,smooth,hc,sub⟩,⟨(0,10,0),(20,0,0),by norm_num [Q],(far 20 0 (Or.inl rfl)).ne⟩,?_⟩
  let t := min (V u (20,10,0)) (V u (-20,10,0))
  refine ⟨t, fun cv => ?_⟩
  have h1 : t ≤ V u (20,10,0) := min_le_left _ _
  have h2 : t ≤ V u (-20,10,0) := min_le_right _ _
  have A := cv (x := ((20,10,0):E)) (y := ((-20,10,0):E)) h1 h2 (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have e : (1/2:ℝ) • ((20,10,0):E) + (1/2:ℝ) • ((-20,10,0):E) = (0,10,0) := by norm_num [Prod.smul_mk,Prod.mk_add_mk]
  rw [e] at A
  exact (not_le_of_gt (lt_min (far 20 10 (Or.inl rfl)) (far (-20) 10 (Or.inr rfl)))) A
end
