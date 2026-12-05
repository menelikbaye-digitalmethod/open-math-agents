import OMAStatements.S_mo_158458
import Mathlib
open OMA.S_mo_158458 Metric MeasureTheory
private theorem disk_shadow (K : Set Space) (hK : K ⊆ closedBall 0 1)
    (hs : ∀ x : Space, ‖x‖ = 1 → x ∈ K) (f : Space ≃ₗᵢ[ℝ] Space) :
    (project ∘ f) '' K = closedBall 0 1 := by
  ext y
  have n3 (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have n2 (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := hK hx
    rw [mem_closedBall, dist_zero_right] at h ⊢
    have e := n2 (project (f x))
    change ‖project (f x)‖ ^ 2 = f x 0 ^ 2 + f x 1 ^ 2 at e
    have t := n3 (f x)
    rw [f.norm_map] at t
    change ‖project (f x)‖ ≤ 1
    nlinarith [norm_nonneg x, sq_nonneg (f x 2)]
  · intro hy
    rw [mem_closedBall, dist_zero_right] at hy
    let z := Real.sqrt (1 - ‖y‖ ^ 2)
    have hz : z ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
    let v : Space := WithLp.toLp 2 ![y 0, y 1, z]
    have hv := n3 v
    change ‖v‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + z ^ 2 at hv
    have hv' : ‖v‖ = 1 := by nlinarith [n2 y, norm_nonneg v]
    refine ⟨f.symm v, hs _ (by simpa using hv'), ?_⟩
    simp only [Function.comp_apply, f.apply_symm_apply]
    ext i
    fin_cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_158458.main := by
  let p : Space := EuclideanSpace.single 0 (1/4 : ℝ)
  have hp : ‖p‖ = 1/4 := by norm_num [p, EuclideanSpace.norm_single, Real.norm_eq_abs]
  let K : Set Space := closedBall 0 1 \ ball p (1/8)
  have hs (x : Space) (hx : ‖x‖ = 1) : x ∈ K := by
    constructor
    · simpa [mem_closedBall, hx]
    · intro h
      have t := dist_triangle x p 0
      rw [dist_zero_right, dist_zero_right, hp, hx] at t
      change dist x p < 1/8 at h
      linarith
  refine ⟨K, (isCompact_closedBall _ _).diff isOpen_ball, ?_, ?_, volume (closedBall (0 : Plane) 1), ?_, ?_, ?_⟩
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (ball_mem_nhds (0 : Space) (show (0:ℝ)<1/16 by norm_num))
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    refine ⟨by simpa [mem_closedBall] using (show ‖x‖ ≤ 1 by linarith), ?_⟩
    intro h
    have t := dist_triangle p x 0
    rw [dist_zero_right, dist_zero_right, hp, dist_comm p x] at t
    change dist x p < 1/8 at h
    linarith
  · intro c r eq
    have cv : Convex ℝ K := eq ▸ convex_closedBall c r
    let v : Space := EuclideanSpace.single 0 (1:ℝ)
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_single]
    have h := cv (hs v hv) (hs (-v) (by simpa using hv)) (show (0:ℝ) ≤ 5/8 by norm_num) (show (0:ℝ) ≤ 3/8 by norm_num) (by norm_num)
    have e : (5/8 : ℝ) • v + (3/8 : ℝ) • -v = p := by
      ext i
      fin_cases i <;> norm_num [v,p,EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply]
    rw [e] at h
    exact h.2 (mem_ball_self (by norm_num))
  · exact Metric.measure_closedBall_pos _ _ (by norm_num)
  · exact (isCompact_closedBall _ _).measure_lt_top
  · intro f
    rw [disk_shadow K (fun _ h => h.1) hs f]
