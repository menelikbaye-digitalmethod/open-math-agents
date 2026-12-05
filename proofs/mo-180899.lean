import OMAStatements.S_mo_180899
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180899.main) := by
  intro h
  have hcv (s : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fun l : ℝ => (s + l)^2) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have hsq : 0 ≤ a * b * (x-y)^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have he : a * (s+x)^2 + b * (s+y)^2 - (s+(a*x+b*y))^2 = a*b*(x-y)^2 := by
      rw [show b = 1 - a by linarith]
      ring
    linarith
  obtain ⟨u, hu⟩ := h 0 (fun s l => (s+l)^2) (fun _ => 0)
    ((contDiff_fst.add contDiff_snd).pow 2) contDiff_const hcv
  obtain ⟨_, hobs, hc, _⟩ := hu 1 one_pos
  let d : ℝ := deriv (u 0) 1
  let w : ℝ → ℝ := fun s => u s 1 + d * |s - 0|
  change ConcaveOn ℝ Set.univ w at hc
  obtain ⟨_, hc⟩ := hc
  let R : ℝ := |w 0| + |d| + 2
  have hp : 0 < R := by dsimp [R]; positivity
  have hmid := @hc (-R) (Set.mem_univ _) R (Set.mem_univ _)
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1/2 : ℝ) • (-R) + (1/2 : ℝ) • R = 0 := by simp only [smul_eq_mul]; ring
  rw [hzero] at hmid
  simp only [smul_eq_mul] at hmid
  have hlo : (-R+1)^2 + d * R ≤ w (-R) := by
    simpa only [w, sub_zero, abs_neg, abs_of_pos hp] using
      add_le_add_left (hobs (-R)) (d * R)
  have hhi : (R+1)^2 + d * R ≤ w R := by
    simpa only [w, sub_zero, abs_of_pos hp] using
      add_le_add_left (hobs R) (d * R)
  have hd := mul_le_mul_of_nonneg_right (neg_abs_le d) hp.le
  have hR : R = |w 0| + |d| + 2 := rfl
  have hm := congrArg (fun x : ℝ => x * R) hR
  change R * R = (|w 0| + |d| + 2) * R at hm
  have hn : 0 ≤ |w 0| * (R-1) := by
    apply mul_nonneg (abs_nonneg _)
    linarith only [hR, abs_nonneg (w 0), abs_nonneg d]
  nlinarith only [hmid, hlo, hhi, hd, hm, hn, hp, le_abs_self (w 0)]
