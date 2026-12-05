import OMAReductions.R_mo_212234_R1

/-! A sharp affine test on the BV domain-constant problem, MO 212234.
The iterated integrals use ordinary Lebesgue measure on the unit square. -/

namespace BV212234

open MeasureTheory intervalIntegral

theorem diagonal_slice (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, |x + y - 1|) = x ^ 2 - x + 1 / 2 := by
  let t := 1 - x
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hx.2]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hx.1]
  have hc : Continuous (fun y : ℝ => |x + y - 1|) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t 1)]
  have left : (∫ y in (0 : ℝ)..t, |x + y - 1|) = ∫ y in (0 : ℝ)..t, t-y := by
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le ht0] at hy
    change |x + y - 1| = t - y
    rw [abs_of_nonpos (by dsimp [t] at hy; linarith [hy.2])]
    dsimp [t]; ring
  have right : (∫ y in t..1, |x + y - 1|) = ∫ y in t..1, y - t := by
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le ht1] at hy
    change |x + y - 1| = y - t
    rw [abs_of_nonneg (by dsimp [t] at hy; linarith [hy.1])]
    dsimp [t]; ring
  rw [left, right, intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun y : ℝ => y)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun _ : ℝ => t)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
  simp [integral_id, intervalIntegral.integral_const, t]
  ring

theorem square_diagonal_l1 :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |x + y - 1|) = 1 / 3 := by
  have h : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |x + y - 1|) =
      ∫ x in (0 : ℝ)..1, x^2 - x + 1/2 := by
    apply integral_congr
    intro x hx
    apply diagonal_slice x
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hx
  rw [h, intervalIntegral.integral_add (f := fun x : ℝ => x^2-x) (g := fun _ : ℝ => 1/2)
      ((by fun_prop : Continuous (fun x : ℝ => x ^ 2 - x)).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_sub (f := fun x : ℝ => x^2) (g := fun x : ℝ => x)
      ((continuous_id.pow 2).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
  norm_num [integral_pow, integral_id, intervalIntegral.integral_const]

theorem square_affine_family (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |x - 1/2 + t * (y - 1/2)|) =
      1/4 + t^2/12 := by
  let a := fun y : ℝ => 1/2 + t*(y-1/2)
  have hc : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |x - 1/2 + t*(y-1/2)|) =
      ∫ y in (0 : ℝ)..1, t^2*y^2 - t^2*y + (1/4+t^2/4) := by
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
    have ha : a y ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [a]
      constructor <;> nlinarith [mul_nonneg ht.1 hy.1, mul_nonneg ht.1 (sub_nonneg.mpr hy.2),
        ht.2, hy.1, hy.2]
    calc
      _ = ∫ x in (0 : ℝ)..1, |a y + x - 1| := by
        apply integral_congr
        intro x _
        change |x - 1/2 + t*(y-1/2)| = |a y + x - 1|
        apply congrArg abs
        dsimp [a]
        ring
      _ = _ := by rw [diagonal_slice _ ha]; dsimp [a]; ring
  rw [hc, intervalIntegral.integral_add (f := fun y : ℝ => t^2*y^2-t^2*y)
        (g := fun _ : ℝ => 1/4+t^2/4)
        ((by fun_prop : Continuous (fun y : ℝ => t^2*y^2-t^2*y)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun y : ℝ => t^2*y^2) (g := fun y : ℝ => t^2*y)
        ((by fun_prop : Continuous (fun y : ℝ => t^2*y^2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun y : ℝ => t^2*y)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id, intervalIntegral.integral_const]
  ring

end BV212234

theorem OMA.solution : OMA.R_mo_212234_R1.H1 := by
  intro t ht
  exact BV212234.square_affine_family t ht
