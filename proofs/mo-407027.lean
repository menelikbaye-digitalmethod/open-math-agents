import OMAStatements.S_mo_407027
import Mathlib
open OMA.S_mo_407027

theorem OMA.solution : type_of% @OMA.S_mo_407027.main := by
  intro k x y hy hs
  let i (n : ℕ) : Cosets := ⟨((n : ℤ) + 1, 1), 1, 0, by simp⟩
  have hi : Function.Injective i := by
    intro m n h
    have h' := congrArg (fun p : Cosets => p.val.1) h
    change (m : ℤ) + 1 = (n : ℤ) + 1 at h'
    exact_mod_cast (add_right_cancel h')
  let D := (|x| + 1)^2 + y^2
  let E := Real.exp (-4 * Real.pi * |k| * (1 / y))
  let C := (Real.sqrt y / Real.sqrt D) * E
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : ∀ n : ℕ, C / ((n : ℝ) + 1) ≤
      (fun p : Cosets =>
        let t := y / (((p.val.1 : ℝ) * x + (p.val.2 : ℝ)) ^ 2 + ((p.val.1 : ℝ) * y) ^ 2)
        Real.sqrt t * Real.exp (-4 * Real.pi * k * t)) (i n) := by
    intro n
    dsimp [i]
    push_cast
    let a : ℝ := (n : ℝ) + 1
    let d : ℝ := (a*x+1)^2 + (a*y)^2
    change C / a ≤ Real.sqrt (y/d) * Real.exp (-4 * Real.pi * k * (y/d))
    have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha' : 0 < a := by linarith
    have hd : 0 < d := by dsimp [d]; positivity
    have hlow : y^2 ≤ d := by
      have h : y ≤ a*y := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hy.le]
      dsimp [d]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a*y+y by positivity), sq_nonneg (a*x+1)]
    have hab : |a*x+1| ≤ a*(|x|+1) := by
      calc
        _ ≤ |a*x| + |(1:ℝ)| := abs_add_le ..
        _ ≤ _ := by rw [abs_mul, abs_of_pos ha', abs_one]; nlinarith
    have hup : d ≤ (Real.sqrt D * a)^2 := by
      have hsq := mul_nonneg (sub_nonneg.mpr hab)
        (add_nonneg (show 0 ≤ a*(|x|+1) by positivity) (abs_nonneg (a*x+1)))
      rw [mul_comm (Real.sqrt D) a, mul_pow, Real.sq_sqrt hD.le]
      dsimp [d, D]
      nlinarith [sq_abs (a*x+1)]
    have hroot : Real.sqrt d ≤ Real.sqrt D * a :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hup⟩
    have ht : y/d ≤ 1/y := by
      apply (div_le_div_iff₀ hd hy).2
      simpa [pow_two] using hlow
    have he : E ≤ Real.exp (-4 * Real.pi * k * (y/d)) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self k) (show 0 ≤ y/d by positivity)
      have h2 := mul_le_mul_of_nonneg_left ht (abs_nonneg k)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 4 * Real.pi by positivity)
      linarith only [h3]
    rw [Real.sqrt_div hy.le]
    calc
      C / a = (Real.sqrt y / (Real.sqrt D * a)) * E := by
        dsimp [C]; field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hd) hroot)
        he (by positivity) (by positivity)
  have hsub := hs.comp_injective hi
  have hcomp := Summable.of_nonneg_of_le (fun n : ℕ => show 0 ≤ C / ((n : ℝ) + 1) by positivity) hb hsub
  have hc := hcomp.mul_left C⁻¹
  have heq : (fun n : ℕ => C⁻¹ * (C / ((n : ℝ) + 1))) = (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    funext n
    field_simp [hC.ne']
  rw [heq] at hc
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).1
  simpa using hc
