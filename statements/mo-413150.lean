import Mathlib

/-!
# Proving an optimization problem from continuous input to binary is optimal

Source: https://mathoverflow.net/questions/413150
Credit: @marcusbuffett

Question (MathOverflow 413150, 2022). Let `f(x, y, z)` take values `±1` for inputs uniform on
`[0, 1]`, with the symmetry `f(x, y, z) = f(z, y, x)`. The asker is "quite sure" that the minimum
over all such `f` of `E[f(a,b,c) f(b,c,d) + f(a,b,c) f(c,d,e)]`, for independent uniform
`a, b, c, d, e`, equals `-4/9 + 1/12 = -13/36` (attained by `f = 1` iff `2b > a + c`), and asks
how to prove that this is optimal.

`main` states that the conjectured optimum is not a lower bound: it is not true that every
measurable symmetric `±1`-valued `f` has expectation at least `-13/36`. The expectation is the
integral over the unit cube `[0, 1]^5`, which has volume one.
-/

namespace OMA.S_mo_413150

/-- Some measurable `±1`-valued `f` with `f x y z = f z y x` has
`E[f(a,b,c) f(b,c,d) + f(a,b,c) f(c,d,e)] < -13/36` for independent uniform `a, …, e`. -/
theorem main :
    ¬ ∀ f : ℝ → ℝ → ℝ → ℝ,
      Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
      (∀ x y z, f x y z = 1 ∨ f x y z = -1) →
      (∀ x y z, f x y z = f z y x) →
      -13 / 36 ≤ ∫ v in Set.univ.pi (fun _ : Fin 5 => Set.Icc (0 : ℝ) 1),
        (f (v 0) (v 1) (v 2) * f (v 1) (v 2) (v 3) +
          f (v 0) (v 1) (v 2) * f (v 2) (v 3) (v 4)) := by
  sorry

end OMA.S_mo_413150
