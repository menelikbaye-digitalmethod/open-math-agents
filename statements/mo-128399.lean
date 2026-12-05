import Mathlib

/-!
# Global maximum of non-concave function

Source: https://mathoverflow.net/questions/128399
Credit: @faddat

The question gives three explicit functions

  f_1(x_1..x_6) = x_1/(1+x_1-x_6) + x_2/(1+x_2-x_5) + x_3/(1+x_3-x_4)
                + x_4/(1+x_4-x_3) + x_5/(1+x_5-x_2) + x_6/(1+x_6-x_1),

  f_2(x_1..x_10) = (x_1+x_2+x_3)/(1+x_1+x_2+x_3-x_10) + (x_1+x_4+x_5)/(1+x_1+x_4+x_5-x_9)
                 + (x_2+x_4+x_6)/(1+x_2+x_4+x_6-x_8) + (x_3+x_5+x_6)/(1+x_3+x_5+x_6-x_7)
                 + (x_1+x_7+x_8)/(1+x_1+x_7+x_8-x_6) + (x_2+x_7+x_9)/(1+x_2+x_7+x_9-x_5)
                 + (x_3+x_8+x_9)/(1+x_3+x_8+x_9-x_4) + (x_4+x_7+x_10)/(1+x_4+x_7+x_10-x_3)
                 + (x_5+x_8+x_10)/(1+x_5+x_8+x_10-x_2) + (x_6+x_9+x_10)/(1+x_6+x_9+x_10-x_1),

  f_3(x_1..x_10) = x_1/(1+x_1-(x_8+x_9+x_10)) + x_2/(1+x_2-(x_6+x_7+x_10))
                 + x_3/(1+x_3-(x_5+x_7+x_9)) + x_4/(1+x_4-(x_5+x_6+x_8))
                 + x_5/(1+x_5-(x_3+x_4+x_10)) + x_6/(1+x_6-(x_2+x_4+x_9))
                 + x_7/(1+x_7-(x_2+x_3+x_8)) + x_8/(1+x_8-(x_1+x_4+x_7))
                 + x_9/(1+x_9-(x_1+x_3+x_6)) + x_10/(1+x_10-(x_1+x_2+x_5)),

`with sum_i x_i = 1 and x_i >= 0. I want to show that the global maximum for every f_i is
at forall (i,j): x_i = x_j. [edit] Each function has several maxima; I want to prove that
there is no bigger maximum than that of x_i = x_j.`

Formalisation. Variables are 0-indexed (`x 0` is x_1, ..., `x 9` is x_10), and the three
functions are transcribed term by term. The claim is stated for each of the three functions:
on the simplex (all `x i >= 0`, coordinates summing to 1) the value is at most the value at
the equal distribution (`fun _ => 1/6`, respectively `fun _ => 1/10`). The simplex constraint
is written out as an explicit sum.

Division by zero: on the simplex every denominator is nonnegative, and a denominator vanishes
only at boundary points where the corresponding numerator vanishes as well (a `0/0` term, for
instance x_6 = 1 in the first term of f_1). Lean evaluates such a term as 0, so the statement
below covers every point where the functions are defined (and assigns the harmless value 0 to
the undefined `0/0` terms at the remaining boundary points).
-/

namespace OMA.S_mo_128399

/-- The function `f_1` of the question (six variables). -/
noncomputable def f1 (x : Fin 6 → ℝ) : ℝ :=
  x 0 / (1 + x 0 - x 5) + x 1 / (1 + x 1 - x 4) + x 2 / (1 + x 2 - x 3)
    + x 3 / (1 + x 3 - x 2) + x 4 / (1 + x 4 - x 1) + x 5 / (1 + x 5 - x 0)

/-- The function `f_2` of the question (ten variables). -/
noncomputable def f2 (x : Fin 10 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2) / (1 + x 0 + x 1 + x 2 - x 9)
    + (x 0 + x 3 + x 4) / (1 + x 0 + x 3 + x 4 - x 8)
    + (x 1 + x 3 + x 5) / (1 + x 1 + x 3 + x 5 - x 7)
    + (x 2 + x 4 + x 5) / (1 + x 2 + x 4 + x 5 - x 6)
    + (x 0 + x 6 + x 7) / (1 + x 0 + x 6 + x 7 - x 5)
    + (x 1 + x 6 + x 8) / (1 + x 1 + x 6 + x 8 - x 4)
    + (x 2 + x 7 + x 8) / (1 + x 2 + x 7 + x 8 - x 3)
    + (x 3 + x 6 + x 9) / (1 + x 3 + x 6 + x 9 - x 2)
    + (x 4 + x 7 + x 9) / (1 + x 4 + x 7 + x 9 - x 1)
    + (x 5 + x 8 + x 9) / (1 + x 5 + x 8 + x 9 - x 0)

/-- The function `f_3` of the question (ten variables). -/
noncomputable def f3 (x : Fin 10 → ℝ) : ℝ :=
  x 0 / (1 + x 0 - (x 7 + x 8 + x 9)) + x 1 / (1 + x 1 - (x 5 + x 6 + x 9))
    + x 2 / (1 + x 2 - (x 4 + x 6 + x 8)) + x 3 / (1 + x 3 - (x 4 + x 5 + x 7))
    + x 4 / (1 + x 4 - (x 2 + x 3 + x 9)) + x 5 / (1 + x 5 - (x 1 + x 3 + x 8))
    + x 6 / (1 + x 6 - (x 1 + x 2 + x 7)) + x 7 / (1 + x 7 - (x 0 + x 3 + x 6))
    + x 8 / (1 + x 8 - (x 0 + x 2 + x 5)) + x 9 / (1 + x 9 - (x 0 + x 1 + x 4))

/-- On the simplex, each of `f_1`, `f_2`, `f_3` is at most its value at the equal distribution. -/
theorem main :
    (∀ x : Fin 6 → ℝ, (∀ i, 0 ≤ x i) → x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 →
        f1 x ≤ f1 (fun _ => 1 / 6)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f2 x ≤ f2 (fun _ => 1 / 10)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f3 x ≤ f3 (fun _ => 1 / 10)) := by
  sorry

end OMA.S_mo_128399
