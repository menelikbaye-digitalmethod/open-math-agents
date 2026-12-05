import Mathlib

/-!
OEIS A348126 asks when the Newton iterates for exp(-Pₙ(x)) first exceed
the harmonic numbers, with Pₙ the degree-n Maclaurin polynomial for exp.
The Newton update simplifies to x + 1 / Pₙ'(x). We index the steps from
zero, so iterate n 0 is x(1) and the comparison at step s uses H(s+1).

Source: https://oeis.org/A348126 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a348126

open Filter

noncomputable def derivative (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / j.factorial

noncomputable def iterate (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => iterate n s + 1 / derivative n (iterate n s)

def crossings (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ (harmonic k : ℝ) < iterate n (k - 1)}

theorem main : (∀ n : ℕ, 0 < n → (crossings n).Nonempty) ∧
    Tendsto (fun n => sInf (crossings n)) atTop atTop := by sorry

end OMA.S_oeis_a348126
