import Mathlib

/-!
# Sum of a series with an even double factorial

Source: https://mathoverflow.net/questions/485160
-- Credit: @max-otc

What is the sum of `16 n² ((2n-2)!!)² n! / (4ⁿ (3n)!)` over `n ≥ 1`?
It is `(2/3) · ₃F₂(1,2,2; 4/3,5/3; 1/27)`.
-/

namespace OMA.S_mo_485160

def dfact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + 2) * dfact k

noncomputable def summand (n : ℕ) : ℝ :=
  16 * (n : ℝ) ^ 2 * (dfact (2 * n - 2) : ℝ) ^ 2 * (n.factorial : ℝ) /
    ((4 : ℝ) ^ n * ((3 * n).factorial : ℝ))

/-- Terms of the generalized hypergeometric series `₃F₂(a,b,c; d,e; z)`. -/
noncomputable def hypTerm (a b c d e z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    hypTerm a b c d e z k *
      (((a + k) * (b + k) * (c + k) * z) /
        ((d + k) * (e + k) * ((k : ℝ) + 1)))

noncomputable def hyp3F2 (a b c d e z : ℝ) : ℝ :=
  ∑' k : ℕ, hypTerm a b c d e z k

theorem main : HasSum (fun k : ℕ => summand (k + 1))
    ((2 / 3 : ℝ) * hyp3F2 1 2 2 (4 / 3) (5 / 3) (1 / 27)) := by
  sorry

end OMA.S_mo_485160
