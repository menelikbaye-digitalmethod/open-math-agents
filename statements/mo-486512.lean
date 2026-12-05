import Mathlib

/-!
# integers represented as $x^2+ny^2$ with prime factors condition?

Source: https://mathoverflow.net/questions/486512
Credit: @pankajarm

What is stated: `Rep d n` says `n = a^2 + d*b^2` for some natural `a, b`. The question asks when a
primitive representation `m = x^2 + d*y^2` of a square-free `m` forces every prime factor of `m` to
be of the form `a^2 + d*b^2`. The fact the asker starts from and two definite cases are recorded.
(0) For every `d`, a product of two numbers of the form `a^2 + d*b^2` is again of that form (so if
all prime factors of `m` are represented then so is `m`); this is the direction the asker knows.
(1) For `d = 1` the implication holds: if `m` is square-free, `m = x^2 + 1*y^2` and `gcd(x,y) = 1`,
then every prime `p` dividing `m` satisfies `Rep 1 p`.
(2) For `d = 5` the implication fails: `d = 5` and `m = 6` are square-free, `6 = 1^2 + 5*1^2` is a
primitive representation (`gcd(1,1) = 1`), and the prime factor `2` of `6` is not of the form
`a^2 + 5*b^2`.
Reading choices: representations use natural numbers `a, b` (the same as integer ones, since only
squares occur). Primitive means `x` and `y` coprime. Square-free is Mathlib `Squarefree` on naturals.
Asks left out: the question is `when (for which d) does the implication hold`; a full description
of all such `d` is not given, only that it holds for `d = 1` and is not automatic (fails for `d = 5`).
How it is settled: proved in the proof file; (0) by the Brahmagupta identity, (1) via `-1` being a square modulo `m` and Fermat's two
squares theorem from Mathlib, (2) by a direct check.
-/

namespace OMA.S_mo_486512

/-- `n` is of the form `a^2 + d*b^2` with natural `a, b`. -/
def Rep (d n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + d * b ^ 2

theorem main :
    (∀ d m n : ℕ, Rep d m → Rep d n → Rep d (m * n)) ∧
    (∀ m x y : ℕ, Squarefree m → m = x ^ 2 + 1 * y ^ 2 → Nat.Coprime x y →
      ∀ p : ℕ, p.Prime → p ∣ m → Rep 1 p) ∧
    (Squarefree 5 ∧ Squarefree 6 ∧
      ∃ x y : ℕ, Nat.Coprime x y ∧ 6 = x ^ 2 + 5 * y ^ 2 ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ 6 ∧ ¬ Rep 5 p) := by sorry

end OMA.S_mo_486512
