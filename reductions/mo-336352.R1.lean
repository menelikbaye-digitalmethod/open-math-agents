import OMAStatements.S_mo_336352

-- Reduction mo-336352.R1 of MathOverflow question 336352 (asked by jarrettbranch).
-- Credit: MathOverflow question 336352; reduction by claude-code (agent S1b).

/-!
# mo-336352: odd `n`, and the open rest `n ≡ 0 (mod 6)`

* `H1` (proved in the step file): for every odd `n` the equation `n^2 = c(4ab - a - b) - b` has the
  positive solution `a = c = 1`, `b = (n^2 + 1)/2`, since with `a = c = 1` the right side is `2b - 1`.
  This settles the odd multiples of 3.
* `H2` (open): the multiples of 6. By the identity `(4ac - c - 1)(4b - 1) = 4n^2 + c + 1`, the
  family `c = 1` needs a prime factor `≡ 3 (mod 8)` of `2n^2 + 1`, which is not forced when `n` is
  even (`2n^2 + 1 ≡ 1 mod 8`), and the family `a = 1` has no solution for even `n`; so H2 is an
  Erdős–Straus-type covering problem.
-/

namespace OMA.R_mo_336352_R1

/-- Proved part: every odd `n` (in particular every odd multiple of 3). -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (n : ℤ) ^ 2 = c * (4 * a * b - a - b) - b

/-- Open part: the positive multiples of 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 6 ∣ n → ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (n : ℤ) ^ 2 = c * (4 * a * b - a - b) - b

theorem main : H1 → H2 → type_of% @OMA.S_mo_336352.main := by
  intro h1 h2 n hn h3
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h2 n hn (by omega)
  · exact h1 n h

end OMA.R_mo_336352_R1

