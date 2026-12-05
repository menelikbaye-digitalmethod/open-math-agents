import OMAStatements.S_oeis_a303432

-- Reduction oeis-a303432.R1 of A303432: Number of ways to write n as a*(2*a-1) + b*(2*b-1) + 2^c + 2^d, where a,b,c,d are nonnegative integers with a <= b and c <= d.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split Sun's three conjectures on A303432 by `n`, not by conjunct.

* `H1` (provable): for `2 ≤ n ≤ 10000`, all three representations exist. A finite check with
  explicit witnesses settles it (`a, b ≤ 70`, `c ≤ 3`, `d ≤ 13` suffice).
* `H2` (open): every `n > 10000` has all three representations.

`main` regroups the per-`n` conjunction into the three universal statements.
-/

namespace OMA.R_oeis_a303432_R1

/-- All three representations of `n` for `2 ≤ n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10000 →
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

/-- All three representations of every `n > 10000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303432.main := by
  intro h1 h2
  have h : ∀ n : ℕ, 1 < n →
      (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
      (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
      (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
    intro n hn
    by_cases hle : n ≤ 10000
    · exact h1 n hn hle
    · exact h2 n (by omega)
  exact ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2.1, fun n hn => (h n hn).2.2⟩

end OMA.R_oeis_a303432_R1
