import OMAStatements.S_oeis_a264025

-- Reduction oeis-a264025.R1 of A264025: Number of ways to write n as x^2 + y*(2*y+1) + z*(z+1)/2 where x, y and z are nonnegative integers with z or z+1 prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a264025: `n ≤ 2000`, and the open rest

The target is Sun's conjecture in five parts: `a n > 0` for `n > 0`; `a n = 1` exactly for the `12` listed `n`
(the largest is `1344`); and three more representations with `z` or `z + 1` prime. This splits every part at
`n = 2000`, keeping the parts together on each side.

* `H1` (finite, provable): all five parts for `n ≤ 2000`. A table gives two different representations of each
  unlisted `n` (so `a n ≥ 2`), one representation of each listed `n` together with a check that its `x` and `y` are
  forced (then `z` is too, since triangular numbers are distinct), and a witness for each of the other three parts.
* `H2` (open): for `n > 2000`, `a n ≥ 2` and the other three representations exist. These are Sun-type
  "sum of polygonal numbers with a prime condition" statements with no known method. Own computation confirms
  `a n ≥ 2` for `2000 < n ≤ 20000` and the other three parts for `n ≤ 5000`.

`main` combines them.
-/

namespace OMA.R_oeis_a264025_R1

open OMA.S_oeis_a264025

/-- All five parts for `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 2000 →
    0 < a n ∧
      (a n = 1 ↔ n ∈ ({1, 2, 3, 8, 9, 23, 30, 44, 48, 198, 219, 1344} : Finset ℕ)) ∧
      (n ≠ 8 → ∃ x y z : ℕ, PP z ∧ x * (2 * x + 1) + y * (y + 1) / 2 + z * (z + 1) / 2 = n) ∧
      (1 < n → ∃ x y z : ℕ, PP z ∧ x ^ 2 + y * (y + 1) + z * (z + 1) = n) ∧
      (1 < n → ∃ x y z : ℕ, PP z ∧ 2 * x ^ 2 + y * (y + 1) / 2 + z * (z + 1) = n)

/-- The parts for `n > 2000`, where no `n` is listed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    2 ≤ a n ∧
      (∃ x y z : ℕ, PP z ∧ x * (2 * x + 1) + y * (y + 1) / 2 + z * (z + 1) / 2 = n) ∧
      (∃ x y z : ℕ, PP z ∧ x ^ 2 + y * (y + 1) + z * (z + 1) = n) ∧
      (∃ x y z : ℕ, PP z ∧ 2 * x ^ 2 + y * (y + 1) / 2 + z * (z + 1) = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264025.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn h8 => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · by_cases h : n ≤ 2000
    · exact (h1 n hn h).1
    · have := (h2 n (by omega)).1
      omega
  · by_cases h : n ≤ 2000
    · exact (h1 n (by omega) h).2.1
    · have h2' := (h2 n (by omega)).1
      constructor
      · intro h'
        omega
      · intro h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        omega
  · by_cases h : n ≤ 2000
    · exact (h1 n hn h).2.2.1 h8
    · exact (h2 n (by omega)).2.1
  · by_cases h : n ≤ 2000
    · exact (h1 n (by omega) h).2.2.2.1 hn
    · exact (h2 n (by omega)).2.2.1
  · by_cases h : n ≤ 2000
    · exact (h1 n (by omega) h).2.2.2.2 hn
    · exact (h2 n (by omega)).2.2.2

end OMA.R_oeis_a264025_R1
