import Mathlib

namespace OMA.S_oeis_a351819

open Finset

/-- Active staircase j has its top step at the j-th triangular level
and another step every j levels. -/
def steps (n j : ℕ) : ℕ :=
  let top := j * (j + 1) / 2
  if top ≤ n ∧ (n - top) % j = 0 then (n - top) / j + 1 else 0

/-- The even staircase j' cuts the central portion of the last active
odd staircase to its left. An affected double staircase contributes
two simple staircases. An unaffected one contributes one. -/
def subparts (n k : ℕ) : ℕ :=
  let j := 2 * k - 1
  if steps n j = 0 then 0 else
  if (List.range (n + 1)).any (fun e => j < e && e % 2 == 0 && steps n e > 0 &&
    (List.range e).all (fun i => i ≤ j || i % 2 == 0 || steps n i == 0)) then 2 else 1

/-- Number of representations of n as consecutive positive summands,
where the length d divides n (A082647). -/
def representations (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => decide (0 < d ∧ Odd d ∧ d * (d + 1) / 2 ≤ n)).card

/-- The first row of column k is the k-th hexagonal number. -/
def firstRow (k : ℕ) : ℕ := k * (2 * k - 1)

/-- The two conjectures on nonzero row counts and the intervening zeros
in each column of A351819. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → #{k ∈ Icc 1 n | 0 < subparts n k} = representations n) ∧
    (∀ k n : ℕ, 1 ≤ k → firstRow k ≤ n →
      (0 < subparts n k ↔ (n - firstRow k) % (2 * k + 3) = 0)) := by
  sorry

end OMA.S_oeis_a351819
