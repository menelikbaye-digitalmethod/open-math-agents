import OMAStatements.S_mo_80690

-- Reduction mo-80690.R1 of the Erdős–Straus conjecture (MathOverflow 80690).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Straus: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `1 < n ≤ 10000`. A finite statement, proved in the Lean kernel
  from a packed witness table: for each `n` it stores a small offset for `x` (from `⌊n/4⌋ + 1`) and for
  `y` (from `⌈n x / (4x - n)⌉`), and the kernel recomputes `z = n x y / (4xy - n(x + y))` and checks
  that the division is exact.
* `H2`: the same for every `n > 10000`. This is the open conjecture.
-/

namespace OMA.R_mo_80690_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10000 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → type_of% @OMA.S_mo_80690.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mo_80690_R1
