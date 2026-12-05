import FormalConjectures.OEIS.«233549»

-- Reduction OeisA233549.conjecture_3.R1 of A233549 — conjecture 3
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA233549.conjecture_3: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 3`, `n ∉ {9, 16}`, has a prime `p < n` with `((p + 1) φ(n - p))^2 + 1` prime, for `n ≤ 403`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 403`. This is the open conjecture.
-/

namespace OMA.R_OeisA233549_conjecture_3_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≠ 9 → n ≠ 16 → n ≤ 403 →
    ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n - p).totient) ^ 2 + 1)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n ≠ 9 → n ≠ 16 → 403 < n →
    ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n - p).totient) ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OeisA233549.conjecture_3 := by
  intro h1 h2 n hn hne9 hne16
  by_cases h : n ≤ 403
  · exact h1 n hn hne9 hne16 h
  · exact h2 n hn hne9 hne16 (by omega)

end OMA.R_OeisA233549_conjecture_3_R1
