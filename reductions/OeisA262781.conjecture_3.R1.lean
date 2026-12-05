import FormalConjectures.OEIS.«262781»

-- Reduction OeisA262781.conjecture_3.R1 of A262781 — conjecture 3
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA262781.conjecture_3: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 4` has `2n = φ(p^2) + φ(x^2) + φ(y^2)` with `p` prime and `p ≤ x ≤ y`, for `n ≤ 404`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 404`. This is the open conjecture.
-/

namespace OMA.R_OeisA262781_conjecture_3_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 404 →
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 404 < n →
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2)

theorem main : H1 → H2 → type_of% @OeisA262781.conjecture_3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 404
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_OeisA262781_conjecture_3_R1
