import Mathlib

/-!
# MathOverflow 356295: How balanced can abc triples be?

Source: https://mathoverflow.net/questions/356295
Credit: @YevhenDiachenko0

An abc triple is a triple of coprime positive integers `a < b` with `a + b = c` whose radical
`rad (a * b * c)` (the product of the distinct primes dividing `a * b * c`) is smaller than `c`,
i.e. a triple of quality greater than 1. The question calls `a / b` the balance of the triple
(with the convention `a < b`) and states the conjecture: for `0 < ε < 1` there are only finitely
many abc triples with balance `a / b > ε`. `main` is this conjecture, for every real `ε` in
`(0, 1)`; the set of triples is a subset of `ℕ × ℕ × ℕ` and the balance is the real quotient.
The question itself says the conjecture may be wrong, and it also asks for an infinite sequence
of abc triples with increasing `a`; a refutation of `main` gives infinitely many abc triples
with `a > ε * b`, hence with unbounded `a`.
-/

namespace OMA.S_mo_356295

/-- The radical of `n`: the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `(a, b, c)` is an abc triple: coprime positive integers `a < b` with `a + b = c`
and `rad (a * b * c) < c`. -/
def IsABCTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a + b = c ∧ Nat.Coprime a b ∧ rad (a * b * c) < c

theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 →
    {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧ ε < (t.1 : ℝ) / (t.2.1 : ℝ)}.Finite := by
  sorry

end OMA.S_mo_356295
