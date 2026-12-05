import Mathlib

/-!
# Polynomial representation of sequences of length $n$ taken modulo $m$

Source: https://mathoverflow.net/questions/102257
Credit: @bry789123-star

The post considers pairs of integers n, m > 1 such that for every sequence
(a_1, ..., a_n) of residues mod m there is an integer-valued polynomial f in Q[x]
with f(x) = a_i (mod m) whenever x = i (mod n), and states as its first observation
that then n and m must be powers of the same prime. That observation is stated here.
A sequence is given by integers `a i` (only i = 1, ..., n are used), and
integer-valued means that f takes an integer value y at every integer x.
The post's later questions (the maximal order of a sequence, and counting and describing
the sequences of a given order) are not stated here.
-/

namespace OMA.S_mo_102257

theorem main : ∀ n m : ℕ, 1 < n → 1 < m →
    (∀ a : ℕ → ℤ, ∃ f : Polynomial ℚ, ∀ x : ℤ, ∃ y : ℤ,
      f.eval (x : ℚ) = (y : ℚ) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n → x ≡ (i : ℤ) [ZMOD (n : ℤ)] → y ≡ a i [ZMOD (m : ℤ)]) →
    ∃ p k l : ℕ, p.Prime ∧ n = p ^ k ∧ m = p ^ l := by
  sorry

end OMA.S_mo_102257
