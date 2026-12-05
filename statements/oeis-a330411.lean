import Mathlib

/-!
# A330411: the rumor sequence conjecture

Source: https://oeis.org/A330411
Credit: @Jakeybakeypants

The entry lists the index of the first 0 term in the rumor sequence with
initial term 1 and parameters b = 3 and n. Comments section (quoted there from
A177356):
  A rumor sequence (running modulus recurrence sequence) is defined as follows:
  fix integer parameters b > 1 and n > 0. Set z[0] = any integer, and, for
  k > 0, define z[k] to be the least nonnegative residue of b*z[k-1] modulo
  (k+n). The rumor sequence conjecture states that all such rumor sequences are
  eventually 0.

Formalization.
* `z b n z0 k` is the term z[k] of the rumor sequence with parameters b and n
  and initial term z[0] = z0. The operation `%` on integers is the Euclidean
  remainder, which for the positive modulus k + n is the least nonnegative
  residue.
* `main`: for all b > 1, n > 0 and every integer z0, the sequence is eventually
  0, i.e. z[k] = 0 for all sufficiently large k.
-/

namespace OMA.S_oeis_a330411

/-- The rumor sequence with parameters `b` and `n` and initial term `z0`. -/
def z (b n : ℕ) (z0 : ℤ) : ℕ → ℤ
  | 0 => z0
  | k + 1 => ((b : ℤ) * z b n z0 k) % ((k + 1 + n : ℕ) : ℤ)

theorem main :
    ∀ b n : ℕ, 1 < b → 0 < n → ∀ z0 : ℤ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b n z0 k = 0 := by
  sorry

end OMA.S_oeis_a330411
