import OMAReductions.R_oeis_a074987_R1
import Mathlib

/-!
# Carmichael-type partner for `1806² ∣ x`, `¬ 8 ∣ x`: a prime dividing `x` exactly once

Target: step `oeis-a074987.R1.H2`. Let `1806² ∣ x` (so `2, 3, 7, 43 ∣ x`) and let `p` be a prime with `p ∣ x`,
`p² ∤ x`, and every prime factor of `p - 1` in `{2, 3, 7, 43}`. Writing `x = p m` with `p ∤ m`, every
prime factor of `p - 1` divides `m`, so `y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)` and `y < x`.
The primes below `260` with `p - 1` supported on `{2, 3, 7, 43}`, other than `3, 7, 43`, are listed.

* `H1`: one of these primes divides `x` exactly once (explicit partner `(p - 1) x / p`);
* `H2`: each of them that divides `x` divides it at least squared.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a074987_R1_H2_R1

/-- Some listed prime divides `x` exactly once. -/
def H1 : Prop := ∀ n p : ℕ, 0 < n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
  p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ) → p ∣ n → ¬ p ^ 2 ∣ n →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- Every listed prime dividing `x` divides it at least squared. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ n → p ^ 2 ∣ n) →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1.H2 := by
  intro h1 h2 n hn hd h8
  by_cases h : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ n → p ^ 2 ∣ n
  · exact h2 n hn hd h8 h
  · push_neg at h
    obtain ⟨p, hp, hpx, hp2⟩ := h
    exact h1 n p hn hd h8 hp hpx hp2

end OMA.R_oeis_a074987_R1_H2_R1
