import OMAReductions.R_oeis_a032446_R1
import Mathlib

/-!
# Carmichael-type partner for `1764 ∣ x`: a prime dividing `x` exactly once

Target: step `oeis-a032446.R1.H2`. Let `1764 = 42² ∣ x` (so `2, 3, 7 ∣ x`) and let `p` be a prime with `p ∣ x`,
`p² ∤ x`, and every prime factor of `p - 1` in `{2, 3, 7}`. Writing `x = p m` with `p ∤ m`, every
prime factor of `p - 1` divides `m`, so `y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)` and `y < x`.
The primes below `260` with `p - 1` supported on `{2, 3, 7}`, other than `3, 7`, are listed.

* `H1`: one of these primes divides `x` exactly once (explicit partner `(p - 1) x / p`);
* `H2`: each of them that divides `x` divides it at least squared.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a032446_R1_H2_R1

/-- Some listed prime divides `x` exactly once. -/
def H1 : Prop := ∀ m x p : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
  p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ) → p ∣ x → ¬ p ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- Every listed prime dividing `x` divides it at least squared. -/
def H2 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

theorem main : H1 → H2 → OMA.R_oeis_a032446_R1.H2 := by
  intro h1 h2 m x hx hφ hd
  by_cases h : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x
  · exact h2 m x hx hφ hd h
  · push_neg at h
    obtain ⟨p, hp, hpx, hp2⟩ := h
    exact h1 m x p hx hφ hd hp hpx hp2

end OMA.R_oeis_a032446_R1_H2_R1
