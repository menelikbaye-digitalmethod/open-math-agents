import OMAStatements.S_oeis_a345079
import Mathlib

/-! Every nonnegative integer is a spread of some cyclotomic polynomial, split into three parts.

* H1: the small spreads 0, 1, 2, 3, 4 (finite checks: n = 2, 4, 1, 105, 455).
* H2: every even spread 2s + 2 with s ≥ 2 is attained by a ternary cyclotomic polynomial
  `Φ_{pqr}` with primes `p < q < r` (Bachman's family: q ≡ s⁻¹ (mod p), q > p², r > pq,
  r t ≡ 1 (mod pq), where t = q mod p, gives coefficients exactly in [-(s+1), s+1]).
* H3: every odd spread 2s + 1 with s ≥ 2 is attained by a ternary `Φ_{pqr}` with primes
  `p < q < r` (family O(s): q ≡ s⁻¹ (mod p), q > p², r > pq,
  r t ≡ 2 (mod p), r t ≡ 1 (mod q), with t = q mod p).

`main` only does the case split on k. -/

namespace OMA.R_oeis_a345079_R1
open OMA.S_oeis_a345079

def H1 : Prop := ∀ k : ℕ, k ≤ 4 → ∃ n : ℕ, 1 ≤ n ∧ a n = (k : ℤ)

def H2 : Prop := ∀ s : ℕ, 2 ≤ s → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
  a (p * q * r) = 2 * (s : ℤ) + 2

def H3 : Prop := ∀ s : ℕ, 2 ≤ s → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
  a (p * q * r) = 2 * (s : ℤ) + 1

theorem pos_of_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    1 ≤ p * q * r :=
  Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a345079.main := by
  intro h1 h2 h3 k
  by_cases hk : k ≤ 4
  · exact h1 k hk
  · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨p, q, r, hp, hq, hr, -, -, ha⟩ := h2 (m - 1) (by omega)
      refine ⟨p * q * r, pos_of_primes hp hq hr, ?_⟩
      rw [ha]
      have hm1 : 1 ≤ m := by omega
      push_cast [Nat.cast_sub hm1, hm]
      ring
    · obtain ⟨p, q, r, hp, hq, hr, -, -, ha⟩ := h3 m (by omega)
      refine ⟨p * q * r, pos_of_primes hp hq hr, ?_⟩
      rw [ha, hm]
      push_cast
      ring

end OMA.R_oeis_a345079_R1
