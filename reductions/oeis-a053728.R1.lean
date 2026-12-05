import OMAStatements.S_oeis_a053728
import Mathlib

/-!
Reduction oeis-a053728.R1: every prime p > 7 is the aliquot sum of some n.

Proved here (Israel's argument from the entry): if q, r are distinct primes then the aliquot
sum of q * r is q + r + 1, so a representation p - 1 = q + r with distinct primes gives p.

Left over: the binary Goldbach conjecture for even m at least 8 (H1), and the statement that
twice a prime q at least 5 is a sum of two distinct primes (H2), which repairs the case q = r.
-/

namespace OMA.R_oeis_a053728_R1

/-- Binary Goldbach for even numbers at least 8. -/
def H1 : Prop := ∀ m : ℕ, Even m → 8 ≤ m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

/-- Twice a prime at least 5 is a sum of two distinct primes. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

lemma aliquot_mul (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    OMA.S_oeis_a053728.aliquotSum (q * r) = q + r + 1 := by
  unfold OMA.S_oeis_a053728.aliquotSum
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q * r)
  have hc : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hne
  rw [Nat.Coprime.sum_divisors_mul hc] at h
  simp only [Nat.Prime.sum_divisors hq, Nat.Prime.sum_divisors hr] at h
  have e : (q + 1) * (r + 1) = q * r + (q + r + 1) := by ring
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053728.main := by
  intro h1 h2 p hp h7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hodd
  have hev : Even (p - 1) := ⟨t, by omega⟩
  have key : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = p - 1 := by
    obtain ⟨q, r, hq, hr, hs⟩ := h1 (p - 1) hev (by omega)
    by_cases hqr : q = r
    · subst hqr
      have h5 : 5 ≤ q := by
        by_contra hlt
        have h8 : p ≠ 8 := by intro h; rw [h] at hp; exact absurd hp (by norm_num)
        have h9 : p ≠ 9 := by intro h; rw [h] at hp; exact absurd hp (by norm_num)
        omega
      obtain ⟨r, s, hr', hs', hne, hsum⟩ := h2 q hq h5
      exact ⟨r, s, hr', hs', hne, by omega⟩
    · exact ⟨q, r, hq, hr, hqr, hs⟩
  obtain ⟨q, r, hq, hr, hne, hs⟩ := key
  refine ⟨q * r, Nat.mul_pos hq.pos hr.pos, ?_⟩
  rw [aliquot_mul q r hq hr hne]
  omega

end OMA.R_oeis_a053728_R1
