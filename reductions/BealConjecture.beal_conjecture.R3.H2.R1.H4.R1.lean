import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1
import Mathlib

/-!
# Step `BealConjecture.beal_conjecture.R3.H2.R1.H4`: the sieve modulo `17` and `29`

The remaining case of `a ^ 4 + b ^ 4 = c ^ r` with coprime `a, b`. Two more local conditions are
proved here. Modulo `17` a sum of two coprime fourth powers avoids `6, 7, 10, 11`, and modulo `29`
it avoids `0, 4, 5, 6, 9, 13, 22, 28`. The surviving equation is then separated by the support of
`c`: `H1` treats a prime power and `H2` a base with two distinct prime divisors.

This is a small step: it narrows the open cases and does not use any modular method.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1

/-- The surviving cases in which `c` is a prime power. -/
def H1 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) → c % 16 ≠ 9 →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    (∃ q k : ℕ, q.Prime ∧ c = q ^ k) → a ^ 4 + b ^ 4 ≠ c ^ r

/-- The surviving cases in which `c` has two distinct prime divisors. -/
def H2 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) → c % 16 ≠ 9 →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) → a ^ 4 + b ^ 4 ≠ c ^ r

theorem not_both_zero (a b l : ℕ) (hl : 1 < l) (h : a.Coprime b) : a % l ≠ 0 ∨ b % l ≠ 0 := by
  by_contra hh
  rw [not_or, not_not, not_not] at hh
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hh.1) (Nat.dvd_of_mod_eq_zero hh.2)
  rw [h.gcd_eq_one] at hd
  have := Nat.le_of_dvd Nat.one_pos hd
  omega

theorem reduce_mod (a b l : ℕ) : (a ^ 4 + b ^ 4) % l = ((a % l) ^ 4 + (b % l) ^ 4) % l := by
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, ← Nat.add_mod]

theorem table17 : ∀ x < 17, ∀ y < 17, x ≠ 0 ∨ y ≠ 0 →
    (x ^ 4 + y ^ 4) % 17 ∉ ([6, 7, 10, 11] : List ℕ) := by
  decide +kernel

theorem table29 : ∀ x < 29, ∀ y < 29, x ≠ 0 ∨ y ≠ 0 →
    (x ^ 4 + y ^ 4) % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H4 := by
  intro h1 h2 a b c r c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 heq
  have s17 : c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) := by
    rw [← heq, reduce_mod]
    exact table17 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
      (not_both_zero a b 17 (by norm_num) c4)
  have s29 : c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) := by
    rw [← heq, reduce_mod]
    exact table29 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
      (not_both_zero a b 29 (by norm_num) c4)
  by_cases two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c
  · exact h2 a b c r c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s17 s29 two heq
  · refine h1 a b c r c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s17 s29 ?_ heq
    by_cases hc : c = 1
    · exact ⟨2, 0, Nat.prime_two, by rw [hc, pow_zero]⟩
    · have hp : c.minFac.Prime := Nat.minFac_prime hc
      refine ⟨c.minFac, c.primeFactorsList.length, hp, ?_⟩
      refine Nat.eq_prime_pow_of_unique_prime_dvd (Nat.pos_iff_ne_zero.mp c3) ?_
      intro q hq hqc
      by_contra hne
      exact two ⟨q, c.minFac, hq, hp, hne, hqc, Nat.minFac_dvd c⟩

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1
