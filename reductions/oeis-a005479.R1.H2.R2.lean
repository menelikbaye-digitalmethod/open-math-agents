import OMAReductions.R_oeis_a005479_R1
import Mathlib

-- Reduction oeis-a005479.R1.H2.R2 of the open part of the two A005479 conjectures.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Prime Lucas numbers: reduction of both A005479 conjectures to `L (2 ^ a)`

Target: `OMA.R_oeis_a005479_R1.H2`, the open part of the merged reduction `oeis-a005479.R1`:
every prime Lucas number ending in the digit 7, and every prime Lucas number `L k` whose index
`k ≥ 1` is not prime, is one of 7 = L 4, 47 = L 8, 2207 = L 16.

Proved in this file, with no hypothesis:
* The Binet formula `L n = φ ^ n + ψ ^ n` and from it the identity
  `L (n + 2 y) = L (n + y) L y - (-1) ^ y L n` over `ℤ`.
* Index divisibility: `L m ∣ L (m (2 d + 1))` for all `m, d` (induction on `d` with `y = m`).
* `L` is strictly increasing on indices `≥ 1`, so `1 < L m < L k` when `2 ≤ m` and `m` is a proper
  divisor of `k`.
* The second conjecture up to powers of two: if `k ≥ 1` is not prime and has an odd prime factor
  `q`, then `k = q m` with `m ≥ 2`, and `L m` is a proper divisor of `L k`. So a prime `L k`
  with `k ≥ 1` not prime has `k = 2 ^ a`; `a = 0, 1` are excluded (`L 1 = 1`, `2` is prime) and
  `a = 2, 3, 4` give 7, 47 and 2207.
* The first conjecture from the second: modulo 10 the Lucas numbers have period 12 and end in 7
  exactly at the indices `4` and `8` modulo 12. Those indices are multiples of 4, so they are
  not prime, and a prime `L k` ending in 7 is covered by the second conjecture.

So the two conjectures together are exactly the statement that `L (2 ^ a)` is composite for
every `a ≥ 5`, which is the Lucas analogue of the question whether the Fermat numbers `F a`
are composite for `a ≥ 5`. The numbers `L (2 ^ a)` are the terms `3, 7, 47, 2207, 4870847, …`
of `x ↦ x ^ 2 - 2` (OEIS A001566).

Left as hypotheses:
* `H1` (a finite check, proved as a step): `L (2 ^ a)` is composite for `5 ≤ a ≤ 9`, with the
  factors 1087, 127, 119809, 34303 and 21503 (each `≡ ±1 (mod 2 ^ (a + 1))`).
* `H2` (the open core): `L (2 ^ a)` is composite for every `a ≥ 10`. It is believed for the same
  reason as for Fermat numbers: every prime factor of `L (2 ^ a)` is `≡ ±1 (mod 2 ^ (a + 1))`,
  and the heuristic expected number of primes among the doubly exponential numbers `L (2 ^ a)`,
  `a ≥ 10`, is a convergent sum far below 1. Factors are known for many `a` (for example
  65241089 for `a = 12`, and the Mersenne primes `2 ^ 19 - 1`, `2 ^ 31 - 1` for `a = 18, 30`).

This differs from the merged split `oeis-a005479.R1.H2.R1`, which only separates the two
inclusions: here one inclusion is proved from the other, and both from the single core `H2`.
-/

namespace OMA.R_oeis_a005479_R1_H2_R2

open OMA.S_oeis_a005479

/-- Finite check: `L (2 ^ a)` is composite for `5 ≤ a ≤ 9`. -/
def H1 : Prop := ∀ a : ℕ, 5 ≤ a → a ≤ 9 → ¬ (lucas (2 ^ a)).Prime

/-- The open core: `L (2 ^ a)` is composite for every `a ≥ 10`. -/
def H2 : Prop := ∀ a : ℕ, 9 < a → ¬ (lucas (2 ^ a)).Prime

-- Helper theorems: Binet, the addition identity, index divisibility, growth, period mod 10.

theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

/-- Binet's formula for the Lucas numbers, together with the next term. -/
theorem lucas_real_pair (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n ∧
      (lucas (n + 1) : ℝ) = Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · norm_num [lucas]
    · have h := Real.goldenRatio_add_goldenConj
      simp only [zero_add, pow_one]
      rw [h]
      norm_num [lucas]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, lucas_add_two]
    push_cast
    rw [ih.1, ih.2]
    have h1 := Real.goldenRatio_sq
    have h2 := Real.goldenConj_sq
    calc Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1) +
          (Real.goldenRatio ^ n + Real.goldenConj ^ n)
        = Real.goldenRatio ^ n * (Real.goldenRatio + 1) +
            Real.goldenConj ^ n * (Real.goldenConj + 1) := by ring
      _ = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 +
            Real.goldenConj ^ n * Real.goldenConj ^ 2 := by rw [h1, h2]
      _ = Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2) := by ring

theorem lucas_real (n : ℕ) : (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n :=
  (lucas_real_pair n).1

/-- The algebraic identity behind the addition formula, for any `a b` with `a b = -1`. -/
theorem pow_add_two_mul_identity (a b : ℝ) (hab : a * b = -1) (n y : ℕ) :
    a ^ (n + 2 * y) + b ^ (n + 2 * y) =
      (a ^ (n + y) + b ^ (n + y)) * (a ^ y + b ^ y) - (-1) ^ y * (a ^ n + b ^ n) := by
  rw [← hab]
  ring

/-- The addition identity `L (n + 2 y) = L (n + y) L y - (-1) ^ y L n`. -/
theorem lucas_add_two_mul (n y : ℕ) :
    (lucas (n + 2 * y) : ℤ) = lucas (n + y) * lucas y - (-1) ^ y * lucas n := by
  have h : (lucas (n + 2 * y) : ℝ) = lucas (n + y) * lucas y - (-1) ^ y * lucas n := by
    simp only [lucas_real]
    exact pow_add_two_mul_identity _ _ Real.goldenRatio_mul_goldenConj n y
  have h2 : ((lucas (n + 2 * y) : ℤ) : ℝ) =
      (((lucas (n + y) : ℤ) * lucas y - (-1) ^ y * lucas n : ℤ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h2

/-- Index divisibility: `L m ∣ L (m (2 d + 1))`. -/
theorem lucas_dvd_odd_mul (m d : ℕ) : lucas m ∣ lucas (m * (2 * d + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have key := lucas_add_two_mul (m * (2 * d + 1)) m
    rw [show m * (2 * d + 1) + 2 * m = m * (2 * (d + 1) + 1) by ring,
      show m * (2 * d + 1) + m = m * (2 * d + 2) by ring] at key
    have hz : (lucas m : ℤ) ∣ lucas (m * (2 * (d + 1) + 1)) := by
      rw [key]
      exact dvd_sub (dvd_mul_left _ _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ih) _)
    exact_mod_cast hz

theorem lucas_pos (n : ℕ) : 1 ≤ lucas n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [lucas_add_two]
      have := ih (k + 1) (by omega)
      omega

theorem lucas_lt_succ (n : ℕ) (hn : 1 ≤ n) : lucas n < lucas (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 + 1 = k + 2 by ring, lucas_add_two]
  have := lucas_pos k
  omega

theorem lucas_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : lucas a < lucas b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih h) (lucas_lt_succ b (by omega))
    · subst h
      exact lucas_lt_succ a ha

theorem two_le_lucas {m : ℕ} (hm : 2 ≤ m) : 2 ≤ lucas m := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h
    decide
  · have := lucas_strictMono (by norm_num : 1 ≤ 2) h
    have h2 : lucas 2 = 3 := rfl
    omega

/-- The second conjecture, given `H1` and `H2`. -/
theorem prime_lucas_of_not_prime_index (h1 : H1) (h2 : H2) (k : ℕ) (hk : 1 ≤ k)
    (hnp : ¬ k.Prime) (hp : (lucas k).Prime) :
    lucas k = 7 ∨ lucas k = 47 ∨ lucas k = 2207 := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd k with ⟨a, rfl⟩ | ⟨q, hq, hqk, hqodd⟩
  · rcases (show a ≤ 4 ∨ (5 ≤ a ∧ a ≤ 9) ∨ 9 < a by omega) with ha | ha | ha
    · interval_cases a
      · exact absurd hp (by decide)
      · exact absurd Nat.prime_two hnp
      · left
        decide
      · right
        left
        decide
      · right
        right
        decide
    · exact absurd hp (h1 a ha.1 ha.2)
    · exact absurd hp (h2 a ha)
  · obtain ⟨m, rfl⟩ := hqk
    obtain ⟨d, rfl⟩ := hqodd
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [mul_one] at hnp
      exact hnp hq
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hk
    have hd : 1 ≤ d := by
      have := hq.two_le
      omega
    have hdvd : lucas m ∣ lucas ((2 * d + 1) * m) := by
      rw [mul_comm]
      exact lucas_dvd_odd_mul m d
    have hlt : lucas m < lucas ((2 * d + 1) * m) :=
      lucas_strictMono (by omega) (by nlinarith)
    exact absurd hp (Nat.not_prime_of_dvd_of_lt hdvd (two_le_lucas (by omega)) hlt)

/-- Period 12 modulo 10. -/
theorem lucas_mod_ten_pair (n : ℕ) :
    lucas (n + 12) % 10 = lucas n % 10 ∧ lucas (n + 13) % 10 = lucas (n + 1) % 10 := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨by rw [show n + 1 + 12 = n + 13 by ring]; exact ih.2, ?_⟩
    rw [show n + 1 + 13 = (n + 12) + 2 by ring, show n + 1 + 1 = n + 2 by ring,
      lucas_add_two (n + 12), lucas_add_two n, Nat.add_mod, show n + 12 + 1 = n + 13 by ring,
      ih.1, ih.2, ← Nat.add_mod]

theorem lucas_mod_ten (k : ℕ) : lucas k % 10 = lucas (k % 12) % 10 := by
  have key : ∀ q r : ℕ, lucas (r + 12 * q) % 10 = lucas r % 10 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 12 * (q + 1) = (r + 12 * q) + 12 by ring]
      rw [(lucas_mod_ten_pair _).1, ih]
  have := key (k / 12) (k % 12)
  rw [Nat.mod_add_div] at this
  exact this

/-- A Lucas number ending in 7 has an index `≡ 4` or `8 (mod 12)`. -/
theorem index_of_mod_ten_eq_seven (k : ℕ) (h : lucas k % 10 = 7) : k % 12 = 4 ∨ k % 12 = 8 := by
  have hr : ∀ r : ℕ, r < 12 → lucas r % 10 = 7 → r = 4 ∨ r = 8 := by decide
  rw [lucas_mod_ten] at h
  exact hr (k % 12) (Nat.mod_lt _ (by norm_num)) h

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1.H2 := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · rintro p ⟨⟨k, rfl⟩, hp, h7⟩
    have hk := index_of_mod_ten_eq_seven k h7
    have hk1 : 1 ≤ k := by omega
    have hnp : ¬ k.Prime := by
      intro hkp
      have h2k : 2 ∣ k := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd hkp 2 h2k)
      omega
    rcases prime_lucas_of_not_prime_index h1 h2 k hk1 hnp hp with h | h | h <;> simp [h]
  · rintro p ⟨k, hk, hnp, rfl, hp⟩
    rcases prime_lucas_of_not_prime_index h1 h2 k hk hnp hp with h | h | h <;> simp [h]

end OMA.R_oeis_a005479_R1_H2_R2
