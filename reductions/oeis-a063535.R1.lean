import OMAStatements.S_oeis_a063535

-- Reduction oeis-a063535.R1 of A063535: Primes prime(k) such that prime(k+1)^2 < prime(k)*prime(k+2).
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A063535 from a bound on prime gaps

Write `a < b < c` for three consecutive primes and `g = b - a`. The inclusion
`b ^ 2 < a * c → a + c > 2 * b` is the inequality of arithmetic and geometric means. For the
converse, `a + c > 2 * b` and the parity of odd primes give `c ≥ a + 2 * g + 2`, hence
`a * c ≥ a ^ 2 + 2 * a * g + 2 * a`, which exceeds `b ^ 2 = a ^ 2 + 2 * a * g + g ^ 2` as soon as
`g ^ 2 < 2 * a`. So the statement follows from the gap bound `(p' - p) ^ 2 < 2 * p` for consecutive
primes `p < p'` with `p ≥ 11` (it fails only at `p = 7` among the primes below `2 * 10 ^ 6`); the four
triples starting at 2, 3, 5, 7 are checked directly.

The bound is split at `10 ^ 6`: `H2` is a finite verification, `H1` is the open tail (it would
follow from Cramér's conjecture; the best unconditional gap bound, `p ^ 0.525`, is too weak).
-/

namespace OMA.R_oeis_a063535_R1

/-- Open tail: the gap after a prime `p ≥ 10 ^ 6` is less than `sqrt (2 p)`. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 6 ≤ Nat.nth Nat.Prime k →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

/-- Finite range: the gap after a prime `11 ≤ p < 10 ^ 6` is less than `sqrt (2 p)`. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ Nat.nth Nat.Prime k → Nat.nth Nat.Prime k < 10 ^ 6 →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

lemma p5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)

lemma am (a b c : ℕ) (h : b ^ 2 < a * c) : 2 * b < c + a := by
  by_contra hc
  rw [not_lt] at hc
  have h2 := Nat.mul_le_mul hc hc
  rcases Nat.le_total a c with hac | hac
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    nlinarith

lemma key (a b c : ℕ) (hab : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hg : (b - a) ^ 2 < 2 * a) (h : 2 * b < c + a) : b ^ 2 < a * c := by
  obtain ⟨g, rfl⟩ : ∃ g, b = a + g := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left] at hg
  have hc' : a + 2 * g + 2 ≤ c := by omega
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext q
  constructor
  · rintro ⟨k, rfl, h⟩
    refine ⟨k, rfl, ?_⟩
    have := am _ _ _ h
    omega
  · rintro ⟨k, rfl, h⟩
    refine ⟨k, rfl, ?_⟩
    have h' : 2 * Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) + Nat.nth Nat.Prime k := by
      omega
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
          p5] at h' ⊢ <;> omega
    · have h11 : 11 ≤ Nat.nth Nat.Prime k := by
        rw [← Nat.nth_prime_four_eq_eleven]
        exact mono.monotone hk
      have hg : (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k := by
        rcases Nat.lt_or_ge (Nat.nth Nat.Prime k) (10 ^ 6) with hl | hl
        · exact h2 k h11 hl
        · exact h1 k hl
      have odd : ∀ j : ℕ, 1 ≤ j → Nat.nth Nat.Prime j % 2 = 1 := by
        intro j hj
        have h2j : 2 < Nat.nth Nat.Prime j := by
          rw [← Nat.nth_prime_zero_eq_two]
          exact mono hj
        rcases (Nat.prime_nth_prime j).eq_two_or_odd with e | e <;> omega
      exact key _ _ _ (mono (Nat.lt_succ_self k)) (odd k (by omega)) (odd _ (by omega))
        (odd _ (by omega)) hg h'

end OMA.R_oeis_a063535_R1
