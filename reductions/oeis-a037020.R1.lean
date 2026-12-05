import OMAStatements.S_oeis_a037020

-- Reduction oeis-a037020.R1 of A037020: Numbers whose sum of proper (or aliquot) divisors is a prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A037020: every prime except 2 and 5 is an aliquot sum, split at 1000

The construction is the classical one: if `p - 1 = q + r` is a sum of two **distinct** primes,
then `n = q * r` has proper divisors `1, q, r` and aliquot sum `1 + q + r = p`.
So the target reduces to Goldbach's conjecture with distinct primes for the even number `p - 1`.

* `H1`: the verified finite range, `8 ≤ m ≤ 1000`.
* `H2`: the open tail, `m > 1000` (Goldbach with distinct primes).
-/

namespace OMA.R_oeis_a037020_R1

/-- Goldbach with distinct primes on the finite range `8 ≤ m ≤ 1000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → Even m → m ≤ 1000 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r

/-- Goldbach with distinct primes beyond 1000: the open part. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → Even m →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r

/-- The aliquot sum of a product of two distinct primes. -/
lemma sum_properDivisors_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    ∑ d ∈ (q * r).properDivisors, d = 1 + q + r := by
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hcop : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have hsum : ∑ d ∈ (q * r).divisors, d = (1 + q) * (1 + r) := by
    rw [hcop.sum_divisors_mul, hq.divisors, hr.divisors]
    rw [Finset.sum_pair (by omega : (1:ℕ) ≠ q), Finset.sum_pair (by omega : (1:ℕ) ≠ r)]
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q * r)
  rw [hsum] at hsplit
  have h1 : (1 + q) * (1 + r) = q * r + (1 + q + r) := by ring
  rw [h1] at hsplit
  omega

/-- `p = 3` is the aliquot sum of `4 = 2 ^ 2`. -/
lemma base_three : ∃ n : ℕ, 0 < n ∧ ∑ d ∈ n.properDivisors, d = 3 := by
  refine ⟨4, by norm_num, ?_⟩
  decide

/-- `p = 7` is the aliquot sum of `8 = 2 ^ 3`. -/
lemma base_seven : ∃ n : ℕ, 0 < n ∧ ∑ d ∈ n.properDivisors, d = 7 := by
  refine ⟨8, by norm_num, ?_⟩
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037020.main := by
  intro h1 h2 p hp hp2 hp5
  by_cases h3 : p = 3
  · rw [h3]
    exact base_three
  by_cases h7 : p = 7
  · rw [h7]
    exact base_seven
  have hp9 : 9 ≤ p := by
    have hp2le : 2 ≤ p := hp.two_le
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    by_contra h
    push_neg at h
    have hk1 : 1 ≤ k := by omega
    have hk3 : k ≤ 3 := by omega
    interval_cases k
    · exact h3 hk
    · exact hp5 hk
    · exact h7 hk
  have hm8 : 8 ≤ p - 1 := by omega
  have hmeven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  obtain ⟨q, r, hq, hr, hqr, hqrsum⟩ : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ p - 1 = q + r := by
    by_cases hle : p - 1 ≤ 1000
    · exact h1 (p - 1) hm8 hmeven hle
    · exact h2 (p - 1) (by omega) hmeven
  refine ⟨q * r, Nat.mul_pos hq.pos hr.pos, ?_⟩
  rw [sum_properDivisors_mul hq hr hqr]
  omega

end OMA.R_oeis_a037020_R1
