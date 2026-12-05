import OMAReductions.R_oeis_a238444_R1
import Mathlib.Data.ZMod.Factorial

/-!
# A238444: two one-sign estimates on the lower factorials

Credit: @accorneroluca. Source: https://oeis.org/A238444.
The companion sequence https://oeis.org/A238460 records the obstruction for
primes congruent to 3 modulo 4. We work with the remaining progression.
Wilson's theorem pairs each index `i` in the upper half with `p - 1 - i`
in the lower half. If the upper factorial is a sign, the lower one is also
a sign. For each sign separately, count primes having at least one such
lower index. A prime with many occurrences of one sign still counts once.
The two unproved bounds below are sufficient quantitative hypotheses.
-/

namespace OMA.R_oeis_a238444_R1_H2_R1

private theorem lower_sign {p i : ℕ} (hp : p.Prime) (hi : i ≤ p - 1)
    (hs : (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1) :
    ((p - 1 - i).factorial : ZMod p) = 1 ∨ ((p - 1 - i).factorial : ZMod p) = -1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.factorial_mul_descFactorial hi)
  change (((p - 1 - i).factorial * (p - 1).descFactorial i : ℕ) : ZMod p) =
    ((p - 1).factorial : ZMod p) at h
  rw [Nat.cast_mul, ZMod.cast_descFactorial (by omega),
    (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp] at h
  rcases neg_one_pow_eq_or (ZMod p) i with hpow | hpow <;>
    rcases hs with hs | hs <;> simp [hpow, hs] at h <;> tauto

/-- Eventually fewer than half of the candidate primes hit positive one. -/
def H1 : Prop := ∃ A : ℕ, ∀ N ≥ A,
  let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
  2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = 1).card <
    primes.card

/-- Arbitrarily far out, at most half of the candidate primes hit negative one. -/
def H2 : Prop := ∀ A : ℕ, ∃ N ≥ A,
  let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
  2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1).card ≤
    primes.card

theorem main : H1 → H2 → OMA.R_oeis_a238444_R1.H2 := by
  rintro ⟨A, plus⟩ minus
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨N, hN, hminus⟩ := minus (max A bound)
  have hplus := plus N (le_trans (le_max_left ..) hN)
  let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
  let positive := primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = 1
  let negative := primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1
  change 2 * positive.card < primes.card at hplus
  change 2 * negative.card ≤ primes.card at hminus
  have hcard := Finset.card_union_le positive negative
  have exists_prime : ∃ p ∈ primes, p ∉ positive ∪ negative := by
    by_contra! h
    have covered : primes ⊆ positive ∪ negative := by
      intro p hp
      exact h p hp
    have hle := Finset.card_le_card covered
    omega
  obtain ⟨p, hp, miss⟩ := exists_prime
  obtain ⟨interval, prime, _, five⟩ := Finset.mem_filter.mp hp
  have misses (j : ℕ) (hj : j ∈ Finset.Icc 2 (p / 2)) :
      (j.factorial : ZMod p) ≠ 1 ∧ (j.factorial : ZMod p) ≠ -1 := by
    constructor
    · intro he
      exact miss (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, j, hj, he⟩))
    · intro he
      exact miss (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, j, hj, he⟩))
  refine ⟨p, ⟨prime, five, ?_⟩, lt_of_le_of_lt (le_trans (le_max_right ..) hN) (Finset.mem_Ioc.mp interval).1⟩
  intro i hi
  obtain ⟨lo, upper⟩ := Finset.mem_Icc.mp hi
  by_cases small : i ≤ p / 2
  · exact misses i (Finset.mem_Icc.mpr ⟨lo, small⟩)
  · have lower := misses (p - 1 - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have avoid : ¬ ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1) := by
      intro he
      exact (not_or.mpr lower) (lower_sign prime (by omega) he)
    exact not_or.mp avoid

end OMA.R_oeis_a238444_R1_H2_R1
