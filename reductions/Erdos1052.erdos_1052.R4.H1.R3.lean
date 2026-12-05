import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H1.R3 of step Erdos1052.erdos_1052.R4.H1
-- Credit: @Hankyone

/-!
# Erdős 1052, simple primes: the class 2 mod 3 is paid for by the exponent of 3

The step asks for a bound on the number of odd primes dividing a unitary perfect number `n`
exactly once. Recall `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

* `H1` (a lemma, the first step of Graham's 1989 argument, here for every `n`): the number of
  primes `p ≡ 2 (mod 3)` whose exponent in `n` is odd is at most the exponent of `3` in `n`.
  Indeed each such prime power `q` has `3 ∣ 1 + q`, these factors all sit in `∏ (1 + q) = 2 n`,
  and `3` does not divide `2`. In particular a simple prime `p ≡ 2 (mod 3)` costs one factor
  `3` of `n`. The bound is attained by `6`, `60`, `90`, `87360` and Wall's number.
* `H2` (core, one parameter): the exponent of `3` in a unitary perfect number is bounded.
* `H3` (core, one residue class): the number of simple odd primes `p ≡ 1 (mod 3)` is bounded.

A simple odd prime is `3`, or `≡ 1 (mod 3)`, or `≡ 2 (mod 3)`, so the count is at most
`K + E + 1`.

The gain over the step: the primes `≡ 2 (mod 3)` are removed from the count altogether and
replaced by a single arithmetic parameter of `n`, its exponent of `3`. What is left to count
lies in one residue class, where `p + 1 ≡ 2 (mod 3)` gives no factor `3` at all. Both cores
follow from the step's parent (finiteness), so nothing false is asked.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3

/-- The primes `p ≡ 2 (mod 3)` with odd exponent in a unitary perfect `n` are at most as many as
the exponent of `3` in `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      padicValNat 3 n

/-- Core: the exponent of `3` in a unitary perfect number is bounded. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 3 n ≤ E

/-- Core: boundedly many simple odd primes congruent to `1` modulo `3`. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4.H1 := by
  intro h1 h2 h3
  obtain ⟨E, hE⟩ := h2
  obtain ⟨K, hK⟩ := h3
  refine ⟨K + E + 1, fun n hn => ?_⟩
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1) ∪
        n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))) ∪ {3} := by
    intro p hp
    obtain ⟨hpm, hp2, hp1⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · right
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · left; left
      exact ⟨hpm, hp2, hp1, h⟩
    · left; right
      exact ⟨hpm, h, by rw [hp1]; exact odd_one⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1) ∪
      n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))) ({3} : Finset ℕ)
  have hc3 := Finset.card_union_le
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1))
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)))
  rw [Finset.card_singleton] at hc2
  have h1n := h1 n hn
  have hEn := hE n hn
  have hKn := hK n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3

