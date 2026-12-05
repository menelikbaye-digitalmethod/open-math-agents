import OMAStatements.S_oeis_a082512

-- Reduction oeis-a082512.R1 of A082512: a(n) = p is the smallest prime introducing a consecutive prime-difference pattern as follows: [2,2n,2], i.e., [p, p+2, p+2+2n, p+2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a082512_R1

open OMA.S_oeis_a082512 Classical

-- Count all consecutive twin-pair configurations, without prescribing the middle gap.
def H1 : Prop := ∀ C : ℕ, ∃ m : ℕ, C * 2 ^ m <
    m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
      ∃ k : ℕ, nthPrime k = p ∧ nthPrime (k + 1) - p = 2 ∧
        nthPrime (k + 3) - nthPrime (k + 2) = 2).card

-- A finite union of four-shift prime patterns has the dimension-four sieve bound.
def H2 : Prop := ∀ B : ℕ, ∃ C : ℕ, ∀ m : ℕ,
    m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
      ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ p.Prime ∧ (p + 2).Prime ∧
        (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card ≤ C * 2 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082512.main := by
  classical
  intro lower upper N
  by_contra! bounded
  obtain ⟨C, hC⟩ := upper N
  obtain ⟨m, hm⟩ := lower C
  apply (not_lt_of_ge (hC m)) (lt_of_lt_of_le hm (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)))
  intro p hp
  obtain ⟨hpRange, k, rfl, hleft, hright⟩ := Finset.mem_filter.mp hp
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hstep := hmono (show k + 1 < k + 2 by omega)
  have hbound := bounded k hleft hright
  let d := nthPrime (k + 2) - nthPrime (k + 1)
  have h₁ : nthPrime k + 2 = nthPrime (k + 1) := by omega
  have h₂ : nthPrime k + 2 + d = nthPrime (k + 2) := by dsimp [d]; omega
  have h₃ : nthPrime k + 4 + d = nthPrime (k + 3) := by omega
  apply Finset.mem_filter.mpr
  refine ⟨hpRange, d, by dsimp [d]; omega, by dsimp [d]; omega, ?_⟩
  rw [h₃, h₂, h₁]
  exact ⟨Nat.prime_nth_prime _, Nat.prime_nth_prime _, Nat.prime_nth_prime _, Nat.prime_nth_prime _⟩

end OMA.R_oeis_a082512_R1
