import OMAStatements.S_oeis_a027699

-- Reduction oeis-a027699.R1 of A027699: Evil primes: primes with even number of 1's in their binary expansion.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a027699_R1

open OMA.S_oeis_a027699

-- The signed digit excess on odd integers coprime to 3 is nonnegative.
def H1 : Prop :=
  ∀ m : ℕ, 32 ≤ m →
    0 ≤ ∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if s2 n % 2 = 1 then (1 : ℤ) else -1

-- Prime sampling retains at least a reciprocal-logarithmic fraction of that excess.
def H2 : Prop :=
  ∀ m : ℕ, 32 ≤ m →
    (∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if s2 n % 2 = 1 then (1 : ℤ) else -1) ≤
    (max 1 (Nat.log 2 (m + 1)) : ℕ) * ((piOdious m : ℤ) - (piEvil m : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027699.main := by
  intro ambient sampling m h5 h6
  by_cases hm : 32 ≤ m
  · have hmul := (ambient m hm).trans (sampling m hm)
    have hpos : (0 : ℤ) < (max 1 (Nat.log 2 (m + 1)) : ℕ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_left _ _))
    have hdiff : 0 ≤ (piOdious m : ℤ) - (piEvil m : ℤ) := by
      by_contra! hneg
      exact (not_lt_of_ge hmul) (mul_neg_of_pos_of_neg hpos hneg)
    omega
  · have hlt : m < 32 := by omega
    interval_cases m <;> first | contradiction | decide

end OMA.R_oeis_a027699_R1
