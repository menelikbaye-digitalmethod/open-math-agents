import OMAReductions.R_oeis_a367711_R1

-- Credit: @i-qedaudit

/-!
# Positions of prime and composite terms in A367711

From index 8 onward, the sum of a term's prime factors, with multiplicity,
is smaller than its index. This eliminates all prime fixed points. The
remaining hypothesis identifies the composite terms at or below their
own index. The proposed list consists of 9 at position 9, 8 at position
10, and 49 at position 59.
-/
namespace OMA.R_oeis_a367711_R1_H2_R2
open OMA.S_oeis_a367711

/-- The initial seven terms are ahead of their positions. Subsequently
the sum of prime factors is strictly below the position. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n < 8 → n < a n) ∧
  ∀ n : ℕ, 8 ≤ n → sopfr (a n) < n

/-- The three proposed exceptions to strict separation for composite terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (a n).Prime → a n ≤ n →
    (n = 9 ∧ a n = 9) ∨ (n = 10 ∧ a n = 8) ∨ (n = 59 ∧ a n = 49)

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1.H2 := by
  intro positions composites n positive fixed
  by_cases early : n < 8
  · have := positions.1 n positive early
    omega
  by_cases hp : (a n).Prime
  · have total := positions.2 n (by omega)
    have eq : sopfr (a n) = a n := by simp [sopfr, Nat.primeFactorsList_prime hp]
    omega
  · rcases composites n positive hp fixed.le with exceptional | ⟨_,late⟩ | ⟨_,late⟩
    · exact exceptional.1
    · omega
    · omega

end OMA.R_oeis_a367711_R1_H2_R2
