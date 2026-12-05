import FormalConjectures.Wikipedia.ProthPrime

/-! Applying a fixed Proth witness in the exponent class 4j + 2 suffices
for the multiplier-three infinitude conjecture. -/

-- Credit: @perturbedmuffin

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

/-- The sufficient direction of the Proth test for multiplier three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ZMod (3 * 2 ^ (n + 1) + 1)),
    1 ≤ n → a ^ (3 * 2 ^ n) = -1 → (3 * 2 ^ (n + 1) + 1).Prime

/-- Base five reaches the negation of one on infinitely many candidates of exponent 4j + 2. -/
def H2 : Prop :=
  {j : ℕ | (5 : ZMod (12 * 16 ^ j + 1)) ^ (6 * 16 ^ j) = -1}.Infinite

theorem main : H1 → H2 → type_of% @ProthPrime.infinitely_many_proth_primes_multiplier_three := by
  intro criterion infinite
  let exponent := fun j : ℕ => 4 * j + 2
  have hinj : Function.Injective exponent := by
    intro x y h
    change 4 * x + 2 = 4 * y + 2 at h
    omega
  apply (infinite.image hinj.injOn).mono
  rintro _ ⟨j, hj, rfl⟩
  change (5 : ZMod (12 * 16 ^ j + 1)) ^ (6 * 16 ^ j) = -1 at hj
  have hhalf : 3 * 2 ^ (4 * j + 1) = 6 * 16 ^ j := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hmodulus : 3 * 2 ^ (4 * j + 1 + 1) + 1 = 12 * 16 ^ j + 1 := by
    rw [pow_succ]
    omega
  refine ⟨by dsimp [exponent]; omega, criterion (4 * j + 1) 5 (by omega) ?_⟩
  rwa [hhalf, hmodulus]

end OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1
