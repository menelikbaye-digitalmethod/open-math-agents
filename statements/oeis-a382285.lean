import Mathlib

/-!
# Infinitely many primes for every admissible k-tuple (Dickson / Hardy-Littlewood k-tuple conjecture)

Source: https://oeis.org/A382285

Credit: @max-otc

The claim is the comment on the page: for every admissible k-tuple there are infinitely many primes.
A finite set H of natural-number offsets is admissible if for every prime p, H misses some residue class mod p.
The conjecture says that for admissible H there are infinitely many n with n + h prime for all h in H.
Not stated here: the 'consecutive primes' condition of A282285's specific sequence; only the general conjecture is stated.
-/

namespace OMA.S_oeis_a382285

/-- A finite set of offsets is admissible if for every prime p there is a residue r
such that no r + h is divisible by p. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ (r + h)

theorem main : ∀ H : Finset ℕ, Admissible H →
    Set.Infinite {n : ℕ | ∀ h ∈ H, (n + h).Prime} := by
  sorry

end OMA.S_oeis_a382285
