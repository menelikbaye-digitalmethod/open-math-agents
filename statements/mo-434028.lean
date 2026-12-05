import Mathlib

/-!
# Colouring Gaussian integers according to a numeral system based on powers of -1+i

Source: https://mathoverflow.net/questions/434028
Credit: @zarnab222-dev

The source states: it is easy to check that every Gaussian integer can be written uniquely as a finite
sum of the form sum_{n >= 0} epsilon_n (-1+i)^n for digits epsilon_n in {0,1}.
This states that claim. A finite digit sequence in {0,1} is encoded by the finite set s of positions n
with epsilon_n = 1, so the claim reads: for every Gaussian integer z there is exactly one finite set s of
natural numbers with sum over n in s of (-1+i)^n equal to z. In Mathlib the Gaussian integers are
GaussianInt, the ring of integers adjoined a square root of -1, and -1+i is the element with real
part -1 and imaginary part 1, written with the anonymous constructor.
-/

namespace OMA.S_mo_434028

theorem main : ∀ z : GaussianInt, ∃! s : Finset ℕ, ∑ n ∈ s, (⟨-1, 1⟩ : GaussianInt) ^ n = z := by
  sorry

end OMA.S_mo_434028
