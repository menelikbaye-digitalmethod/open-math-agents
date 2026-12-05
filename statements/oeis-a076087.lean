import Mathlib

/-!
# The Collatz limit used in OEIS A076087

Source: https://oeis.org/A076087
Credit: @Cameron-Lyons

Assuming every positive Collatz orbit hits one, A006460(i) is the unique
eventual value of the orbit of i sampled every three steps. Using these
samples in Benoit Cloitre's finite sum eventually gives A076087(n).
The sum takes values in the integers, including negative terms.
-/

namespace OMA.S_oeis_a076087

open Filter

def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The formula for A076087 with summands supplied by s. -/
def term (s : ℕ → ℕ) (n : ℕ) : ℤ :=
  7 * (n : ℤ) - 3 * ∑ i ∈ Finset.Icc 1 n, (s i : ℤ)

theorem main :
    (∀ i : ℕ, 0 < i → ∃ j : ℕ, collatz^[j] i = 1) →
    ∃ b : ℕ → ℕ,
      (∀ i : ℕ, 0 < i → b i ∈ ({1, 2, 4} : Finset ℕ) ∧
        ∀ c : ℕ, (∀ᶠ k : ℕ in atTop, collatz^[3 * k] i = c) ↔ c = b i) ∧
      ∀ n : ℕ, 0 < n → ∀ᶠ k : ℕ in atTop, term (collatz^[3 * k]) n = term b n := by
  sorry

end OMA.S_oeis_a076087
