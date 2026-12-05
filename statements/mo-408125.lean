import Mathlib

/-!
# Small inverse powers of 2 modulo powers of 3

Source: https://mathoverflow.net/questions/408125
Credit: Sudharsan Rajendiran

For T ≥ 1 let A_T be the set of residues 2^(-t) mod 3^n (taken in [0, 3^n)) for t = 1, ..., T.
The asker (MathOverflow question 408125) asks, in the concrete case T = n: for sufficiently
large n, can one take R > c 3^n / n^2 for some constant c, i.e. is min A_n > c 3^n / n^2?
The asker supports a positive answer with a random-model heuristic and numerical simulations
suggesting R = Θ(3^n / n^2); we state that positive direction.

Formalization: 2^(-t) mod 3^n is ((2 : ZMod (3^n))⁻¹ ^ t).val, the representative in [0, 3^n)
of the inverse of 2^t (2 is a unit modulo 3^n). The claim: there is a real c > 0 such that for
all sufficiently large n and every t with 1 ≤ t ≤ n, this residue exceeds c 3^n / n^2.
-/

namespace OMA.S_mo_408125

/-- The residue of 2^(-t) modulo 3^n, as a natural number in [0, 3^n). -/
def invPow2 (n t : ℕ) : ℕ :=
  (((2 : ZMod (3 ^ n))⁻¹) ^ t).val

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ t ∈ Finset.Icc 1 n, c * (3 : ℝ) ^ n / (n : ℝ) ^ 2 < (invPow2 n t : ℝ) := by
  sorry

end OMA.S_mo_408125
