import Mathlib

/-!
# Adorjan's conjectured relation between quadratic-residue drops and distances
Sources: https://oeis.org/A088195 and https://oeis.org/A088194
Credit: @rgoldman73-dev (Codex).

At each consecutive prime pair q<p where the largest quadratic residue
does not increase, D is its integer first difference and M is its distance
from p. The source conjectures D=-1 implies M=7, and M=3 implies D=0.
Both implications are retained. The residue is defined directly as a
maximum of squares modulo p; neither conjecture is used in its definition.
For primes, including zero among the squares does not affect the maximum.

We follow the distance definition and Observation 6 of Adorjan's linked
2004 paper. The OEIS table prints an initial distance 3 instead of 2 at
the pair (2,3); both conjectured implications hold at that pair either way.
-/

namespace OMA.S_oeis_a088195

noncomputable def largestResidue (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter (fun a : ℕ => IsSquare (a : ZMod p))).sup id

theorem main : ∀ q p : ℕ, q.Prime → p.Prime → q < p →
    (∀ r : ℕ, q < r → r < p → ¬ r.Prime) →
    largestResidue p ≤ largestResidue q →
    (((largestResidue p : ℤ) - largestResidue q = -1 →
      p - largestResidue p = 7) ∧
     (p - largestResidue p = 3 →
      (largestResidue p : ℤ) - largestResidue q = 0)) := by
  sorry

end OMA.S_oeis_a088195
