import Mathlib

/-!
# A087482: Number of binary polynomials of degree n irreducible over the integers

Source: https://oeis.org/A087482
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(n) is the number of binary polynomials (coefficients in {0, 1}) of degree n
that are irreducible over Z. Odlyzko-Poonen conjecture (proved by Kogler):
a(n) ~ 2^(n-1) as n -> infinity.
-/

namespace OMA.S_oeis_a087482

open Polynomial Filter Topology

/-- The polynomial `x^n + ∑_{i < n} c_i x^i` in `ℤ[X]` from a bit-function `c : Fin n → Bool`. -/
noncomputable def binaryPoly (n : ℕ) (c : Fin n → Bool) : ℤ[X] :=
  X ^ n + ∑ i : Fin n, if c i then X ^ (i : ℕ) else 0

/-- The number of binary polynomials of degree `n` irreducible over `ℤ`. -/
noncomputable def a (n : ℕ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun c : Fin n → Bool => Irreducible (binaryPoly n c))).card

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a087482
