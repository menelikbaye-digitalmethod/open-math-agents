import Mathlib

/-!
# A limit involving the second Chebyshev function

Source: https://mathoverflow.net/questions/506313
Credit: @caolvchong218

The author writes the term of index `n + 1` using the generalized Laguerre
polynomial of degree `n` and parameter two. The inner limit specifies the
improper integral by its finite truncations.
-/

namespace OMA.S_mo_506313

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The generalized Laguerre polynomial with parameter two, evaluated at `t`. -/
noncomputable def laguerreTwo (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ)

noncomputable def integrand (n : ℕ) (x : ℝ) : ℝ :=
  (Chebyshev.psi x - x) / x ^ 2 * laguerreTwo n (Real.log x)

theorem main :
    ∃ I : ℕ → ℝ,
      (∀ n : ℕ, Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand n x)
        atTop (𝓝 (I n))) ∧
      Tendsto (fun n : ℕ => I n / ((n : ℝ) + 1)) atTop (𝓝 (-1 : ℝ)) := by
  sorry

end OMA.S_mo_506313
