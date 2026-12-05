import Mathlib

/-!
# Why there is no relaxation method for Jacobi linear system iterative methods?

Source: https://mathoverflow.net/questions/321121/why-there-is-no-relaxation-method-for-jacobi-linear-system-iterative-methods
Credit: @xor2k

The question (MathOverflow 321121) reads in part:
  However, once we introduce a relaxation parameter $\omega$, things might change. Or, if they
  do not improve can anyone show why doing a Jacobi-based relaxation would be a bad idea? That is
  x_{k+1} = (1 - omega) x_k + omega Jacobi_Iteration(x_k)
  does not converge faster in any situation that
  x_{k+1} = (1 - omega) x_k + omega Gauss_Seidel_Iteration(x_k) ?

What is stated: the suspicion of the question in its weakest form, with convergence against
non-convergence as the measure of speed and the same relaxation parameter on both sides: for every
square real system A x = b with nonzero diagonal entries and every real omega, if the relaxed Jacobi
iteration (JOR) converges from every starting vector, then the relaxed Gauss-Seidel iteration (SOR)
converges from every starting vector.

Conventions:
* The JOR step is x_{k+1} i = (1 - omega) x_k i + omega (b i - sum over j different from i of
  A i j x_k j) / A i i, written after multiplication by A i i.
* The SOR step is the same with the new values x_{k+1} j for j < i in the sum (forward
  substitution), again written after multiplication by A i i. As the diagonal entries are nonzero,
  each step determines x_{k+1} uniquely from x_k, so a sequence with the property `IsJOR` (or
  `IsSOR`) is exactly the run of the method from the starting vector x 0.
* Converges: the sequence of vectors has a limit in the product topology.
-/

namespace OMA.S_mo_321121

/-- `x` is a run of the relaxed Jacobi method (JOR) with parameter `ω` for `A x = b`. -/
def IsJOR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ω : ℝ)
    (x : ℕ → Fin n → ℝ) : Prop :=
  ∀ k i, A i i * x (k + 1) i =
    (1 - ω) * (A i i * x k i) + ω * (b i - ∑ j ∈ Finset.univ.filter (· ≠ i), A i j * x k j)

/-- `x` is a run of the relaxed Gauss-Seidel method (SOR) with parameter `ω` for `A x = b`. -/
def IsSOR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ω : ℝ)
    (x : ℕ → Fin n → ℝ) : Prop :=
  ∀ k i, A i i * x (k + 1) i =
    (1 - ω) * (A i i * x k i) + ω * (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x (k + 1) j
      - ∑ j ∈ Finset.univ.filter (i < ·), A i j * x k j)

/-- Relaxed Jacobi never converges where relaxed Gauss-Seidel with the same parameter fails. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ω : ℝ), (∀ i, A i i ≠ 0) →
      (∀ x : ℕ → Fin n → ℝ, IsJOR A b ω x → ∃ y, Filter.Tendsto x Filter.atTop (nhds y)) →
      ∀ x : ℕ → Fin n → ℝ, IsSOR A b ω x → ∃ y, Filter.Tendsto x Filter.atTop (nhds y) := by
  sorry

end OMA.S_mo_321121
