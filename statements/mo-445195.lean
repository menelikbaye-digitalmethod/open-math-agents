import Mathlib

/-!
# The dominant eigenvalue of a real Ginibre matrix is rarely simple in modulus

Source: https://mathoverflow.net/questions/445195

Credit: Sudharsan Rajendiran

Let `X_n` be an `n × n` real matrix with independent standard normal entries and eigenvalues
`λ₁, …, λₙ` ordered so that `|λ₁| ≤ … ≤ |λₙ|`. Let `p_n` be the probability that
`|λₙ| > |λₙ₋₁|` (then `λₙ` is real). The asker asks whether `p_n → 0` and reports that computer
calculations suggest `p_n → 0` (a comment estimates `p_n √n ≈ 2π`). We state `p_n → 0`.

Formalization conventions.
* Eigenvalues are the complex roots of the characteristic polynomial, with multiplicity.
* `|λₙ| > |λₙ₋₁|` means: some eigenvalue `z` has strictly larger modulus than every other
  eigenvalue in the multiset obtained by removing one copy of `z`.
* The entries form a function `Fin n × Fin n → ℝ` distributed according to the product of
  standard Gaussian measures `gaussianReal 0 1`; `p_n` is the (outer) measure of the event.
-/

namespace OMA.S_mo_445195

open MeasureTheory ProbabilityTheory Filter Topology

/-- Complex eigenvalues (with multiplicity) of a real square matrix. -/
noncomputable def eigs (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Multiset ℂ :=
  (A.map (algebraMap ℝ ℂ)).charpoly.roots

/-- The largest modulus is attained by exactly one eigenvalue (counted with multiplicity). -/
def DomSimple (s : Multiset ℂ) : Prop :=
  ∃ z ∈ s, ∀ w ∈ s.erase z, ‖w‖ < ‖z‖

/-- `p_n`: the probability that an `n × n` real Ginibre matrix has `|λₙ| > |λₙ₋₁|`. -/
noncomputable def p (n : ℕ) : ENNReal :=
  (Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1)
    {f | DomSimple (eigs n (Matrix.of fun i j => f (i, j)))}

theorem main : Tendsto p atTop (𝓝 0) := by
  sorry

end OMA.S_mo_445195
