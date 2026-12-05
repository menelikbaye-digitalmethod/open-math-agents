import Mathlib

/-!
Source: https://mathoverflow.net/questions/389414
Credit: @joaonevess

Is there a straightforward way to compute $\det(\tau R_n/\theta_n)$,
or equivalently to compute $\det R_n$?

We take the equivalent determinant computation explicitly requested by
the question, for the action R_n of the universal R-matrix on V_n ⊗ V_n.
The score-two answer computes det R_n = 1 by triangularity and cancellation
of the weights in the Cartan factor.

We use the generic type-I quantum group with q an indeterminate and
t = q^(1/2), working over ℂ(t). The standard R-matrix convention follows
Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, Exercise 8.3.13
(https://math.mit.edu/~etingof/egnobookfinal.pdf). In the divided-power
weight basis v₀ through vₙ of the highest-weight-n irrep, H has weights
n − 2i, E sends vᵢ to [n − i + 1]_q vᵢ₋₁, and F sends vᵢ to
[i + 1]_q vᵢ₊₁, with zero at the respective endpoints.

The matrix is the action of the explicit universal R-matrix expansion:
the left factor q^(H ⊗ H / 2) is diagonal, and the kth term of the
right factor is q^(k(k−1)/2) (q−q⁻¹)^k E^k ⊗ F^k / [k]_q!.
Only k ≤ n can contribute since E and F lower and raise the respective
indices within a basis of n + 1 vectors. The row and column are the
output and input tensor basis indices in lexicographic order. The
entries include the full ladder coefficients and the Cartan factor.

The scratch proof checks the diagonal entries, vanishing below the
diagonal, and the sum of the Cartan exponents.
-/

open scoped BigOperators

namespace OMA.S_mo_389414

abbrev Coeff := RatFunc ℂ

noncomputable def rootQ : Coeff := RatFunc.X

noncomputable def q : Coeff := rootQ ^ 2

noncomputable def qInt (m : ℕ) : Coeff :=
  (q ^ m - (q⁻¹) ^ m) / (q - q⁻¹)

noncomputable def qFactorial (k : ℕ) : Coeff :=
  ∏ s ∈ Finset.range k, qInt (s + 1)

abbrev Index (n : ℕ) := Fin (n + 1) ×ₗ Fin (n + 1)

def weight (n : ℕ) (i : Fin (n + 1)) : ℤ :=
  (n : ℤ) - 2 * (i.val : ℤ)

noncomputable def ladderEntry (n k : ℕ) (out inp : Index n) : Coeff :=
  let (i, j) := ofLex inp
  let (i', j') := ofLex out
  if i'.val + k = i.val ∧ j.val + k = j'.val then
    (rootQ ^ (k * (k - 1)) * (q - q⁻¹) ^ k / qFactorial k) *
      (∏ s ∈ Finset.range k, qInt (n + 1 - i.val + s)) *
      (∏ s ∈ Finset.range k, qInt (j.val + s + 1))
  else 0

noncomputable def rMatrix (n : ℕ) : Matrix (Index n) (Index n) Coeff :=
  fun out inp =>
    rootQ ^ (weight n (ofLex out).1 * weight n (ofLex out).2) *
      ∑ k ∈ Finset.range (n + 1), ladderEntry n k out inp

theorem main : ∀ n : ℕ, (rMatrix n).det = 1 := by
  sorry

end OMA.S_mo_389414

