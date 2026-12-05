import Mathlib

/-!
# Is the closure of {X : ρ(M - NX) < 1} equal to {X : ρ(M - NX) ≤ 1}?

Source: https://mathoverflow.net/questions/302001 (user1101010, CC BY-SA 4.0).
Credit: @jeremyfo

The source: suppose `M`, a real `n × n` matrix, and `N`, a real `n × m` matrix, are fixed with
`N ≠ 0`. Let `E` be the set of real `m × n` matrices `X` with `ρ(M - NX) < 1`, where `ρ` is
the spectral radius. Is the closure of `E` equal to the set `F` of real `m × n` matrices `X`
with `ρ(M - NX) ≤ 1`? The source assumes that `E` is not empty.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The spectral radius of a real square matrix is the largest absolute value of its complex
  eigenvalues. Here it is Mathlib's `spectralRadius ℂ` of the matrix with its entries mapped
  to `ℂ`.
* The space of `m × n` matrices carries its usual topology (the product topology).

Status (not part of the statement): the author links a version of the question on Mathematics
Stack Exchange (question 2796299), where an answer claims a proof that the closure of `E` is
equal to `F`.
-/

namespace OMA.S_mo_302001

/-- The spectral radius of a real square matrix: the largest absolute value of its complex
eigenvalues. -/
noncomputable def rho {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  spectralRadius ℂ (A.map (algebraMap ℝ ℂ))

theorem main :
    ∀ (n m : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ), N ≠ 0 →
      {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1}.Nonempty →
      closure {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1} =
        {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} := by
  sorry

end OMA.S_mo_302001
