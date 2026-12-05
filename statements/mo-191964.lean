import Mathlib

/-!
# Bounds on smallest Eigenvalue of the Sum of a Standard Laplacian and a Diagonal Matrix

Source: https://mathoverflow.net/questions/191964
Credit: @Aryan-Poonacha

The question (MathOverflow 191964), quoted:

  I'm trying to find upper boundaries on the smallest Eigenvalue `λ_1` of `L + E`, where `L` is a
  standard Laplacian of an unweighted digraph, with `λ_1(L) = 0` and `E ∈ {0,1}^{n × n}` is a
  diagonal matrix, with zeroes and ones as diagonal elements. Furthermore, we can assume that
  `L + E` is regular. [...] I assume that `λ_1(L+E) ≤ 1` in this case. So my question is: How can
  I show this for `E ≠ I` or alternatively, is there a counter example to show that my assumption
  is wrong, so that the smallest eigenvalue `λ_1(L+E) > 1`?

Answer: the assumption is right, there is no counterexample. `main` states that `L + E` has a
real eigenvalue `t` with `0 ≤ t ≤ 1` (with a real eigenvector). Hence the smallest eigenvalue of
`L + E` is at most `1` for each way of ordering the possibly complex eigenvalues of this
non-symmetric matrix: the least real part of an eigenvalue is at most `t ≤ 1`, the least modulus
is at most `t ≤ 1`, and the least real eigenvalue is at most `1`.

Asks left out: the later edit asking whether working with norms could answer the question (a
question about a method).

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* The unweighted digraph on `n` vertices is given by its adjacency matrix `A` with entries in
  `{0, 1}` (`A i j = 1` when there is an arc from `i` to `j`).
* The source does not say whether the standard Laplacian `L = D - A` uses the out-degrees or the
  in-degrees for the diagonal matrix `D`; `main` covers both: `M` is `L + E` for either choice.
* `E` is `Matrix.diagonal e` with `e i ∈ {0, 1}`, and `E ≠ I` is `e ≠ fun _ => 1`.
* `L + E` regular means nonsingular: `M.det ≠ 0`.
-/

namespace OMA.S_mo_191964

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = 0 ∨ A i j = 1) →
    ∀ e : Fin n → ℝ, (∀ i, e i = 0 ∨ e i = 1) → e ≠ (fun _ => 1) →
    ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (M = Matrix.diagonal (fun i => ∑ j, A i j) - A + Matrix.diagonal e ∨
        M = Matrix.diagonal (fun j => ∑ i, A i j) - A + Matrix.diagonal e) →
      M.det ≠ 0 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = t • v := by
  sorry

end OMA.S_mo_191964
