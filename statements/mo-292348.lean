import Mathlib

/-!
# Entry-wise interpolation of operators on ℓ²(ℕ)

Source: https://mathoverflow.net/questions/292348

The question: suppose `A` and `B` are bounded linear operators on `ℓ²(ℕ)` whose matrices
`(a m n)` and `(b m n)` with respect to the standard orthonormal basis have non-negative
entries. Then for every `λ ∈ [0,1]` the matrix `(a m n ^ λ * b m n ^ (1 - λ))` gives rise to
a bounded operator `C_λ` on `ℓ²(ℕ)` and `‖C_λ‖ ≤ ‖A‖ ^ λ * ‖B‖ ^ (1 - λ)` (operator norms).

Which part is formalized. The question text asks for an interpolation-theoretic proof of
this estimate and, as a second open-ended part, for a description of all functions `φ`
with a similar inequality. Neither request is a single precise claim; the one precise
mathematical claim of the question is the displayed estimate itself (the statement the
asker wants proved), and that is what `main` states: existence of the bounded operator
`C_λ` with the prescribed matrix, together with the norm inequality.

Conventions.
* `ℓ²(ℕ)` is the complex Hilbert space `lp (fun _ : ℕ => ℂ) 2`; operators are continuous
  `ℂ`-linear maps and `‖·‖` is the operator norm.
* The standard basis vector `e n` is `lp.single 2 n 1`; the `(m, n)` matrix entry of an
  operator `T` is the `m`-th coordinate of `T (e n)`, i.e. `⟪e m, T (e n)⟫`.
* Non-negative entries: the entries of `A` and `B` are (the complex casts of) non-negative
  real numbers `a m n`, `b m n`.
* `λ` is a real number `t` with `0 ≤ t ≤ 1`, endpoints included. Powers are real powers
  `Real.rpow`; Mathlib has `0 ^ 0 = 1` and `0 ^ s = 0` for `s ≠ 0`, so at the endpoints
  `t = 1` and `t = 0` the matrix is exactly that of `A`, respectively `B`, also at entries
  where the other matrix vanishes.
-/

namespace OMA.S_mo_292348

/-- The complex Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The `(m, n)` entry of the matrix of a bounded operator on `ℓ²(ℕ)` with respect to the
standard orthonormal basis: the `m`-th coordinate of the image of the `n`-th basis vector. -/
noncomputable def entry (T : L2 →L[ℂ] L2) (m n : ℕ) : ℂ :=
  T (lp.single 2 n (1 : ℂ)) m

theorem main :
    ∀ (A B : L2 →L[ℂ] L2) (a b : ℕ → ℕ → ℝ),
      (∀ m n, 0 ≤ a m n) → (∀ m n, 0 ≤ b m n) →
      (∀ m n, entry A m n = (a m n : ℂ)) →
      (∀ m n, entry B m n = (b m n : ℂ)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∃ C : L2 →L[ℂ] L2,
          (∀ m n, entry C m n = ((a m n ^ t * b m n ^ (1 - t) : ℝ) : ℂ)) ∧
          ‖C‖ ≤ ‖A‖ ^ t * ‖B‖ ^ (1 - t) := by
  sorry

end OMA.S_mo_292348
