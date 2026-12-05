import Mathlib

/-!
# Irreducible non-singular M-matrices and complex numbers

Source: https://mathoverflow.net/questions/57680
Credit: @joaonevess

The setting, quoted: a non-singular M-matrix that is irreducible has a strictly positive inverse
(all entries `> 0`); an M-matrix is a matrix that has eigenvalues with positive real part, and the
off-diagonal entries are non-positive; a matrix `A` is irreducible iff there does not exist a
permutation matrix `P` such that `Pᵀ A P = [[B, C], [0, D]]`. Then:

> Consider the M-matrix $M=sI-L$, where $s > 0$ and $L$ is a symmetric semi-definite non-negative
> and irreducible matrix. What happens if I consider $s \in \mathbb{C}$, with $real (s) > 0$?
> Can I claim that the real part of $(sI-L)^{-1}$ is also positive?

`main` is the claim that the answer to the last question is yes: for every such `L` and every
complex `s` with `Re s > 0` for which `M = sI - L` is an M-matrix in the asker's sense (every
eigenvalue of `M` has positive real part; the off-diagonal entries `-L_ij` are automatically
`≤ 0`), every entry of the real part of `(sI - L)⁻¹` is `> 0`, as for a strictly positive
inverse.

Which answer settles it: the only answer (score 1) just points to H-matrices for the last
question; the claim is settled here by an explicit counterexample, which is `OMA.disproof`:
`L = [[1, 1], [1, 1]]` (symmetric, positive semi-definite with eigenvalues `0, 2`, non-negative,
irreducible since it has no zero entry) and `s = 3 + 3i`. Then `Re s = 3 > 0`, the eigenvalues
of `sI - L` are `s` and `s - 2`, with real parts `3` and `1`, and the off-diagonal entry of
`(sI - L)⁻¹` is `1 / (s (s - 2)) = 1 / (-6 + 12i)`, whose real part is `-1/30 < 0`. (For real
`s > 2` the inverse of `sI - L` is indeed strictly positive.)

How the notions are read:
* `L` is a real `n × n` matrix for any `n`; symmetric is `L.IsSymm`, semi-definite is Mathlib's
  `L.PosSemidef` (symmetric with `xᵀ L x ≥ 0`), non-negative means every entry is `≥ 0`.
* Irreducible is the question's definition `Irred`: no permutation `σ` and split `0 < m < n`
  make the lower left block of `Pᵀ L P` (the entries `L (σ i) (σ j)` with `i ≥ m > j`) zero.
* The M-matrix hypothesis of the setting is kept for complex `s` as the asker defines M-matrices:
  every eigenvalue (element of the spectrum) of the complex matrix `M = sI - L` has positive real
  part. Since `main` keeps this hypothesis besides `Re s > 0`, refuting `main` also refutes the
  reading that assumes only `Re s > 0`.
* Positive is entrywise `> 0`, as in the first sentence of the post; `M⁻¹` is Mathlib's matrix
  inverse (`M` is invertible here, since `0` is not an eigenvalue).

Left out: the sentence What happens if I consider complex `s` (it introduces the precise question
that follows) and the last question, whether there is an extension of M-matrices to complex
numbers (a request for a notion, not a precise claim; the answer points to H-matrices).

Data check (numpy, not part of the file): for `s = 3 + 3i`, `inv([[s - 1, -1], [-1, s - 1]])` has
diagonal entries `0.1333 - 0.2333i` and off-diagonal entries `-0.0333 - 0.0667i`, and the
eigenvalues of `sI - L` are `3 + 3i` and `1 + 3i`; for real `s = 2.5, 3, 5` all entries of the
inverse are positive.
-/

namespace OMA.S_mo_57680

open Matrix

/-- Irreducible as in the question: no permutation matrix `P` gives `Pᵀ A P` the block form
`[[B, C], [0, D]]` with square diagonal blocks `B`, `D` of positive size. With `P` the
permutation matrix of `σ`, the entry `(i, j)` of `Pᵀ A P` is `A (σ i) (σ j)`. -/
def Irred {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ¬ ∃ σ : Equiv.Perm (Fin n), ∃ m : ℕ, 0 < m ∧ m < n ∧
    ∀ i j : Fin n, m ≤ (i : ℕ) → (j : ℕ) < m → A (σ i) (σ j) = 0

/-- `M = sI - L`, as a complex matrix. -/
noncomputable def M {n : ℕ} (s : ℂ) (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  s • (1 : Matrix (Fin n) (Fin n) ℂ) - L.map (fun x : ℝ => (x : ℂ))

/-- For `L` symmetric, positive semi-definite, non-negative and irreducible, and complex `s`
with `Re s > 0` such that `sI - L` is an M-matrix, every entry of `(sI - L)⁻¹` has positive real
part. -/
theorem main : ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ), L.IsSymm → L.PosSemidef →
    (∀ i j, 0 ≤ L i j) → Irred L →
    ∀ s : ℂ, 0 < s.re → (∀ μ ∈ spectrum ℂ (M s L), 0 < μ.re) →
      ∀ i j, 0 < ((M s L)⁻¹ i j).re := by
  sorry

end OMA.S_mo_57680
