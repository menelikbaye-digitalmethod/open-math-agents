import Mathlib

/-!
# Intersection of plane with Segre

Source: https://mathoverflow.net/questions/423491 (Ben, 28 May 2022)
Credit: @sobrien032

Question.
I would like to know if every linear subspace of dimension $(M-1)(N-1)+(M-1)$ contains in
its intersection with $Seg$ a linear subspace of the form $H \otimes v$, where
$H\subseteq \complex^M$ is a hyperplane and $v \in \complex^N$ is a non-zero vector.

More generally for any $k \in \{1,...,M-1\}$, does every linear subspace of dimension
$(M-1)(N-1)+k$ contain in its intersection with $Seg$ a linear subspace of the form
$H \otimes v$, where $H\subseteq \complex^M$ is a linear subspace of dimension $k$?

`main` states the conjunction of the two affirmative assertions.

Conventions:
* In the quotation `\complex` denotes $\mathbb{C}$.
* The dimensions $M,N$ are positive integers, as in the Segre setting of the question.
  The first assertion includes $M=1$, where a hyperplane has dimension zero. The second
  assertion has an empty range of $k$ in that case. Both assertions include $N=1$.
* `CoordSpace m` is $\mathbb C^m$, and `Ambient M N` is the tensor product over $\mathbb C$
  with the factors in the order given. All subspaces and their dimensions are over
  $\mathbb C$. A hyperplane is a subspace of codimension one.
* For a fixed nonzero $v$ in the second factor, $H\otimes v$ is the linear image of $H$
  under $x\mapsto x\otimes v$. Every element of this image is a pure tensor, including zero.
  Membership of all $x\otimes v$ in $L$ therefore expresses containment in $L\cap Seg$.
* The opening facts about intersection dimensions are background. The statement includes
  both questions, including the $k=1$ case in the second.
-/

namespace OMA.S_mo_423491

/-- Complex coordinate vectors of length `m`. -/
abbrev CoordSpace (m : ℕ) := Fin m → ℂ

/-- The ambient tensor product over the complex numbers. -/
abbrev Ambient (M N : ℕ) := TensorProduct ℂ (CoordSpace M) (CoordSpace N)

/-- The hyperplane assertion and the assertion for all admissible subspace dimensions. -/
theorem main :
    (∀ M N : ℕ, 0 < M → 0 < N →
      ∀ L : Submodule ℂ (Ambient M N),
        Module.finrank ℂ L = (M - 1) * (N - 1) + (M - 1) →
        ∃ (H : Submodule ℂ (CoordSpace M)) (v : CoordSpace N),
          Module.finrank ℂ H + 1 = M ∧ v ≠ 0 ∧
            ∀ x ∈ H, TensorProduct.tmul ℂ x v ∈ L) ∧
    (∀ M N : ℕ, 0 < M → 0 < N →
      ∀ k : ℕ, 1 ≤ k → k ≤ M - 1 →
      ∀ L : Submodule ℂ (Ambient M N),
        Module.finrank ℂ L = (M - 1) * (N - 1) + k →
        ∃ (H : Submodule ℂ (CoordSpace M)) (v : CoordSpace N),
          Module.finrank ℂ H = k ∧ v ≠ 0 ∧
            ∀ x ∈ H, TensorProduct.tmul ℂ x v ∈ L) := by
  sorry

end OMA.S_mo_423491
