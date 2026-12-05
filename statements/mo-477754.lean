import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Does the Kendall Gram matrix determine a finite group?

Source: https://mathoverflow.net/questions/477754/
An enumeration identifies a finite group with `Fin n`. The signed comparison
matrix is the source's `φ` applied to the left regular permutation, and `feature`
is its normalization by `sqrt (n * (n - 1))`. The double sum defining `gram` is
exactly the Frobenius inner product of two feature matrices.

The final source question allows a permutation of the columns of one Gram
matrix. We restrict to n ≥ 2, the domain of the nonzero normalization.
The counterexample also has identical Gram matrices with no permutation,
so it does not depend on this choice of relabeling convention.
-/

namespace OMA.S_mo_477754

/-- An entry of the signed comparison matrix of left multiplication by `a`. -/
def comparison {n : ℕ} (G : Group (Fin n)) (a i j : Fin n) : ℤ :=
  (if G.mul a i > G.mul a j then 1 else 0) -
    (if G.mul a i < G.mul a j then 1 else 0)

noncomputable def feature {n : ℕ} (G : Group (Fin n)) (a i j : Fin n) : ℝ :=
  (comparison G a i j : ℝ) / Real.sqrt ((n : ℝ) * (n - 1))

noncomputable def gram {n : ℕ} (G : Group (Fin n)) (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, feature G a i j * feature G b i j

/-- A bijection preserving multiplication is a group isomorphism. -/
def Isomorphic {n : ℕ} (G H : Group (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ a b, e (G.mul a b) = H.mul (e a) (e b)

theorem main :
    ∀ (n : ℕ) (G H : Group (Fin n)), 2 ≤ n →
      (∃ p : Equiv.Perm (Fin n), ∀ a b, gram G a b = gram H a (p b)) →
      Isomorphic G H := by
  sorry

end OMA.S_mo_477754
