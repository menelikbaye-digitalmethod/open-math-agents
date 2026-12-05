import Mathlib

/-!
# Squares of a quadratic extension lying in the base field

Source: https://arxiv.org/abs/2205.15907, Lemma 2.6 (Gabriele Nebe, "On orthogonal discriminants
of characters")

Let K be a field, δ a nonzero element of K and L = K[√δ]. Then the nonzero elements of K that
are squares in L are exactly the nonzero squares of K together with the products of δ with
nonzero squares of K, that is (Lˣ)² ∩ Kˣ = (Kˣ)² ∪ δ (Kˣ)².

Modelling notes. The paper states the lemma for a number field K; the argument only uses that 2
is invertible, so K is any field of characteristic different from 2. The extension L = K[√δ] is
any field L with a K-algebra structure and an element s with s² = δ that generates L as a
K-algebra. As in the paper, δ is not assumed to be a non-square (if it is a square then L = K).
Both sides are written as subsets of K, the left side being the set of nonzero y in K whose image
in L is the square of a nonzero element of L. This is the paper's auxiliary Lemma 2.6, not its
main theorem on orthogonal discriminants of characters of solvable groups.
-/

namespace OMA.S_arxiv_2205_15907

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], (2 : K) ≠ 0 →
    ∀ (δ : K) (s : L), δ ≠ 0 → s ^ 2 = algebraMap K L δ → Algebra.adjoin K {s} = ⊤ →
      {y : K | y ≠ 0 ∧ ∃ x : L, x ≠ 0 ∧ x ^ 2 = algebraMap K L y} =
        {y : K | ∃ a : K, a ≠ 0 ∧ y = a ^ 2} ∪ {y : K | ∃ a : K, a ≠ 0 ∧ y = δ * a ^ 2} := by
  sorry

end OMA.S_arxiv_2205_15907
