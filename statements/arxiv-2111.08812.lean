import Mathlib

/-!
# The binomial recurrence for Grassmannian rank predictions

Nicholas J. Kuhn and Christopher J. R. Lloyd, *Computing the Morava K-theory
of real Grassmanians using chromatic fixed point theory*, Lemma 4.1.
https://arxiv.org/abs/2111.08812

At even ambient dimension 2^(n+1) + 2l, the predicted rank is the sum
of the two rank predictions at ambient dimension one less. The parameter
epsilon in the binomial sum is zero for the even dimension and one for
the odd dimension. Binomial coefficients with negative lower index are zero.
-/

namespace OMA.S_arxiv_2111_08812

def chooseInt (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n.choose k.toNat else 0

def predictedRank (n l ε : ℕ) (d : ℤ) : ℕ :=
  ∑ i ∈ Finset.range (l + 1),
    chooseInt (2 ^ (n + 1) - ε) (d - 2 * (i : ℤ)) * l.choose i

theorem main : ∀ n l d : ℕ,
    predictedRank n l 1 d + predictedRank n l 1 ((d : ℤ) - 1) =
      predictedRank n l 0 d := by
  sorry

end OMA.S_arxiv_2111_08812
