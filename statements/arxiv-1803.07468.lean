import Mathlib

/-!
# Parameters of positive and negative equiangular tight frames

Source: https://arxiv.org/abs/1803.07468, Theorem 3.1 (Matthew Fickus and John Jasper,
"Equiangular tight frames from group divisible designs")

Definition 1.1 of the paper: for integers 1 < D < N, the pair (D, N) is of type (K, L, S), with
K and S integers and L either 1 or -1, when D = (S / K) [S (K - 1) + L] and
N = (S + L) [S (K - 1) + L].

Theorem 3.1, the arithmetic part formalized here: if 1 < D < N and (D, N) is of type (K, L, S),
then S is the square root of D (N - 1) / (N - D), S is at least 2, and K = N S / (D (S + L)).
Conversely, if 1 < D < N, L is 1 or -1, and these two expressions for S and K are integers, then
(D, N) is of type (K, L, S).

Modelling notes. Everything is stated over the integers with the divisions cleared: the equation
for D reads K * D = S * (S * (K - 1) + L) together with K ≠ 0, the square root identity reads
0 ≤ S and S ^ 2 * (N - D) = D * (N - 1), and the formula for K reads
K * (D * (S + L)) = N * S (in the converse the denominator D * (S + L) is automatically nonzero,
since the square root is then at least 2). The paper's proof takes S to be positive; this is part
of the definition here, and it is needed, because replacing (L, S) by (-L, -S) leaves D and N
unchanged while S would no longer be the square root. The final part of Theorem 3.1, on the
norms and the tight frame constant of a suitably scaled equiangular tight frame and of its
Naimark complements, is not formalized. The existence questions for equiangular tight frames
discussed in the paper are not what is stated.
-/

namespace OMA.S_arxiv_1803_07468

/-- Definition 1.1: the pair (D, N) is of type (K, L, S), where L is 1 or -1 and S is positive.
The equation D = (S / K) [S (K - 1) + L] is written with the division by K cleared. -/
def IsType (D N K L S : ℤ) : Prop :=
  (L = 1 ∨ L = -1) ∧ 0 < S ∧ K ≠ 0 ∧
    K * D = S * (S * (K - 1) + L) ∧ N = (S + L) * (S * (K - 1) + L)

theorem main :
    (∀ D N K L S : ℤ, 1 < D → D < N → IsType D N K L S →
      S ^ 2 * (N - D) = D * (N - 1) ∧ 2 ≤ S ∧ K * (D * (S + L)) = N * S) ∧
    (∀ D N K L S : ℤ, 1 < D → D < N → (L = 1 ∨ L = -1) →
      0 ≤ S → S ^ 2 * (N - D) = D * (N - 1) → K * (D * (S + L)) = N * S →
      IsType D N K L S) := by
  sorry

end OMA.S_arxiv_1803_07468
