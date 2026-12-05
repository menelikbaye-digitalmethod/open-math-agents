import Mathlib

/-!
# A generalised Sylvester determinant identity for continuant-type matrix polynomials

Source: https://arxiv.org/abs/1805.03603, Proposition 3.2 (Baptiste Chantraine, Lenhard Ng and
Steven Sivek, "Representations, sheaves, and Legendrian (2,m) torus links")

The paper defines noncommutative polynomials P_m and Q_m in variables a_1, ..., a_m by
P_0 = 1, P_1(a_1) = a_1, P_m(a_1, ..., a_m) = P_{m-1}(a_1, ..., a_{m-1}) a_m + P_{m-2}(a_1, ..., a_{m-2})
and
Q_0 = 1, Q_1(a_1) = -a_1, Q_m(a_1, ..., a_m) = -Q_{m-1}(a_2, ..., a_m) a_1 + Q_{m-2}(a_3, ..., a_m).
For example P_2 = 1 + a_1 a_2 and Q_2 = 1 + a_2 a_1. Proposition 3.2: for a field k and n × n
matrices A_1, ..., A_m over k, det P_m(A_1, ..., A_m) = (-1)^(mn) det Q_m(A_1, ..., A_m). The case
m = 2 is Sylvester's determinant identity.

Modelling notes: the variables are given as a sequence `A : ℕ → Matrix (Fin n) (Fin n) K`, indexed
from zero, so `A i` plays the role of A_{i+1}; `P A m` and `Q A m` only depend on `A 0, ..., A (m-1)`.
The shifted arguments in the recursion for Q_m are obtained by shifting the sequence. This is a
result proved in the paper, not the open question recorded with the paper's abstract.
-/

namespace OMA.S_arxiv_1805_03603

/-- `P A m` is P_m(A 0, ..., A (m-1)): P_0 = 1, P_1 = A 0 and
P_{m+2}(A 0, ..., A (m+1)) = P_{m+1}(A 0, ..., A m) * A (m+1) + P_m(A 0, ..., A (m-1)). -/
def P {R : Type*} [Ring R] (A : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => A 0
  | (m + 2) => P A (m + 1) * A (m + 1) + P A m

/-- `Q A m` is Q_m(A 0, ..., A (m-1)): Q_0 = 1, Q_1 = -A 0 and
Q_{m+2}(A 0, ..., A (m+1)) = -Q_{m+1}(A 1, ..., A (m+1)) * A 0 + Q_m(A 2, ..., A (m+1)). -/
def Q {R : Type*} [Ring R] : (ℕ → R) → ℕ → R
  | _, 0 => 1
  | A, 1 => -A 0
  | A, (m + 2) => -Q (fun i => A (i + 1)) (m + 1) * A 0 + Q (fun i => A (i + 2)) m

theorem main : ∀ (K : Type) [Field K] (n m : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) K),
    (P A m).det = (-1) ^ (m * n) * (Q A m).det := by
  sorry

end OMA.S_arxiv_1805_03603
