import Mathlib

/-!
# finitely many orbits of integer solutions module unimodular groups

Source: https://mathoverflow.net/questions/83982
Credit: @pankajarm

What is stated: for the Lorentzian form Q = diag(1,...,1,-1) in n + 1 = 9 variables (n = 8), the
asker records that the integer solutions (0,0,0,0,0,0,0,0,1) and (1,1,1,1,1,1,1,1,3) of
Q[x] = x^t Q x = -1 lie in different orbits of Gamma = O(n,1) cap M(n+1, Z), so that there are
at least two orbits for n = 8. `main` states exactly this: both vectors satisfy Q[x] = -1
(first two conjuncts), and no integer matrix g with g^t Q g = Q sends one of them to the other,
in either direction (last conjunct).
Reading choices: Gamma is the set of 9 x 9 integer matrices g with g^t Q g = Q, acting on column
vectors by left multiplication (`Matrix.mulVec`); Q[x] is written as the dot product of x with
Q x. Both directions (g u = v and g v = u) are excluded, although one follows from the other
because Gamma is a group.
Asks left out: the main ask (the number of orbits in the Hermitian case, for U(n,1) over the ring
of integers of an imaginary quadratic field) is not covered, nor are the asker's guesses that
there is exactly one orbit for 2 <= n <= 7 and exactly two for n = 8; only the recorded fact
that the two named vectors are inequivalent for n = 8 is stated.
How it is settled: proved in the proof file by a parity argument: v = (1,...,1,3) is a
characteristic vector (Q(v,y) and Q[y] have the same parity for all integer y), while
u = (0,...,0,1) is not, and this property is preserved by Gamma.
-/

namespace OMA.S_mo_83982

/-- The Lorentzian form diag(1,1,1,1,1,1,1,1,-1). -/
def Q : Matrix (Fin 9) (Fin 9) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 1, -1]

/-- The solution (0,0,0,0,0,0,0,0,1). -/
def u : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The solution (1,1,1,1,1,1,1,1,3). -/
def v : Fin 9 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 3]

theorem main :
    u ⬝ᵥ (Q.mulVec u) = -1 ∧ v ⬝ᵥ (Q.mulVec v) = -1 ∧
    ¬ ∃ g : Matrix (Fin 9) (Fin 9) ℤ,
        g.transpose * Q * g = Q ∧ (g.mulVec u = v ∨ g.mulVec v = u) := by sorry

end OMA.S_mo_83982
