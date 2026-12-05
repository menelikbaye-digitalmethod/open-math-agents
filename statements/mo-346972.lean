import Mathlib

/-!
# How large a subset of F_q^d can determine all determinants?

Source: https://mathoverflow.net/questions/346972
Credit: @zarnab222-dev

This states the cases d = 2 and q = 2, 3 of the claim in the source's comment. The comment
says: for a subset Q of M_d(F_q) and S = {det A : A in Q}, the minimum cardinality of Q such
that S = F_q for sure is N = q^(d^2) - |GL_d(F_q)|/(q-1) + 1. Stated here: for 2 x 2 matrices
over ZMod q with q = 2, 3, the least m such that every set Q of at least m matrices has every
element of the field as a determinant is N(q, 2), where |GL_d(F_q)| is written as the product
of q^d - q^i over i < d.
-/

namespace OMA.S_mo_346972

/-- Every set of at least m matrices in M_d(K) realizes every determinant. -/
def Covers (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (d m : ℕ) : Prop :=
  ∀ Q : Finset (Matrix (Fin d) (Fin d) K), m ≤ Q.card → ∀ c : K, ∃ A ∈ Q, A.det = c

/-- The order of GL_d(F_q). -/
def cardGL (q d : ℕ) : ℕ := ∏ i ∈ Finset.range d, (q ^ d - q ^ i)

/-- The claimed minimum q^(d^2) - |GL_d(F_q)|/(q-1) + 1. -/
def N (q d : ℕ) : ℕ := q ^ (d ^ 2) - cardGL q d / (q - 1) + 1

theorem main :
    IsLeast {m : ℕ | Covers (ZMod 2) 2 m} (N 2 2) ∧
    IsLeast {m : ℕ | Covers (ZMod 3) 2 m} (N 3 2) := by
  sorry

end OMA.S_mo_346972
