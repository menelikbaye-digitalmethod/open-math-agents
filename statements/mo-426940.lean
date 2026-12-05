import Mathlib

/-!
# Rowmotion of matroids

Source: https://mathoverflow.net/questions/426940
Credit: @zarnab222-dev

For an antichain A of a finite poset, the source defines L(R) = {x : x <= y for some y in R},
A^+ = the minimal elements of the complement of L(A) (rowmotion), A^[0] = A and
A^[n+1] = (A^[n])^+. Its example: If Z is a finite set with |Z| = r, and A is the collection of
all k-element subsets of Z, then A^[n] is the collection of all subsets with k+n mod r+2 many
elements. This states the example for every n >= 0 (negative n, defined through the inverse of
rowmotion, is not covered), in the poset of subsets of Z = Fin r ordered by inclusion, for
0 <= k <= r. A layer of size r+1 is empty, as in the source (it is the empty antichain).
-/

namespace OMA.S_mo_426940

/-- L(R): the subsets contained in some member of R. -/
def L {r : ℕ} (R : Finset (Finset (Fin r))) : Finset (Finset (Fin r)) :=
  Finset.univ.filter fun x => ∃ y ∈ R, x ⊆ y

/-- Rowmotion: the minimal elements of the complement of L(A). -/
def plus {r : ℕ} (A : Finset (Finset (Fin r))) : Finset (Finset (Fin r)) :=
  (Finset.univ \ L A).filter fun x => ∀ y ∈ Finset.univ \ L A, y ⊆ x → y = x

/-- All m-element subsets of Fin r. -/
def layer (r m : ℕ) : Finset (Finset (Fin r)) :=
  Finset.univ.filter fun S => S.card = m

theorem main : ∀ r k : ℕ, k ≤ r → ∀ n : ℕ,
    plus^[n] (layer r k) = layer r ((k + n) % (r + 2)) := by
  sorry

end OMA.S_mo_426940
