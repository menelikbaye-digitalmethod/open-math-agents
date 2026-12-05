import Mathlib

/-!
# Seven consecutive group orders with prescribed numbers of groups

Source: https://oeis.org/A392130, which predicts infinitude from the
Bateman–Horn conjecture. The comments and the listed examples index
the seven group orders as k + i, where i ranges from one to seven.
A list of representatives encodes the number of isomorphism classes.
-/

namespace OMA.S_oeis_a392130

def Isomorphic {n : ℕ} (G H : Group (Fin n)) : Prop :=
  Nonempty (@MulEquiv (Fin n) (Fin n) G.toMul H.toMul)

def ExactlyGroups (n k : ℕ) : Prop :=
  ∃ rep : Fin k → Group (Fin n),
    (∀ i j, Isomorphic (rep i) (rep j) → i = j) ∧
    ∀ G : Group (Fin n), ∃ i, Isomorphic G (rep i)

theorem main :
    {k : ℕ | ∀ i : Fin 7, ExactlyGroups (k + i.val + 1) (i.val + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a392130
