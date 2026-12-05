import Mathlib

/-!
# Enumerating symmetric-group subsets up to Cayley graph isomorphism

Source: https://mathoverflow.net/questions/281390
Credit: @harryxo

The second question asks for an algorithm that lists one representative from
each equivalence class of size-`k` subsets of the symmetric group, where
equivalence means that their Cayley graphs are isomorphic.

Formalization notes:
* The symmetric group on `n` symbols is `Equiv.Perm (Fin n)`. All subsets
  of size `k` are eligible, as in the question.
* The Cayley graphs are Mathlib's unlabelled, undirected simple Cayley graphs.
  The author identifies the undirected case as the main case of interest in
  the source comments. The isomorphism test allows every bijection of vertices.
* The algorithm enumerates length-`k` sublists of the list of all permutations
  of the `n` symbols, then keeps one subset from each Cayley graph isomorphism
  class by exhaustive finite tests.
* The theorem asserts that the output has no duplicates, every output is a
  size-`k` subset, and each size-`k` subset has a unique isomorphic output.
  A disproof would give a failure of this specification for the stated algorithm.
-/

namespace OMA.S_mo_281390

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

def CayleyEquivalent {n : ℕ} (S T : Finset (Permutation n)) : Prop :=
  ∃ e : Equiv.Perm (Permutation n), ∀ x y : Permutation n,
    (SimpleGraph.mulCayley (S : Set (Permutation n))).Adj x y ↔
      (SimpleGraph.mulCayley (T : Set (Permutation n))).Adj (e x) (e y)

instance {n : ℕ} (S T : Finset (Permutation n)) : Decidable (CayleyEquivalent S T) := by
  unfold CayleyEquivalent
  infer_instance

def candidates (n k : ℕ) : List (Finset (Permutation n)) :=
  ((permsOfList (List.finRange n)).sublistsLen k).map List.toFinset

def keepRepresentatives {n : ℕ} : List (Finset (Permutation n)) → List (Finset (Permutation n))
  | [] => []
  | S :: rest =>
    let kept := keepRepresentatives rest
    if kept.any (fun T => decide (CayleyEquivalent S T)) then kept else S :: kept

def representatives (n k : ℕ) : List (Finset (Permutation n)) :=
  keepRepresentatives (candidates n k)

theorem main : ∀ n k : ℕ,
    (representatives n k).Nodup ∧
    (∀ T ∈ representatives n k, T.card = k) ∧
    ∀ S : Finset (Permutation n), S.card = k →
      ∃! T, T ∈ representatives n k ∧ CayleyEquivalent S T := by
  sorry

end OMA.S_mo_281390
