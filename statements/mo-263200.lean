import Mathlib

/-!
# Combinatorial identification of even and odd theta characteristics with unordered pairs

Source: https://mathoverflow.net/questions/263200

The source asks for an identification of even and odd spin structures of genus g
with two-element subsets of sets of size 2^g + 1 and 2^g, respectively.

Formalization notes:
* We use the coordinate model in the question. After choosing a symplectic basis, the
  characteristic is indexed by a pair of binary g-vectors, the coordinates of η in
  q = q₀ + ⟨·, η⟩. Its Arf invariant q₀(η) is the dot product of the two vectors.
* The ground set for odd characteristics is the set of binary g-vectors. For even
  characteristics it is the same set with one extra point, represented by none.
* An unordered pair is a finset of cardinality two. The result concerns the
  combinatorial identification asked for in the source.
-/

namespace OMA.S_mo_263200

open scoped BigOperators

abbrev BinaryVector (g : ℕ) := Fin g → ZMod 2

abbrev Characteristic (g : ℕ) := BinaryVector g × BinaryVector g

def parity {g : ℕ} (c : Characteristic g) : ZMod 2 :=
  ∑ i, c.1 i * c.2 i

abbrev Pairs (α : Type) := {s : Finset α // s.card = 2}

theorem main : ∀ g : ℕ,
    Nonempty ({c : Characteristic g // parity c = 0} ≃
      Pairs (Option (BinaryVector g))) ∧
    Nonempty ({c : Characteristic g // parity c = 1} ≃
      Pairs (BinaryVector g)) := by
  sorry

end OMA.S_mo_263200
