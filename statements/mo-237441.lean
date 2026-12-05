import Mathlib

/-!
# Ordered cross ratios of the uniform matroid

Source: snaleimath, https://mathoverflow.net/questions/237441 (2016).
In the rank `d` uniform matroid on `Fin m`, a circuit is exactly a `(d+1)`-subset.
A symbol below records its union `S` and the four circuits, in order. Recording
`S` does not add multiplicity: the entries lie in `S` of size `d+2`, and both
kinds of symbol require at least two distinct entries. Two different subsets
of size `d+1` inside `S` already exhaust `S` between them. Conversely each
symbol in the question has this representation, with `S` its union.

`key` labels the circuits by their position in an arbitrary enumeration; one
can extend these distinct labels to all other subsets, so requiring global
injectivity loses no orders on the circuits. For the square-bracket symbols
only the four cross-pair equalities are forbidden. For round brackets the
source gives three strict inequalities: in particular the second entry *can*
coincide with the third or fourth. No quotient by additional symmetries.
-/
namespace OMA.S_mo_237441

abbrev Support (m d : ℕ) := {S : Finset (Fin m) // S.card = d+2}
abbrev LocalCircuit {m : ℕ} (d : ℕ) (S : Finset (Fin m)) :=
  {U : Finset (Fin m) // U ⊆ S ∧ U.card = d+1}

abbrev SquareSymbols (m d : ℕ) := Σ S : Support m d,
  {f : Fin 4 → LocalCircuit d S.val //
    f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3}

abbrev RoundSymbols (m d : ℕ) (key : Finset (Fin m) → ℕ) := Σ S : Support m d,
  {f : Fin 4 → LocalCircuit d S.val //
    key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
    key (f 0).val < key (f 2).val}

theorem main : ∀ (m d : ℕ), d ≤ m → ∀ key : Finset (Fin m) → ℕ,
    Function.Injective key →
    Nat.card (SquareSymbols m d) = m.choose (d+2) *
      (2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4) ∧
    Nat.card (RoundSymbols m d key) = m.choose (d+2) *
      (2*(d+2).choose 3 + 3*(d+2).choose 4) := by
  sorry

end OMA.S_mo_237441
