import Mathlib

/-!
# Continuum many pairwise non-isomorphic interval-isomorphic lattices on ω

Source: https://mathoverflow.net/questions/339700
Credit: Sudharsan Rajendiran

A lattice `L` is called interval-isomorphic if for all `a < b` in `L` the lattice is
order-isomorphic to its interval `[a, b] = {x | a ≤ x ≤ b}`. The question asks whether there
are `2^ℵ₀` pairwise non-isomorphic interval-isomorphic lattices on the ground set `ω`.
The question has no accepted answer; the only answer (a sketch via countable dense
sublattices of continuous geometries) conjectures that the answer is yes, and we state
that direction.

Conventions:
* The ground set `ω` is `ℕ`; a lattice on it is a `Lattice ℕ` structure.
* `2^ℵ₀` pairwise non-isomorphic lattices is stated as an indexing by `Set ℕ` (a set of
  cardinality `2^ℵ₀`) such that distinct indices give non-isomorphic lattices (there are at
  most `2^ℵ₀` lattice structures on `ℕ`, so this is equivalent to exactly `2^ℵ₀`).
* Lattices are compared up to order isomorphism, which for lattices is the same as lattice
  isomorphism.
-/

namespace OMA.S_mo_339700

/-- A lattice is interval-isomorphic if it is order-isomorphic to each interval `[a, b]`
with `a < b`. -/
def IntervalIsomorphic (L : Type) [Lattice L] : Prop :=
  ∀ a b : L, a < b → Nonempty (L ≃o Set.Icc a b)

theorem main :
    ∃ F : Set ℕ → Lattice ℕ,
      (∀ s, @IntervalIsomorphic ℕ (F s)) ∧
      ∀ s t, s ≠ t →
        IsEmpty (@OrderIso ℕ ℕ (F s).toLE (F t).toLE) := by
  sorry

end OMA.S_mo_339700
