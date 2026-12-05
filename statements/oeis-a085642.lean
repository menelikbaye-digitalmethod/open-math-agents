import Mathlib

/-!
# OEIS A085642: zero-sum columns of the character table of S_n and parts congruent to 2 mod 4

Source: https://oeis.org/A085642
`a(n)` is the number of columns in the character table of the symmetric group `S_n` that have zero
sum. Offset 1, terms 0, 1, 1, 2, 3, 6, 8, 12, 17, 26, 35, 49, ...
Conjecture (Vladeta Jovovic, Jul 12 2003): `a(n)` equals the number of partitions of `n` with at
least one part congruent to 2 mod 4. The entry records that the conjecture was established by
Christine Bessenrodt and Jorn B. Olsson, Sep 13 2004 (their note On the sequence A085642).

Conventions. The character table of a finite group has a row for each irreducible complex
character and a column for each conjugacy class; a column has zero sum when the values of all the
irreducible characters at that class add up to `0`. An irreducible character is the character
`g ↦ trace (ρ g)` (Mathlib's `Representation.character`) of an irreducible representation `ρ`
(Mathlib's `Representation.IsIrreducible`: the only subrepresentations are `⊥` and `⊤`, and
`⊥ ≠ ⊤`) on a finite-dimensional complex space. Irreducible representations of a finite group are
finite-dimensional, each is isomorphic to one on `Fin d → ℂ` with `d` its dimension, and
isomorphic representations have the same character, so it suffices to take the spaces
`Fin d → ℂ`. Non-isomorphic irreducible representations have different characters, so the rows
are the distinct irreducible characters; there are finitely many of them, and `main` asserts that a
finset `X` lists exactly them. Characters are constant on conjugacy classes, so the column sum is
the same at every element of a class. Partitions of `n` are Mathlib's `Nat.Partition n`. The count
of zero-sum columns, computed from the character tables of `S_n` by the Murnaghan-Nakayama rule,
reproduces `a(1), ..., a(15)`, and so does the count of partitions with a part `≡ 2 (mod 4)`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a085642

/-- `χ` is an irreducible complex character of `G`: the character of an irreducible complex
representation of `G` on a space `Fin d → ℂ`. -/
def IsIrrChar {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)), ρ.IsIrreducible ∧ ρ.character = χ

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ X : Finset (Equiv.Perm (Fin n) → ℂ), (∀ χ, χ ∈ X ↔ IsIrrChar χ) ∧
        Nat.card {c : ConjClasses (Equiv.Perm (Fin n)) // ∀ g ∈ c.carrier, ∑ χ ∈ X, χ g = 0} =
          Nat.card {p : Nat.Partition n // ∃ i ∈ p.parts, i % 4 = 2} := by
  sorry

end OMA.S_oeis_a085642
