import Mathlib

/-!
# OEIS A086642: the maximal number of zeros in a column of the character table of S_n

Source: https://oeis.org/A086642 (OEIS Foundation, CC BY-SA 4.0). See also A085642 and A085800.

`a(n)` is the maximal number of zeros in a column of the character table of the symmetric group
`S_n` (offset 1). Data: 0, 0, 1, 2, 3, 6, 9, 15, 22, 33, 46, 66, 89, ...

Conjecture (Vladeta Jovovic, Jul 28 2003, FORMULA section of the entry): `a(n) = A000041(n) - n + 1`
for `n > 2`, where `A000041(n) = p(n)` is the number of partitions of `n`. The entry reports a
computational verification for `3 ≤ n ≤ 200`.

Conventions (as in the merged statement of A085642).
* The character table of a finite group has a row for each irreducible complex character and a
  column for each conjugacy class. An irreducible character is the character `g ↦ trace (ρ g)`
  (`Representation.character`) of an irreducible representation `ρ` (`Representation.IsIrreducible`)
  on a finite-dimensional complex space. Irreducible representations of a finite group are
  finite-dimensional and each is isomorphic to one on `Fin d → ℂ`, with the same character, so it
  suffices to take the spaces `Fin d → ℂ`. Distinct irreducible characters give distinct rows and
  there are finitely many of them; `main` asserts that a finset `X` lists exactly them.
* Characters are constant on conjugacy classes, so the number of zeros in the column of the class
  of `g` is the number of `χ ∈ X` with `χ g = 0`, and the maximum over columns is the maximum over
  `g`.
* `S_n` is `Equiv.Perm (Fin n)` and `p(n)` is `Fintype.card (Nat.Partition n)`. Since `p(n) ≥ n`,
  the natural-number subtraction in `p(n) - n + 1` does not truncate.
* Checked numerically outside Lean: computing the character tables of `S_n` by the
  Murnaghan-Nakayama rule reproduces `a(1), …, a(12)` of the data.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a086642

/-- `χ` is an irreducible complex character of `G`: the character of an irreducible complex
representation of `G` on a space `Fin d → ℂ`. -/
def IsIrrChar {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)), ρ.IsIrreducible ∧ ρ.character = χ

/-- Jovovic's conjecture in A086642: for `n > 2` the most zeros in a column of the character table
of `S_n` is `p(n) - n + 1`. -/
theorem main :
    ∀ n : ℕ, 2 < n →
      ∃ X : Finset (Equiv.Perm (Fin n) → ℂ), (∀ χ, χ ∈ X ↔ IsIrrChar χ) ∧
        IsGreatest
          {k : ℕ | ∃ g : Equiv.Perm (Fin n), Nat.card {χ : X // (χ : Equiv.Perm (Fin n) → ℂ) g = 0} = k}
          (Fintype.card (Nat.Partition n) - n + 1) := by
  sorry

end OMA.S_oeis_a086642
