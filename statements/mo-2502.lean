import Mathlib

/-!
# Solvable subgroups of groups of polynomial automorphisms

Source: https://mathoverflow.net/questions/2502
-- Credit: @max-otc

Claim (question): does every finitely generated free solvable group embed into the group of
polynomial automorphisms of some `C^n`? The statement below asserts that it does.

Conventions: the free solvable group of rank `r` and derived length `d` is
`F_r / F_r^{(d)}`, the free group on `Fin r` modulo the `d`-th term of its derived series.
Every finitely generated free solvable group is of this form. The group of polynomial
automorphisms of `C^n` is modelled as the group of `ℂ`-algebra automorphisms of
`ℂ[x_1, ..., x_n]`, which is the opposite of the automorphism group of the variety `C^n`
and hence isomorphic to it. An embedding is an injective group homomorphism.
-/

namespace OMA.S_mo_2502

/-- The free solvable group of rank `r` and derived length `d`: `F_r / F_r^{(d)}`. -/
abbrev FreeSolvable (r d : ℕ) : Type :=
  FreeGroup (Fin r) ⧸ derivedSeries (FreeGroup (Fin r)) d

theorem main : ∀ r d : ℕ, ∃ n : ℕ,
    ∃ f : FreeSolvable r d →*
        (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ),
      Function.Injective f := by
  sorry

end OMA.S_mo_2502
