import Mathlib

/-!
# MathOverflow 163354: The Alexander-Conway polynomial: from knots to braids?

Source: https://mathoverflow.net/questions/163354
Credit: @YevhenDiachenko0

For a fixed `n` the post asks for the existence and unicity of a map `AC_n : B_n → ℝ[z]` on the
braid group with `AC_n(1) = 1` and, for all braids `u, v` and all generators `σ_i`, the displayed
relation `AC_n(uv) = z (AC_n(u σ_i v) - AC_n(u σ_i⁻¹ v))`, said to be the Conway skein relation.
The displayed formula has `z` on the other side than the Conway skein relation
`AC(u σ_i v) - AC(u σ_i⁻¹ v) = z AC(uv)`, so the statement covers BOTH readings: it claims that for
some `n ≥ 2` there is exactly one such map for the relation as displayed, or exactly one for the
standard skein relation. (For `n ≤ 1` the group is trivial and there are no generators, so both
claims hold vacuously; that case is excluded.) Conventions: `B_n` is Artin's presentation with
generators `σ_0, …, σ_{n-2}` (the post writes `i ∈ [n]`, but `B_n` has `n - 1` generators),
`z` is the polynomial variable `X`, and no invariance under conjugation or Markov moves is
imposed, exactly as in the post. The proof file refutes the statement for every `n ≥ 2`: the
displayed relation has no solution, and the standard skein relation has several.
-/

namespace OMA.S_mo_163354

open Polynomial

/-- Artin's relations for the braid group on `n` strands, with generators indexed by
`Fin (n - 1)`: far commutation and the braid relation for neighbours. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1),
      ((i : ℕ) + 2 ≤ (j : ℕ) ∧
        r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) ∨
      ((i : ℕ) + 1 = (j : ℕ) ∧
        r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
          (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

/-- The braid group `B_n` (Artin presentation). -/
abbrev B (n : ℕ) := PresentedGroup (braidRels n)

/-- The Artin generators of `B_n`. -/
def σ {n : ℕ} (i : Fin (n - 1)) : B n := PresentedGroup.of i

theorem main : ∃ n : ℕ, 2 ≤ n ∧
    ((∃! f : B n → ℝ[X], f 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f (u * v) = X * (f (u * σ i * v) - f (u * (σ i)⁻¹ * v))) ∨
     (∃! f : B n → ℝ[X], f 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f (u * σ i * v) - f (u * (σ i)⁻¹ * v) = X * f (u * v))) := by
  sorry

end OMA.S_mo_163354
