import Mathlib

/-!
# Fully residual free groups and surface groups

Source: https://mathoverflow.net/questions/263382
Credit: @synrize

Let `S` be the fundamental group of a closed orientable surface of genus `g > 1`, given by the
standard presentation
`S = <y_1, ..., y_g, z_1, ..., z_g | [y_1,z_1] ... [y_g,z_g]>`.
The source asks whether, for every finite subset `X` of `S`, there is a surjective homomorphism
from `S` onto a free group `F_n` of rank `n > 1` that does not kill any element of `X`.

Reading of the question.  The source writes that `phi(x) != 1` for all `x` in `X`.  A
homomorphism always sends `1` to `1`, so this is impossible as soon as `1` belongs to `X`; the
intended reading, adopted below, is that every non-identity element of `X` survives.
Equivalently, `X` is any finite set of non-identity elements.  The rank `n` of the free quotient
is existentially quantified subject to `n > 1`, as in the source.

The surface group is encoded as the group presented by the displayed generators and relator,
which is the source's own description of `S`.
-/

namespace OMA.S_mo_263382

/-- The relator `[y_1,z_1] ... [y_g,z_g]` of the standard presentation of the fundamental group
of a closed orientable surface of genus `g`.  The generators are `Fin g ⊕ Fin g`: the left
summand gives the `y_i` and the right summand gives the `z_i`. -/
def surfaceRelator (g : ℕ) : Set (FreeGroup (Fin g ⊕ Fin g)) :=
  { (List.ofFn fun i : Fin g =>
      FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
        (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod }

/-- The surface group of genus `g`, that is, the group with the standard presentation
`<y_1, ..., y_g, z_1, ..., z_g | [y_1,z_1] ... [y_g,z_g]>`. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup (surfaceRelator g)

/-- The question of MathOverflow 263382: for every `g > 1` and every finite subset `X` of the
surface group of genus `g`, there are `n > 1` and a surjective homomorphism from the surface
group onto the free group `F_n` that does not kill any non-identity element of `X`. -/
theorem main :
    ∀ (g : ℕ), 1 < g → ∀ X : Finset (SurfaceGroup g),
      ∃ (n : ℕ) (_ : 1 < n) (φ : SurfaceGroup g →* FreeGroup (Fin n)),
        Function.Surjective φ ∧ ∀ x ∈ X, x ≠ 1 → φ x ≠ 1 := by
  sorry

end OMA.S_mo_263382
