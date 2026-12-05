import Mathlib

/-!
# Congruent elements need not have congruent absolute norms

Source: https://mathoverflow.net/questions/419454
Credit: @zarnab222-dev

Eichler states that elements of a maximal order that are congruent modulo a two-sided ideal I
have reduced norms congruent modulo I. The question observes that the analogue for the
absolute norm fails: in the maximal order Z[i] of Q(i), with I = (1 + 3i) Z[i], one has
2 + 3i = 1 + (1 + 3i), but N(2 + 3i) = 13 is not in 1 + (1 + 3i) Z[i].
This states that example: 2 + 3i - 1 lies in I, while 13 - 1 = N(2 + 3i) - N(1) does not.
Z[i] is Mathlib GaussianInt, N is Zsqrtd.norm (so N(a + b i) = a^2 + b^2), and the norms
are viewed in Z[i] through the integer cast.
-/

namespace OMA.S_mo_419454

/-- The ideal I = (1 + 3i) Z[i]. -/
def I : Ideal GaussianInt := Ideal.span {(⟨1, 3⟩ : GaussianInt)}

theorem main :
    (⟨2, 3⟩ : GaussianInt) - 1 ∈ I ∧
    Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 ∧
    ((Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) : GaussianInt) - (Zsqrtd.norm (1 : GaussianInt) : GaussianInt)) ∉ I := by
  sorry

end OMA.S_mo_419454
