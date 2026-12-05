import Mathlib

/-!
# A two-direction cube in a sum-difference set
The question asks for cubes in iterated sum-difference sets. For any four
elements a,b,c,d of a finite integer set A, the (possibly degenerate) cube
with directions a-b and c-d lies in (A+A)-(A+A). No doubling hypothesis
is needed for this construction.

Source: https://mathoverflow.net/questions/267905
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open scoped Pointwise
namespace OMA.S_mo_267905

theorem main : ∀ (A : Finset ℤ) (a b c d : ℤ),
    a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    ({0, a-b, c-d, a+c-b-d} : Finset ℤ) ⊆ (A+A)-(A+A) := by sorry

end OMA.S_mo_267905