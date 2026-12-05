import Mathlib

/-!
# A non-abelian finite simple group whose squared character degrees divide its order

Source: https://mathoverflow.net/questions/434103
Credit: @MBMMurad

The question: "Is there a non-abelian finite simple group G such that for all irreducible complex
character χ then deg(χ)^2 divides |G|?" The asker expects the answer no. Using the
classification of finite simple groups they reduce it to the alternating groups, which they
settle for n ≤ 24, and they ask for an argument that avoids the classification. No answer has
been posted.

Formalization notes:
* The irreducible complex representations of `G` are the simple objects of `FDRep ℂ G` (the
  finite dimensional complex representations), and the degree of a character is the dimension of
  the representation.
* Non-abelian is stated as: some two elements do not commute. Groups are taken in `Type`.
* `main` is the literal question, i.e. the affirmative answer; the expected answer no is a
  disproof of `main`. (The wish for a proof avoiding the classification is not part of the
  statement.)
-/

namespace OMA.S_mo_434103

open CategoryTheory

/-- Some non-abelian finite simple group has `deg(χ)^2 ∣ |G|` for every irreducible complex
character `χ`. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      ∀ V : FDRep ℂ G, Simple V → Module.finrank ℂ V ^ 2 ∣ Fintype.card G := by
  sorry

end OMA.S_mo_434103
