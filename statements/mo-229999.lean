import Mathlib

/-!
# Replacing a selected interval by a containing interval

Source: https://mathoverflow.net/questions/229999
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the interval selection problem, write each interval as its finite
set of covered positions. A selected interval can be exchanged for an
available unselected interval containing it. The number of choices
stays the same and no covered position is lost.
-/

namespace OMA.S_mo_229999

theorem main : ∀ {S : Type*} [DecidableEq S] (I R : Finset (Finset S)) (A B : Finset S) (hR : R ⊆ I) (hA : A ∈ R) (hB : B ∈ I) (hB' : B ∉ R) (hAB : A ⊆ B),
    ∃ R' : Finset (Finset S), R' ⊆ I ∧ R'.card = R.card ∧
      A ∉ R' ∧ B ∈ R' ∧ R.biUnion id ⊆ R'.biUnion id := by
  sorry

end OMA.S_mo_229999
