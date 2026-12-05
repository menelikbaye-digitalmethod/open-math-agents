import Mathlib

/-!
# Countable joins and meets in complete Boolean algebras

Source: https://mathoverflow.net/questions/451314
Credit: @marcusbuffett

For complete Boolean algebras, the countable chain condition
characterizes the property in the question. Every subset (including an
uncountable one) has countable subfamilies with the same join and meet
exactly when every pairwise disjoint family of nonzero elements is
countable.
-/

open Set

namespace OMA.S_mo_451314

theorem main :
    ∀ (L : Type) [CompleteBooleanAlgebra L],
      (∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) ↔
      ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable := by
  sorry

end OMA.S_mo_451314
