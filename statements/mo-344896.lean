import Mathlib

/-!
# Proper subgroup cardinalities of an uncountable group

Dominic van der Zypen asks whether the cardinalities of the proper subgroups
of an uncountable group can have no largest member. The comparison is by
cardinality, so the larger subgroup need not contain the smaller one.

Source: https://mathoverflow.net/questions/344896
Credit: @inflation
-/

namespace OMA.S_mo_344896

theorem main :
    ∃ (G : Type) (_ : Group G), Uncountable G ∧
      ∀ H : Subgroup G, H ≠ ⊤ →
        ∃ K : Subgroup G, K ≠ ⊤ ∧ Cardinal.mk H < Cardinal.mk K := by
  sorry

end OMA.S_mo_344896
