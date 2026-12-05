import Mathlib

/-!
# automorphism of finitly generated group

Source: https://mathoverflow.net/questions/162804

The question asks whether the automorphism group `MulAut G` of a finitely generated group `G`
must also be finitely generated.

We formalize the negative resolution: there exists a finitely generated group `G` whose
automorphism group `MulAut G` is not finitely generated.
-/

namespace OMA.S_mo_162804

theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ ¬ Group.FG (MulAut G) := by
  sorry

end OMA.S_mo_162804
