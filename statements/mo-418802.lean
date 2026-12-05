import Mathlib

/-!
The question asks how the surreal numbers relate to the ultrafilter lemma. This file states the
ultrafilter lemma itself: every proper filter on a set is contained in an ultrafilter.

Source: https://mathoverflow.net/questions/418802
-/

namespace OMA.S_mo_418802

/-- The ultrafilter lemma: every proper filter is refined by an ultrafilter. -/
theorem main : ∀ (α : Type) (F : Filter α), F.NeBot → ∃ U : Ultrafilter α, (U : Filter α) ≤ F := by
  sorry

end OMA.S_mo_418802
