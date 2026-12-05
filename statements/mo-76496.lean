import Mathlib

/-!
The question asks how the Boolean prime ideal theorem relates to non-principal ultrafilters. This
file states the consequence of the ultrafilter lemma used there: some ultrafilter on ℕ is finer than
the cofinite filter, so it contains every cofinite set and no finite set (it is non-principal).

Source: https://mathoverflow.net/questions/76496
-/

namespace OMA.S_mo_76496

/-- A non-principal ultrafilter on ℕ exists. -/
theorem main : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite := by
  sorry

end OMA.S_mo_76496
