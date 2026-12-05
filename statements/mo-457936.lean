import Mathlib

/-!
The question asks for the distribution of peaks in Dyck paths. This file states the count it
refines: there are exactly catalan n Dyck paths (Dyck words) of semilength n.

Source: https://mathoverflow.net/questions/457936
-/

namespace OMA.S_mo_457936

/-- The Dyck words of semilength n are counted by the Catalan number catalan n. -/
theorem main : ∀ n : ℕ, Fintype.card {p : DyckWord // p.semilength = n} = catalan n := by
  sorry

end OMA.S_mo_457936
