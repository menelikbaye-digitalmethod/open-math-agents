import OMAStatements.S_mo_304678
import Mathlib
open OMA.S_mo_304678
private def wt : Idx 3 → ℤ := fun i => if i = Fin.last 3 then 2 else 0
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304678.main) := by
  intro h
  have hl : ∀ a ∈ levi 3, pair wt a = 0 := by decide
  have hu : inRange wt (nil 3) := by unfold inRange; decide
  have hn : ¬ inRange wt (pos 3) := by unfold inRange; decide
  exact hn (h 3 (by decide) wt hl hu)
