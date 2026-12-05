import Mathlib

namespace OMA.S_mo_125941

/-- The state records the longest suffix matching a prefix of HTHTH.
State 5 records that the pattern has already occurred. -/
def afterHead : Fin 6 → Fin 6 := ![1, 1, 3, 1, 5, 5]
def afterTail : Fin 6 → Fin 6 := ![0, 2, 0, 4, 0, 5]

/-- Expected waiting time capped at the number of tosses still available. -/
noncomputable def capped : ℕ → Fin 6 → ℝ
  | 0, _ => 0
  | n + 1, s => if s = 5 then 0 else
      1 + (capped n (afterHead s) + capped n (afterTail s)) / 2
termination_by structural n => n

theorem main : Filter.Tendsto (fun n => capped n 0) Filter.atTop (nhds 42) := by
  sorry

end OMA.S_mo_125941
