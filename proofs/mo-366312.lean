import OMAStatements.S_mo_366312

/-!
The four-vertex counterexample is due to @gitcommit90 (#113130, #113171).
At vertex 4 the two precolored incident edges force the third color.
The resulting constraints at vertices 1 and 2 require the same color on
two neighboring edges.
-/

open OMA.S_mo_366312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366312.main) := by
  intro h
  let s (t : ℕ) := if t = 2 then 3 else t
  have valid : ValidPattern 4 s := by unfold ValidPattern CanonAt canon s; decide
  obtain ⟨c, ⟨edge, adjacent⟩, fixed⟩ := h 4 (by decide) (by decide) s valid
  have e30 : c 3 0 = 2 := (fixed 3 0 (by decide)).1 (by decide)
  have e20 : c 2 0 = 1 := (fixed 2 0 (by decide)).2 (by decide)
  have e31 : c 3 1 = 3 := (fixed 3 1 (by decide)).2 (by decide)
  have e32 := edge 3 2 (by decide)
  have e01 := edge 0 1 (by decide)
  have s02 := (edge 0 2 (by decide)).1
  have s03 := (edge 0 3 (by decide)).1
  have s13 := (edge 1 3 (by decide)).1
  have n320 := adjacent 3 2 0 (by decide) (by decide) (by decide)
  have n321 := adjacent 3 2 1 (by decide) (by decide) (by decide)
  have n012 := adjacent 0 1 2 (by decide) (by decide) (by decide)
  have n013 := adjacent 0 1 3 (by decide) (by decide) (by decide)
  have n103 := adjacent 1 0 3 (by decide) (by decide) (by decide)
  omega
