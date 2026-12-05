import OMAStatements.S_mo_315917

open OMA.S_mo_315917

private theorem one {U V : Type} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) (g : Adj V) (v : U) : restrictAdj e (lc (e v) g) = lc v (restrictAdj e g) := by
  funext x y
  by_cases h : x = y <;> simp [lc, restrictAdj, h] <;> split <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_315917.main := by
  intro U V _ _ e g vs
  induction vs generalizing g with
  | nil => rfl
  | cons v rest ih => simpa [applyLC, one] using ih (lc (e v) g)
