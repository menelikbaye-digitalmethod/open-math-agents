import OMAStatements.S_mo_446170
import Mathlib

/-!
Proof of mo-446170. Everything takes place in `(𝔽₃)²`, so each claim is a finite check:
`decide` evaluates the determinants, polar forms, and the finitely many choices of `c` and `t`
(for `LineIso (0,1) (1,1)`, `Q (c t (1,1)) = 2 (c t)² ≠ t² = Q (t (0,1))` at `t = 1`).
-/

open OMA.S_mo_446170

theorem OMA.solution : type_of% @OMA.S_mo_446170.main := by
  unfold LineIso IsBasis2 polar Q
  decide
