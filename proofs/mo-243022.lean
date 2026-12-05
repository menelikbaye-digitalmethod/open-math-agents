import OMAStatements.S_mo_243022

-- Problem: co-compatibility of a consistent self-action of a semigroup (MathOverflow 243022)
-- Upstream: formal-conjectures statements/mo-243022.lean (declaration OMA.S_mo_243022.main)
-- Credit: @yhay81
-- Counterexample: the monoid {0, 1} under multiplication (ZMod 2), where 1 acts as the identity
-- and 0 sends everything to 1. Then 0(0 * 0) = 1 but 0(0)(0) * 0(0) = 1(0) * 1 = 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro h
  have key := h (ZMod 2) (fun g f => if g = 0 then 1 else f) (by decide) (by decide) 0 0 0
  revert key
  decide
