import OMAStatements.S_mo_258258

-- Problem: Number of $\{0,1\}$ matrices with distinct rows and distinct columns
-- Upstream: formal-conjectures statements/mo-258258.lean:0 (declaration OMA.S_mo_258258.main)
-- Credit: @UberMetroid (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_258258.main := by
  decide +kernel
-- oma: re-armed for check-proof (#123414)
