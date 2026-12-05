import OMAStatements.S_mo_269468

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_269468.main := by
  intro p _ h
  obtain ⟨n, -, hk⟩ := h (Over.mk (𝟙 _))
  obtain ⟨a, -, ha⟩ := hk 0
  apply ha
  have hadj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom a.toRingHom))
  have hp : Limits.PreservesLimit (Functor.empty.{0} _)
      (Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))) :=
    (hadj.rightAdjoint_preservesLimits).preservesLimitsOfShape.preservesLimit
  exact ⟨(Limits.IsTerminal.isTerminalObj _ _ Over.mkIdTerminal).uniqueUpToIso Over.mkIdTerminal⟩
