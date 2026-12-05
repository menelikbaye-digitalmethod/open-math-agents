import OMAStatements.S_mo_451681

-- Original compact-image argument by @ivillar.
-- Related variants: #34953, #43878, #16629.
-- Extract the compact covering directly after transporting sigma-compactness.
theorem OMA.solution : type_of% @OMA.S_mo_451681.main := by
  intro E E' _ _ _ _ _ _ M N _ _ _ _ _ _ _ _ _ _ _ _ f hf U hU
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨K, hK, hKU⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace U)).image hf.continuous
  rw [← hKU]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet
