import OMAStatements.S_mo_346509
import Mathlib
private abbrev k := RatFunc (ZMod 2)
private abbrev L := LaurentSeries k
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346509.main) := by
  intro h
  have : LocallyCompactSpace L := h
  obtain ⟨S, hc, hn⟩ := exists_compact_mem_nhds (0 : L)
  obtain ⟨g, hg⟩ := Valued.mem_nhds_zero.mp hn
  let b : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding (g : (MonoidWithZeroHom.ofClass (Valued.v (R := L))).ValueGroup₀)
  have hb : b ≠ 0 := (map_ne_zero _).2 g.ne_zero
  let D := 1 - b.log
  have hsub (r : k) : HahnSeries.single D r ∈ S := by
    apply hg
    apply (Valuation.restrict_lt_iff_lt_embedding (Valued.v (R := L))).2
    change Valued.v (HahnSeries.single D r : L) < b
    apply lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := D)).2 ?_)
    · conv_rhs => rw [← WithZero.exp_log hb]
      apply WithZero.exp_lt_exp.mpr
      change -(1 - b.log) < b.log
      omega
    · intro n hn'
      simp [HahnSeries.coeff_single, ne_of_lt hn']
  letI : UniformSpace k := ⊥
  have : DiscreteTopology k := ⟨UniformSpace.toTopologicalSpace_bot⟩
  have : Infinite k := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod 2))
  have hf := (hc.image (LaurentSeries.uniformContinuous_coeff (K := k) D).continuous).finite_of_discrete
  apply Set.infinite_univ (α := k) (hf.subset ?_)
  intro r _
  exact ⟨_, hsub r, by simp⟩
