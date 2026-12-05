import OMAStatements.S_mo_299499
import Mathlib
open OMA.S_mo_299499 Set Filter Topology
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299499.main) := by
  intro h
  let f : E → ℝ := fun _ => 1
  have per : xy f := by
    intro x y z
    exact ⟨rfl, rfl⟩
  have extn : extendsMetric f := by
    refine ⟨f, contDiff_const, ?_, per, ?_, ?_⟩
    · intro p
      norm_num [f]
    · intros x y z
      rfl
    · intro p hp
      rfl
  have hh := ((h 2 1 4 (by norm_num) (by norm_num) (by norm_num) f
    contDiff_const.contDiffOn (by intro p hp; norm_num [f]) per).mp extn).2
    Real.pi (by simp)
  have hc : (Real.pi,Real.pi,Real.pi) ∈ closure cube := by
    rw [cube, closure_prod_eq, closure_prod_eq,
      closure_Ioo (by linarith [Real.pi_pos] : -Real.pi ≠ Real.pi)]
    simp [le_of_lt Real.pi_pos]
  haveI : NeBot (𝓝[cube] ((Real.pi,Real.pi,Real.pi) : E)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hc
  have he := tendsto_nhds_unique
    (tendsto_const_nhds (x := (1:ℝ)) :
      Tendsto f (𝓝[cube] ((Real.pi,Real.pi,Real.pi) : E)) (𝓝 1)) hh
  norm_num at he
