import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Reduce finiteness of the multiplicative Selmer group to units and the class group. -/

open IsDedekindDomain NumberField

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1

/-- Dirichlet's unit theorem gives finiteness of units modulo squares. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range)

/-- The empty-set Selmer group maps to the ideal class group. Its kernel
consists of classes represented by units. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ f : selmerGroup (R := 𝓞 K) (K := K) (S := ∅) (n := 2) →* ClassGroup (𝓞 K),
      f.ker = (selmerGroup.fromUnit (R := 𝓞 K) (K := K) (n := 2)).range

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H1 := by
  classical
  intro hunits hclass K _ _ S hS
  letI : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  letI := hS.fintype
  let u := selmerGroup.fromUnit (R := 𝓞 K) (K := K) (n := 2)
  let v := selmerGroup.valuation (R := 𝓞 K) (K := K) (S := S) (n := 2)
  obtain ⟨f, hf⟩ := hclass K
  letI : Finite ((𝓞 K)ˣ ⧸ u.ker) := by
    dsimp [u]
    rw [selmerGroup.fromUnit_ker]
    exact hunits K
  letI : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := ∅) (n := 2)) := by
    refine f.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
    rw [hf]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange u).toEquiv
  refine v.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  dsimp [v]
  rw [selmerGroup.valuation_ker_eq]
  exact Finite.of_equiv _
    (Subgroup.subgroupOfEquivOfLe (selmerGroup.monotone (by simp))).symm.toEquiv

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1
