import OMAStatements.S_mo_29588
import Mathlib

open scoped TensorProduct

private abbrev C := PowerSeries ℚ
private abbrev D := PowerSeries C
private abbrev R := PowerSeries D

private noncomputable instance : Algebra R D := (PowerSeries.constantCoeff (R := D)).toAlgebra

private theorem counterexampleDepth :
    ∃ x y : IsLocalRing.maximalIdeal R,
      Function.Injective (fun m : D => (x : R) • m) ∧
      Function.Injective (fun q : D ⧸ (LinearMap.lsmul R D (x : R)).range => (y : R) • q) ∧
      Nontrivial ((D ⧸ (LinearMap.lsmul R D (x : R)).range) ⧸
        (LinearMap.lsmul R (D ⧸ (LinearMap.lsmul R D (x : R)).range) (y : R)).range) := by
  let x : R := PowerSeries.C PowerSeries.X
  let y : R := PowerSeries.C (PowerSeries.C PowerSeries.X)
  have hx : x ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit x
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [x, PowerSeries.isUnit_iff_constantCoeff]
  have hy : y ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [y, PowerSeries.isUnit_iff_constantCoeff]
  have hxs (d : D) : x • d = PowerSeries.X * d := by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, x]
  have hys (d : D) : y • d = PowerSeries.C PowerSeries.X * d := by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, y]
  let I := (LinearMap.lsmul R D x).range
  have hi (d : D) : d ∈ I ↔ PowerSeries.constantCoeff d = 0 := by
    change (∃ z : D, x • z = d) ↔ _
    simp only [hxs]
    rw [← PowerSeries.X_dvd_iff]
    exact exists_congr (fun z => eq_comm)
  let Q := D ⧸ I
  refine ⟨⟨x,hx⟩, ⟨y,hy⟩, ?_, ?_, ?_⟩
  · simp only [hxs]
    exact mul_right_injective₀ PowerSeries.X_ne_zero
  · intro p q
    induction p using Submodule.Quotient.induction_on with | _ p =>
    induction q using Submodule.Quotient.induction_on with | _ q =>
    intro h
    change (Submodule.Quotient.mk (y • p) : Q) = Submodule.Quotient.mk (y • q) at h
    rw [Submodule.Quotient.eq, hi, map_sub, hys, hys, map_mul, map_mul,
      PowerSeries.constantCoeff_C, sub_eq_zero] at h
    rw [Submodule.Quotient.eq, hi, map_sub, sub_eq_zero]
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h
  · let J := (LinearMap.lsmul R Q y).range
    let z := J.mkQ (I.mkQ (1 : D))
    refine ⟨⟨z, 0, ?_⟩⟩
    intro h
    have hz : I.mkQ (1 : D) ∈ J := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨p, hp⟩ := hz
    induction p using Submodule.Quotient.induction_on with | _ p =>
    change (Submodule.Quotient.mk (y • p) : Q) = Submodule.Quotient.mk (1 : D) at hp
    rw [Submodule.Quotient.eq, hi, map_sub, sub_eq_zero, hys, map_mul,
      PowerSeries.constantCoeff_C, map_one] at hp
    have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) hp
    simp at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29588.main) := by
  intro h
  let f : R →ₗ[R] D := (Algebra.ofId R D).toLinearMap
  have hf : Function.Surjective f := by
    intro d
    refine ⟨PowerSeries.C d, ?_⟩
    change PowerSeries.constantCoeff (PowerSeries.C d) = d
    simp
  letI : Module.Finite R D := Module.Finite.of_surjective f hf
  have ht := h R R D R counterexampleDepth (fun a ha => ha.left)
  let z : R ⊗[R] D := TensorProduct.tmul R (1 : R) (1 : D)
  have hX : IsRegular (PowerSeries.X : R) := ⟨mul_right_injective₀ PowerSeries.X_ne_zero,
    mul_left_injective₀ PowerSeries.X_ne_zero⟩
  have hz : (PowerSeries.X : R) • z = (PowerSeries.X : R) • 0 := by
    rw [smul_zero]
    change (PowerSeries.X : R) • TensorProduct.tmul R (1 : R) (1 : D) = 0
    rw [← TensorProduct.tmul_smul]
    have hh : (PowerSeries.X : R) • (1 : D) = 0 := by
      change PowerSeries.constantCoeff PowerSeries.X * 1 = 0
      simp
    rw [hh, TensorProduct.tmul_zero]
  have hz0 := ht PowerSeries.X hX hz
  have hz1 := congrArg (TensorProduct.lid R D) hz0
  simp [z, TensorProduct.lid_tmul] at hz1
