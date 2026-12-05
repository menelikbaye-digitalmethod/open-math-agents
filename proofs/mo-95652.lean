import OMAStatements.S_mo_95652

open OMA.S_mo_95652 Polynomial WeierstrassCurve.Affine
open scoped Polynomial

private abbrev F := AlgebraicClosure (ZMod 2)
private abbrev Coord := curve.CoordinateRing

private theorem two_eq_zero : (2 : F) = 0 := CharP.cast_eq_zero F 2

private lemma curve_derivative : curve.polynomial.derivative = 1 := by
  have h₂ : (2 : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
  simp [WeierstrassCurve.Affine.polynomial, derivative_pow, h₂]

private lemma coordinate_unramified : Algebra.FormallyUnramified F[X] Coord := by
  -- The defining polynomial has derivative one, so the universal derivation kills its root.
  let D := KaehlerDifferential.D F[X] Coord
  let y : Coord := AdjoinRoot.root curve.polynomial
  have hy : D y = 0 := by
    have h := D.comp_aeval_eq (a := y) curve.polynomial
    simpa [y, AdjoinRoot.aeval_eq, curve_derivative] using h.symm
  have hD (x : Coord) : D x = 0 := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective x
    rw [← hp, ← AdjoinRoot.aeval_eq, D.comp_aeval_eq]
    change _ • D y = 0
    rw [hy, smul_zero]
  refine ⟨?_⟩
  suffices (⊤ : Submodule Coord _) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun z => (Submodule.mem_bot Coord).mp (this (Submodule.mem_top (x := z)))
  rw [← KaehlerDifferential.span_range_derivation F[X] Coord]
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (Submodule.mem_bot Coord).mpr (hD x)

private lemma exists_nonsingular (y : F) : ∃ x : F, curve.Nonsingular x y := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 + y) (n := 3) (by decide)
  refine ⟨x, (curve.nonsingular_iff' x y).mpr ⟨?_, Or.inr ?_⟩⟩
  · rw [curve.equation_iff]
    simpa [curve] using hx.symm
  · simp [two_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_95652.main := by
  classical
  have := coordinate_unramified
  have : Module.Finite F[X] Coord := Module.Finite.of_basis (CoordinateRing.basis curve)
  refine ⟨isDedekindDomain.of_formallyUnramified F[X] Coord, ?_⟩
  -- Every y-coordinate occurs, and distinct points give distinct ideal classes.
  choose x hx using exists_nonsingular
  let f : F → curve.Point := fun y => Point.some (x y) y (hx y)
  have hf : Function.Injective f := by
    intro y z h
    exact (Point.some.inj h).2
  exact Infinite.of_injective (fun y => Additive.toMul (Point.toClass (f y)))
    (Additive.toMul.injective.comp (Point.toClass_injective.comp hf))
