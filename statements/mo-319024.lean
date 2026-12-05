import Mathlib

/-! The affine group scheme GL(n) has coordinate ring K[Xᵢⱼ,1/det X].
Its geometric fiber functor sends a finite étale algebra A to its maps to
the algebraically closed residue field of the basepoint. The étale fundamental
group is the permutation group of that functor with its pointwise topology.
Source: https://mathoverflow.net/questions/319024 -/

namespace OMA.S_mo_319024
universe u

abbrev Coordinate (K : Type u) [Field K] (n : ℕ) :=
  Localization.Away (Matrix.det (fun i j : Fin n =>
    MvPolynomial.X (R := K) (i,j)))

abbrev Cover (R : Type u) [CommRing R] :=
  {A : CommAlgCat.{u} R // Module.Finite R A ∧ Algebra.Etale R A}

abbrev Fiber {R : Type u} [CommRing R] (Ω : Type u) [Field Ω] [Algebra R Ω]
    (A : Cover R) := A.val →ₐ[R] Ω

/-- Natural permutations of all fibers, with morphisms written on rings. -/
def etaleGroup (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω] :
    Subgroup ((A : Cover R) → Equiv.Perm (Fiber Ω A)) where
  carrier := {g | ∀ (A B : Cover R) (f : A.val →ₐ[R] B.val) (x : Fiber Ω B),
    g A (x.comp f) = (g B x).comp f}
  one_mem' := by intro A B f x; rfl
  mul_mem' := by
    intro g h hg hh A B f x
    change g A (h A (x.comp f)) = (g B (h B x)).comp f
    rw [hh, hg]
  inv_mem' := by
    intro g hg A B f x
    change (g A).symm (x.comp f) = ((g B).symm x).comp f
    apply (g A).injective
    rw [Equiv.apply_symm_apply, hg, Equiv.apply_symm_apply]

instance fiberTopology (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω] :
    TopologicalSpace (etaleGroup R Ω) :=
  ⨅ (A : Cover R) (x : Fiber Ω A),
    TopologicalSpace.induced (fun g : etaleGroup R Ω => g.val A x) ⊥

/-- A profinite isomorphism, with the arithmetic geometric basepoint supplied
by the map from the entire K-coordinate ring to an algebraically closed field. -/
def comparison (K : Type u) [Field K] (n : ℕ) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (pt : Coordinate K n →+* Ω) : Prop :=
  letI : Algebra (Coordinate K n) Ω := pt.toAlgebra
  Nonempty ((etaleGroup (Coordinate K n) Ω) ≃ₜ*
    (ProfiniteGrp.ProfiniteCompletion.completion
      (GrpCat.of (Matrix.GeneralLinearGroup (Fin n) K))))

theorem main :
    ∃ (K : Type u) (_ : Field K) (n : ℕ) (_ : 0 < n) (Ω : Type u)
      (_ : Field Ω) (_ : IsAlgClosed Ω) (pt : Coordinate K n →+* Ω),
      comparison K n Ω pt := by
  sorry

end OMA.S_mo_319024

