import Mathlib

/-! # Exterior power of a torsion-free sheaf on a DVR

Source: https://mathoverflow.net/questions/232843

Stalkwise formulation: impose on `X` that its local rings are principal ideal
domains (the regular curve case). At a point the flat structure map gives a
flat algebra `R → A`, and the stalk of the coherent sheaf is a finite
torsion-free `A`-module. Exterior powers of sheaves are computed on stalks.
We prove flatness at every degree, with no need for projectivity.
-/
namespace OMA.S_mo_232843

theorem main : ∀ (R A M : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsPrincipalIdealRing A]
    [Algebra R A] [Module.Flat R A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.IsTorsionFree A M] (n : ℕ),
    letI := Module.compHom (⋀[A]^n M) (algebraMap R A)
    Module.Flat R (⋀[A]^n M) := by sorry

end OMA.S_mo_232843
