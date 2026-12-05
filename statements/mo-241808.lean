import Mathlib

/-!
# MathOverflow 241808

Source: https://mathoverflow.net/questions/241808

Let `D` be a Dedekind domain with field of fractions `K`, let `L` be a finite
extension of `K`, and let `E` be the integral closure of `D` in `L`. An ideal
class of `D` capitulates if it becomes principal in `E`. The capitulation
kernel is the kernel of the natural map of class groups induced by extending
ideals from `D` to `E`. The question is whether this kernel can be infinite.
-/

namespace OMA.S_mo_241808

theorem main :
    ¬ ∀ (D : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
        (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
        (L : Type) [Field L] [Algebra K L] [Algebra D L]
        [IsScalarTower D K L] [Module.Finite K L]
        [Module.IsTorsionFree D (integralClosure D L)],
        Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))) := by
  sorry

end OMA.S_mo_241808
