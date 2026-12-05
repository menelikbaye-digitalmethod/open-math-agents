import Mathlib

/-! # A question on Nekovar's paper Belinson's Conjectures
Source: https://mathoverflow.net/questions/297685

Work with the real realizations, using comparison to put the real de Rham
space in Betti coordinates `N × P`. Here `P` is the plus part, `N` is the
minus part with its real Tate factor (the `(-1)` in the diagram), and `F`
is the image of de Rham `F⁰`. For negative weight, `F` and its image under
the Betti involution are disjoint: after complexification these are `F⁰`
and the opposite `F⁰`, whose intersection is the sum of the Hodge pieces
with both indices nonnegative. The twisted dual has weight `-w-2`; its
period map is comparison followed by the filtration quotient even when
this weight is not negative. In these coordinates its plus part is `N*`
(the twist reverses the sign) and its `F⁰` is the annihilator of `F`
(the shift of the dual filtration by the Tate twist).
-/

namespace OMA.S_mo_297685

variable {N P : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup P] [Module ℝ P]

abbrev sign : (N × P) →ₗ[ℝ] (N × P) :=
  (- LinearMap.fst ℝ N P).prod (LinearMap.snd ℝ N P)

abbrev plus : P →ₗ[ℝ] (N × P) := LinearMap.inr ℝ N P

abbrev dualBetti : Module.Dual ℝ N →ₗ[ℝ] Module.Dual ℝ (N × P) :=
  (LinearMap.fst ℝ N P).dualMap

abbrev period (F : Submodule ℝ (N × P)) := F.mkQ.comp plus

abbrev dualPeriod (F : Submodule ℝ (N × P)) := F.dualAnnihilator.mkQ.comp dualBetti

abbrev first (F : Submodule ℝ (N × P)) : (F × P) →ₗ[ℝ] (N × P) :=
  F.subtype.coprod plus

abbrev last (F : Submodule ℝ (N × P)) : (N × P) →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (dualPeriod F)) :=
  (((LinearMap.ker (dualPeriod F)).subtype).dualMap.comp (Module.Dual.eval ℝ N)).comp
    (LinearMap.fst ℝ N P)

/-- Short exactness of the real sequence in the period diagram. -/
theorem main : ∀ (N P : Type*) [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    (F : Submodule ℝ (N × P)), Disjoint F (F.map sign) →
    Function.Injective (first F) ∧ (first F).range = (last F).ker ∧
      Function.Surjective (last F) := by sorry

end OMA.S_mo_297685
