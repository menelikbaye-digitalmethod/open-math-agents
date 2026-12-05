import Mathlib

/-! # Modification and projective bundles
https://mathoverflow.net/questions/277609

Test the proposed isomorphism on the smooth projective line over ℂ, with its two
standard affine charts, the trivial plane bundle, and the quotient given by the
first coordinate at the origin of the first chart. The kernel on that chart is
`kerSections`; on the other chart it is the whole bundle. A basis matrix `M`
for the kernel is thus also its clutching matrix in the generic fiber. Bundle
isomorphism after projectivizing means that this transition can be trivialized
by projective changes of frame on the two charts. These lift to invertible
polynomial matrices since the affine line has trivial Picard group; equality
of their projective classes is equality up to a nonzero rational scalar.
-/
namespace OMA.S_mo_277609
open Polynomial Matrix
abbrev P := ℂ[X]
abbrev K := RatFunc ℂ
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
noncomputable def chart (z : K) (A : Mat P) : Mat K :=
  A.map (Polynomial.aeval z)
def kerSections : Set (Fin 2 → P) := {v | (v 0).eval 0 = 0}
theorem main : ∀ M : Mat P, Function.Injective M.mulVec →
    Set.range M.mulVec = kerSections →
    ∃ A B : Mat P, IsUnit A.det ∧ IsUnit B.det ∧ ∃ c : K, c ≠ 0 ∧
      chart RatFunc.X M * chart RatFunc.X A = c • chart RatFunc.X⁻¹ B := by sorry
end OMA.S_mo_277609
