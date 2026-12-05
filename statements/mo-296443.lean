import Mathlib
/-! # The splitting in the decomposition theorem
https://mathoverflow.net/questions/296443

We state the counterexample on degree-one cohomology, using the period-lattice description H¹(T,ℂ) = Hom(Λ,ℂ) for a complex torus. Take E = ℂ/(ℤ+iℤ) and the smooth projective first projection E×E → E. The two terms in degree one of the split object are the characters of the base and the characters of the fiber (the direct-image systems are constant). The automorphism (x,y) ↦ (x,y+x) fixes the base and acts by translations on fibers, hence acts identically on both split terms. On total cohomology it acts by precomposition on lattice characters. A canonical splitting would induce an equivariant isomorphism between these representations, even as sets. -/
namespace OMA.S_mo_296443
abbrev L := ℤ × ℤ
abbrev H (A : Type) [AddZeroClass A] := A →+ ℂ

def shear : (L × L) →+ (L × L) where
  toFun z := (z.1,z.2 + z.1)
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp <;> abel

theorem main : ¬ ∃ e : H (L × L) ≃ H L × H L, ∀ χ, e (χ.comp shear) = e χ := by sorry
end OMA.S_mo_296443
