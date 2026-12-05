import Mathlib

/-! # Tachikawa conjecture for commutative algebras
https://mathoverflow.net/questions/259094

We test the proposed tensor map at A = ℚ[t]/(t²), M = A/(t).
We use coordinates in the basis (1,t): multiplication by t is X.
An A-bimodule is equivalently a rational vector space with commuting
square-zero operators L,R (left and right t). A Yoneda representative of
HH¹ is a short exact sequence A ↪ E ↠ A of such bimodules. Tensoring on
the right with M amounts to dividing by the image of R. The resulting
extension of M by M is nonsplit exactly when no lift of 1 in E/R(E) is
killed by L. The conditions on v below are precisely lift and annihilation.
-/
namespace OMA.S_mo_259094
abbrev V := ℚ × ℚ
def X (a : V) : V := (0,a.1)

/-- Specialization of the proposed existence to the simple module of the dual numbers. -/
theorem main : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : FiniteDimensional ℚ E)
    (L R : E →ₗ[ℚ] E) (i : V →ₗ[ℚ] E) (p : E →ₗ[ℚ] V),
    (∀ v, L (L v) = 0) ∧ (∀ v, R (R v) = 0) ∧ (∀ v, L (R v) = R (L v)) ∧
    Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p ∧
    (∀ a, L (i a) = i (X a)) ∧ (∀ a, R (i a) = i (X a)) ∧
    (∀ v, p (L v) = X (p v)) ∧ (∀ v, p (R v) = X (p v)) ∧
    ¬ ∃ v, (p v).1 = 1 ∧ L v ∈ LinearMap.range R := by sorry
end OMA.S_mo_259094
