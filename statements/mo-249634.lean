import Mathlib

namespace OMA.S_mo_249634

/-- Function field of the projective plane, computed on its affine chart. -/
abbrev Plane (k : Type*) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

/-- A bounded purely inseparable inclusion of function fields. -/
def BoundedPI {k L M : Type*} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] (p : ℕ) (f : L →ₐ[k] M) : Prop :=
  ∃ e : ℕ, ∀ y : M, ∃ x : L, f x = y ^ (p ^ e)

/-- What are sufficient and necessary conditions to be a generalized Zariski surface over a finite field?
https://mathoverflow.net/questions/249634 -/
theorem main : ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP k p],
    (∃ f : F →ₐ[k] Plane k, BoundedPI p f) ↔
    (∃ g : Plane k →ₐ[k] F, BoundedPI p g) := by sorry

end OMA.S_mo_249634
