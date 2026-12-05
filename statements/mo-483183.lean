import Mathlib
/-! # Finite groups of Lie type
https://mathoverflow.net/questions/483183
-/
namespace OMA.S_mo_483183
instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev k := ZMod 5
abbrev K := AlgebraicClosure k
abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R
noncomputable abbrev liftM (B : M k) : M K := B.map (algebraMap k K)
noncomputable abbrev F (A : M K) : M K := A.map (frobenius K 5)
/-- Equality of matrix representatives modulo the central subgroup {±I}. -/
def same (A B : M K) : Prop := A = B ∨ A = -B
/-- Parametrization of the Frobenius-fixed classes in SL₄/μ₂, and of the fixed matrices in SL₄. The intermediate group uses matrix multiplication on the displayed representatives modulo `same`. -/
theorem main : ∃ t : K, t ^ 4 = -1 ∧
  (∀ A : M K, (A.det = 1 ∧ same (F A) A) ↔
    (∃ B : M k, B.det = 1 ∧ A = liftM B) ∨
    (∃ B : M k, B.det = -1 ∧ A = t • liftM B)) ∧
  (∀ A : M K, (A.det = 1 ∧ F A = A) ↔ ∃ B : M k, B.det = 1 ∧ A = liftM B) := by sorry
end OMA.S_mo_483183
