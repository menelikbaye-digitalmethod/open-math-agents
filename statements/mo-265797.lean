import Mathlib

/-! # Didactic (counter-)examples in algebraic groups and groups schemes
https://mathoverflow.net/questions/265797 -/

namespace OMA.S_mo_265797

/-- The points of the Frobenius kernel of the additive group in characteristic two. -/
def Alpha (R : Type*) [CommRing R] := {x : R // x ^ 2 = 0}
/-- The points of the Frobenius kernel of the multiplicative group in characteristic two. -/
def Mu (R : Type*) [CommRing R] := {u : Rˣ // u ^ 2 = 1}
/-- The points of the constant group of order two, as the scheme of idempotents. -/
def ConstantTwo (R : Type*) [CommRing R] := {x : R // x ^ 2 = x}

theorem main :
    (∀ (R : Type) [CommRing R] [CharP R 2] [IsReduced R],
      Subsingleton (Alpha R) ∧ Subsingleton (Mu R)) ∧
    (∀ (k : Type) [Field k] [CharP k 2],
      Nontrivial (Alpha (DualNumber k)) ∧ Nontrivial (Mu (DualNumber k)) ∧
      Nonempty (ConstantTwo k ≃ Bool)) := by sorry

end OMA.S_mo_265797
