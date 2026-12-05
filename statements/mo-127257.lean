import Mathlib

/-!
# Hodge structures as complex structures

Source: https://mathoverflow.net/questions/127257
Credit: @Aryan-Poonacha

Write V = ℝ ⊗[ℚ] H. Its complexification consists of pairs (x,y)
representing x+iy. Multiplication by i sends (x,y) to (−y,x), and
conjugation sends (x,y) to (x,−y). A real subspace is complex-linear
exactly when it is stable under multiplication by i. The two ordered
summands have types (1,0) and (0,1). The last equivalence identifies
the first summand as the positive i-eigenspace of the extended operator.
-/
namespace OMA.S_mo_127257

abbrev RSpace (H : Type*) [AddCommGroup H] [Module ℚ H] := TensorProduct ℚ ℝ H

def ComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  {J : V →ₗ[ℝ] V // ∀ x, J (J x) = -x}

def Hodge (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  {d : Submodule ℝ (V × V) × Submodule ℝ (V × V) //
    IsCompl d.1 d.2 ∧
    (∀ x y, (x,y) ∈ d.1 → (-y,x) ∈ d.1) ∧
    (∀ x y, (x,y) ∈ d.2 → (-y,x) ∈ d.2) ∧
    ∀ x y, (x,y) ∈ d.1 ↔ (x,-y) ∈ d.2}

theorem main : ∀ (H : Type*) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H],
    ∃ e : ComplexStructure (RSpace H) ≃ Hodge (RSpace H),
      ∀ J x y, (x,y) ∈ (e J).val.1 ↔ y = -J.val x := by
  sorry

end OMA.S_mo_127257
