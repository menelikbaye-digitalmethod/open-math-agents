import Mathlib

/-! # Hypercomplex structures and tangent space decompositions
https://mathoverflow.net/questions/456046
-/
namespace OMA.S_mo_456046

abbrev EndC (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def Split {V : Type*} [AddCommGroup V] [Module ℂ V] (A : EndC V) : Prop :=
  IsCompl (A.eigenspace Complex.I) (A.eigenspace (-Complex.I))

/-- Incidence test using only the summands of the first two decompositions:
first split x = u+v along J, then split the difference u-v along I. -/
def Slice {V : Type*} [AddCommGroup V] [Module ℂ V] (I J : EndC V) (t : ℂ) : Set V :=
  {x | ∃ u ∈ J.eigenspace Complex.I, ∃ v ∈ J.eigenspace (-Complex.I),
    u + v = x ∧ ∃ a ∈ I.eigenspace Complex.I, ∃ b ∈ I.eigenspace (-Complex.I),
      a + b = u - v ∧ b - a = t • x}

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (I J K : EndC V),
    (∀ A ∈ ({I, J, K} : Set (EndC V)), ∀ x, A (A x) = -x) →
    Split I → Split J → Split K →
    ((∀ x, I (J (K x)) = -x) ↔
      ∀ t ∈ ({Complex.I, -Complex.I} : Set ℂ), (K.eigenspace t : Set V) = Slice I J t) := by sorry

end OMA.S_mo_456046
