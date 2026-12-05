import Mathlib

namespace OMA.S_arxiv_2204_14182

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- The regular left action on the vector-space dual. -/
def rightTranslateDual (a : A) (f : Module.Dual k A) : Module.Dual k A :=
  f.comp (LinearMap.mulRight k a)

/-- In finite dimension, a linear comultiplication is uniquely specified by
the transposed bilinear product on the dual. -/
abbrev DualProduct (k A : Type) [Field k] [Ring A] [Algebra k A] :=
  Module.Dual k A →ₗ[k] Module.Dual k A →ₗ[k] Module.Dual k A

def Compatible (m : DualProduct k A) : Prop :=
  (∀ f g h, m (m f g) h = m f (m g h)) ∧
  (∀ f g a x, m f g (a*x) = m (f.comp (LinearMap.mulLeft k a)) g x) ∧
  (∀ f g a x, m f g (x*a) = m f (rightTranslateDual a g) x)

def Counital (m : DualProduct k A) : Prop :=
  ∃ e, ∀ f, m e f = f ∧ m f e = f

/-- The functional gives a nondegenerate associative form (x,a) ↦ e(xa). -/
def Frobenius (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ e : Module.Dual k A, Function.Bijective (fun a : A => rightTranslateDual a e)

theorem main : ∀ (k A : Type) [Field k] [CharZero k] [Ring A] [Nontrivial A]
    [Algebra k A] [FiniteDimensional k A],
    Module.Injective A A → Module.Injective Aᵐᵒᵖ Aᵐᵒᵖ →
    ∃ m : DualProduct k A, m ≠ 0 ∧ Compatible m ∧ (Counital m ↔ Frobenius k A) := by
  sorry

end OMA.S_arxiv_2204_14182
