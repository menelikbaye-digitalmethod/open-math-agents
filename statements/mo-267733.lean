import Mathlib

/-!
Source: https://mathoverflow.net/questions/267733

In which order can one take algebraic closure and metric completion to
obtain a complete algebraically closed field? As in the real and p-adic
examples, the metric comes from an absolute value. Choose its extension to
an algebraic closure. Completing that normed algebraic closure suffices in
every characteristic, including for archimedean absolute values.

Here F is the original normed field, A is its algebraic closure endowed
with the extending norm, and the displayed map is the composite embedding
of F into the resulting complete algebraically closed field.
A MathOverflow comment gave the algebraic-closure-first construction.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_267733

theorem main : ∀ (F A : Type*) [NormedField F] [NormedField A] [NormedAlgebra F A]
    [IsAlgClosure F A],
    CompleteSpace (UniformSpace.Completion A) ∧ IsAlgClosed (UniformSpace.Completion A) ∧
    Isometry (fun x : F => ((algebraMap F A x : A) : UniformSpace.Completion A)) := by
  sorry

end OMA.S_mo_267733

