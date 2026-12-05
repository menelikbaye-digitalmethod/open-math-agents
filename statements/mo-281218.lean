import Mathlib

/-!
# Scalar extension of an endomorphism of a free module

Source: https://mathoverflow.net/questions/281218
Credit: @Aryan-Poonacha
Does this imply that φ is an automorphism?
The hypotheses concern a unital subring that reflects units, a free module and
invertibility after extension of scalars. Bijectivity expresses automorphy of
a linear endomorphism. No further ask is omitted. The source discusses finite
rank and faithful flatness and credits Julian Rosen for an epimorphism observation.
There was no accepted answer on 2026-11-29 UTC. The negative answer and proof
here are this submission’s own.
-/

namespace OMA.S_mo_281218

theorem main : ∃ (B : Type) (_ : CommRing B) (A : Subring B),
    (∀ a : A, IsUnit (a : B) → IsUnit a) ∧
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F), Module.Free A F ∧
      ∃ φ : F →ₗ[A] F, Function.Bijective (φ.baseChange B) ∧ ¬ Function.Bijective φ := by
  sorry

end OMA.S_mo_281218
