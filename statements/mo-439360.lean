import Mathlib

/-!
# The trigonometric $C^*$-algebra

Source: https://mathoverflow.net/questions/439360
Credit: @Aryan-Poonacha

Does this universal algebra exist?
We use the unital complex C*-algebra convention of the free product construction in the source comments, and read the bound as the C*-norm. Identification, structure, K-theory, and redundancy of the bound are omitted. The comments also affirm existence. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_439360

universe u

def relations {A : Type*} [CStarAlgebra A] (x y z : A) : Prop :=
  x * x = x ∧ star x = x ∧ y * y = y ∧ star y = y ∧
  x * z - z * x = y ∧ y * z - z * y = -x ∧ star z = -z ∧ ‖z‖ ≤ 1

theorem main :
    ∃ (U : Type) (s : CStarAlgebra U),
      letI : CStarAlgebra U := s
      ∃ x y z : U, relations x y z ∧
        ∀ (B : Type u) [CStarAlgebra B] (a b c : B),
          relations a b c →
            ∃! f : StarAlgHom ℂ U B, f x = a ∧ f y = b ∧ f z = c := by
  sorry

end OMA.S_mo_439360
