import Mathlib

/-!
# Primitive idempotents in semisimple group algebras

Source: https://mathoverflow.net/questions/485597 (asked by khashayar)
Credit: formalized by @fabiengrilleau

For a finite group `G`, the asker looks for a way to build a primitive idempotent of `ℝG` from a
primitive idempotent `e` of `ℂG`, in the complex and quaternion cases. With the map
`bar : ∑ a_g g ↦ ∑ conj(a_g) g` on `ℂG`, the final question reads:

  If `e` is a primitive idempotent in `ℂG`, then is `(e + bar e)/2` a primitive idempotent
  in `ℝG`?

No answer or comment was posted when the page was read on 2026-11-30 UTC. The answer below (no)
and its proof are this submission's own.

Formalization. A primitive idempotent of a ring is a nonzero idempotent that is not the sum of two
nonzero orthogonal idempotents. `G = Multiplicative (ZMod 4)` is the cyclic group of order 4, and
`ℂG`, `ℝG` are Mathlib's `MonoidAlgebra ℂ G`, `MonoidAlgebra ℝ G`; `bar` applies complex
conjugation to every coefficient. `ℝG` sits in `ℂG` through `MonoidAlgebra.mapRingHom G ofRealHom`,
an injective ring map, so an element of `ℝG` whose image in `ℂG` is not idempotent is not
idempotent in `ℝG`. The statement gives a primitive idempotent `e` of `ℂG` such that
`(1/2) • (e + bar e)` is not idempotent in `ℂG`, hence not a primitive idempotent of `ℝG`, while
`e + bar e` is the image of a primitive idempotent `E` of `ℝG`.
-/

namespace OMA.S_mo_485597

/-- The cyclic group of order 4. -/
abbrev G : Type := Multiplicative (ZMod 4)

/-- A primitive idempotent: a nonzero idempotent that is not the sum of two nonzero orthogonal
idempotents. -/
def IsPrimitiveIdempotent {A : Type} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ a b : A, IsIdempotentElem a → IsIdempotentElem b → a * b = 0 → b * a = 0 → a + b = e →
      a = 0 ∨ b = 0

/-- `bar (∑ a_g g) = ∑ conj(a_g) g`. -/
noncomputable def bar (x : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G (starRingEnd ℂ) x

theorem main :
    ∃ e : MonoidAlgebra ℂ G, IsPrimitiveIdempotent e ∧
      ¬ IsIdempotentElem ((1 / 2 : ℂ) • (e + bar e)) ∧
      ∃ E : MonoidAlgebra ℝ G, IsPrimitiveIdempotent E ∧
        MonoidAlgebra.mapRingHom G Complex.ofRealHom E = e + bar e := by
  sorry

end OMA.S_mo_485597
