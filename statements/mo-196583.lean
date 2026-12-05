import Mathlib

/-!
# Hilbert $C^*$-module over approximately finite $C^*$-algebra

Source: https://mathoverflow.net/questions/196583 (Diana, 15 February 2015)
Credit: @sobrien032

Is there a construction of a Hilbert c*-module over an approximately finite c*-algebra using
Hilbert c*-modules over finite algebras? How do we get a Hilbert c*-module over an inductive limit
of such finite algebras?

`main` states the affirmative answer by specifying the Hilbert module completion of a
compatible system, as in Nik Weaver's answer (https://mathoverflow.net/a/294067).

Here finite algebras are finite-dimensional complex C⋆-algebras. An AF presentation is the
usual presentation by an increasing family of finite-dimensional C⋆-subalgebras with dense
union, written with injective maps into the limit algebra. The index is directed and nonempty,
and can in particular be `ℕ`. The coefficient maps may be nonunital. Compatibility means
that the complex-linear stage maps intertwine the actions and preserve the inner products via
the coefficient bonding maps. These conditions force the module maps to be isometric. Both
sentences are addressed by the same construction. The output is a complete Hilbert module
with compatible, jointly dense isometric copies of the stages, so its underlying normed
space is a completion of their algebraic union. The two extension identities specify the
action and inner product on that union. Mathlib's `CStarModule` writes the coefficient on the
left of the inner product in its action identity. For the usual right-module convention one
uses the opposite coefficient algebras, so their multiplication is reversed.
-/

namespace OMA.S_mo_196583

universe u v w z

theorem main :
    ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A : Type v) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (B : ι → Type w) (E : ι → Type z)
      [∀ i, NonUnitalCStarAlgebra (B i)] [∀ i, PartialOrder (B i)]
      [∀ i, StarOrderedRing (B i)] [∀ i, FiniteDimensional ℂ (B i)]
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
      [∀ i, CompleteSpace (E i)] [∀ i, SMul (B i) (E i)] [∀ i, CStarModule (B i) (E i)]
      (b : ∀ i j, i ≤ j → B i →⋆ₙₐ[ℂ] B j)
      (e : ∀ i j, i ≤ j → E i →ₗ[ℂ] E j)
      [DirectedSystem B (b · · ·)] [DirectedSystem E (e · · ·)]
      (f : ∀ i, B i →⋆ₙₐ[ℂ] A),
      (∀ i, Function.Injective (f i)) →
      (∀ i j h a, f j (b i j h a) = f i a) →
      Dense (⋃ i, Set.range (f i)) →
      (∀ i j h a x, e i j h (a • x) = b i j h a • e i j h x) →
      (∀ i j h x y, inner (B j) (e i j h x) (e i j h y) = b i j h (inner (B i) x y)) →
      ∃ (F : Type (max u z)) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
        (_ : SMul A F) (_ : CStarModule A F) (g : ∀ i, E i →ₗᵢ[ℂ] F),
        (∀ i j h x, g j (e i j h x) = g i x) ∧
        Dense (⋃ i, Set.range (g i)) ∧
        (∀ i a x, g i (a • x) = f i a • g i x) ∧
        (∀ i x y, inner A (g i x) (g i y) = f i (inner (B i) x y)) := by
  sorry

end OMA.S_mo_196583
