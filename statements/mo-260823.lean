import Mathlib

/-!
# A coherent structure sheaf with a noncoherent nilradical

Source: https://mathoverflow.net/questions/260823
Credit: @joaonevess

Let $A$ be a commutative ring with $1$. We say that $A$ is coherent if and only
if every finitely generated ideal of $A$ is finitely presented.

Does there exist a coherent ring such that nil-radical of $A$ is NOT finitely
generated?

Actually, my question is, Does there exist a coherent structure sheaf
$\mathcal O_X$ such that nilradical sheaf $\mathcal N_X$ is not coherent?

The score-two answer supplies an example with graded coherence and leaves
ungraded coherence open. The proof gives a different example: quotient the
valuation ring of the Hahn field with rational exponents and rational
coefficients by the monomial of value one. Finitely generated ideals and
annihilators of single elements are principal. The nilradical has elements of
arbitrarily small positive valuation. The spectrum is a single point, and its
global nilradical is the same ideal.

Ring coherence is stated with the definition in the question. A coherent
structure sheaf on a scheme has a neighborhood basis of coherent affine
coordinate rings, expressed by a coherent affine neighborhood at each point.
On a coherent scheme the quasi-coherent nilradical is coherent exactly when
it is locally of finite presentation. `Scheme.nilradical` is the radical of
the zero ideal sheaf, with its ideal of sections on each affine open.
The statement includes both existential questions.
-/

namespace OMA.S_mo_260823

open AlgebraicGeometry

def CoherentRing (R : Type*) [CommRing R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

def CoherentStructure (X : Scheme) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ CoherentRing Γ(X, U.val)

def CoherentNilradical (X : Scheme) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
    Module.FinitePresentation Γ(X, U.val) (X.nilradical.ideal U)

theorem main :
    (∃ A : CommRingCat.{0}, CoherentRing A ∧ ¬ (nilradical A).FG) ∧
      (∃ X : Scheme.{0}, CoherentStructure X ∧ ¬ CoherentNilradical X) := by
  sorry

end OMA.S_mo_260823
