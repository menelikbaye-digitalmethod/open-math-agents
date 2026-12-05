import Mathlib
/-!
# On homotopically inverting maps in DG categories
https://mathoverflow.net/questions/298885

Counterexample for strict DG functor categories. Work over a field, with source
one object of endomorphisms K in degree zero and f its identity. The target
has one object with square-zero algebra K ⊕ Kε, |ε| = -1, d = 0.
We compare isomorphism classes in H⁰ (an invariant of quasi-equivalence).
-/
namespace OMA.S_mo_298885

/-- Images of the four free generators, in the corresponding graded pieces.
The last piece is the zero subspace. The two inverse equations and the last
coherence equation are precisely compatibility with the source differential. -/
structure Extension (K : Type) [Field K] where
  g : K
  x : K
  y : K
  t : (⊥ : Submodule K K)
  dx : g * 1 - 1 = 0
  dy : 1 * g - 1 = 0
  dt : 1 * x - y * 1 = 0

/-- A degree-zero strict natural transformation is its scalar component,
intertwining the images of the generators. Boundaries vanish since d = 0. -/
def Natural {K : Type} [Field K] (F G : Extension K) (a : K) : Prop :=
  a * F.g = G.g * a ∧ a * F.x = G.x * a ∧ a * F.y = G.y * a ∧
  a * F.t.val = G.t.val * a

def Iso {K : Type} [Field K] (F G : Extension K) : Prop :=
  ∃ a b : K, Natural F G a ∧ Natural G F b ∧ a*b = 1 ∧ b*a = 1

/-- The unextended side has just one object: the unique unital K-linear
functor, which preserves the identity. An equivalence of H⁰ categories would
therefore give an extended functor isomorphic to every extended functor. -/
theorem main : ∀ (K : Type) [Field K], ¬ ∃ F : Extension K, ∀ G : Extension K, Iso F G := by sorry
end OMA.S_mo_298885
