import Mathlib

namespace OMA.S_arxiv_2312_14711

universe u

/-- The point-evaluation functionals identify a proper Banach function space
with an actual space of real-valued functions when this map is injective. -/
def values {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : X → B →L[ℝ] ℝ) (b : B) : X → ℝ := fun x => e x b

/-- Hilbert spaces are bundled to quantify over the factoring space. -/
structure Hilb where
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℝ carrier]
  [complete : CompleteSpace carrier]

instance (H : Hilb) : NormedAddCommGroup H.carrier := H.group
instance (H : Hilb) : InnerProductSpace ℝ H.carrier := H.inner
instance (H : Hilb) : CompleteSpace H.carrier := H.complete

/-- Theorem 6 of Schölpple and Steinwart. A Banach function space inclusion factors through a Hilbert space exactly when an intermediate reproducing kernel Hilbert space exists. Its point evaluations satisfy a uniform multiple of the ambient bounds, yielding a bounded kernel for the ambient bounded functions. -/
theorem main :
    ∀ (X E F : Type u) [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (e : X → E →L[ℝ] ℝ) (f : X → F →L[ℝ] ℝ) (i : E →L[ℝ] F),
      Function.Injective (values e) → Function.Injective (values f) →
      (∀ a, values f (i a) = values e a) →
      ((∃ (G : Hilb.{u}) (U : E →L[ℝ] G.carrier) (V : G.carrier →L[ℝ] F), V.comp U = i) ↔
       ∃ (H : Hilb.{u}) (h : X → H.carrier →L[ℝ] ℝ), Function.Injective (values h) ∧
         Set.range (values e) ⊆ Set.range (values h) ∧ Set.range (values h) ⊆ Set.range (values f) ∧
         ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C * ‖f x‖) := by sorry

end OMA.S_arxiv_2312_14711
