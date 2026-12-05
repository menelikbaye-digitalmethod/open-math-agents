import Mathlib

namespace OMA.S_arxiv_2506_09285

/-- An algebra is Dixmier if all its endomorphisms are automorphisms. -/
def Dixmier (K A : Type*) [CommRing K] [Ring A] [Algebra K A] : Prop :=
  ∀ f : A →ₐ[K] A, Function.Bijective f

/-- An algebra is weakly Dixmier if all its injective endomorphisms are
automorphisms. -/
def WeaklyDixmier (K A : Type*) [CommRing K] [Ring A] [Algebra K A] : Prop :=
  ∀ f : A →ₐ[K] A, Function.Injective f → Function.Surjective f

/-- Theorems 3.4 and 3.7 of William Fajardo and Oswaldo Lezama,
*The Dixmier problem for skew PBW extensions and rings*
(https://arxiv.org/abs/2506.09285), in the algebra setting. Dixmier and weakly
Dixmier properties descend from a nonempty full matrix algebra to its base
algebra and from a product algebra to each factor. -/
theorem main :
    ∀ (K A B : Type*) [CommRing K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
      (n : ℕ), 0 < n →
      (Dixmier K (Matrix (Fin n) (Fin n) A) → Dixmier K A) ∧
      (WeaklyDixmier K (Matrix (Fin n) (Fin n) A) → WeaklyDixmier K A) ∧
      (Dixmier K (A × B) → Dixmier K A ∧ Dixmier K B) ∧
      (WeaklyDixmier K (A × B) → WeaklyDixmier K A ∧ WeaklyDixmier K B) := by
  sorry

end OMA.S_arxiv_2506_09285
