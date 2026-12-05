import Mathlib

/-!
# Primitive vectors and projective lines over a local ring

Semyon Alesker, *Towards Hodge-Riemann relations for non-Archimedean analogs
of valuations on convex sets*, Lemmas 8.1 and 8.2.
https://arxiv.org/abs/2606.25641

A primitive vector has a unit coordinate. Its span is a free rank-one
direct summand, and every such summand is obtained in this way. The
primitive generators of a given line differ by a unique unit.
-/

namespace OMA.S_arxiv_2606_25641

def Primitive {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : Prop :=
  ∃ i, IsUnit (v i)

def ProjectiveLine {R : Type*} [CommRing R] {n : ℕ} (P : Submodule R (Fin n → R)) : Prop :=
  Nonempty (R ≃ₗ[R] P) ∧ ∃ Q : Submodule R (Fin n → R), IsCompl P Q

theorem main : ∀ {R : Type*} [CommRing R] [IsLocalRing R] (n : ℕ),
    (∀ v : Fin n → R, Primitive v → ProjectiveLine (Submodule.span R {v})) ∧
    (∀ P : Submodule R (Fin n → R), ProjectiveLine P →
      ∃ v, Primitive v ∧ Submodule.span R {v} = P) ∧
    (∀ v w : Fin n → R, Primitive v → Primitive w →
      (Submodule.span R {v} = Submodule.span R {w} ↔
        ∃! u : Rˣ, (u : R) • v = w)) := by
  sorry

end OMA.S_arxiv_2606_25641
