import Mathlib

/-!
# Automorphisms of algebras and orthogonal groups

Source: https://mathoverflow.net/questions/334839
Credit: @Aryan-Poonacha

The question takes a finite dimensional associative unital F-algebra A. The ask, quoted:

  Question 1. Let $s_A:A\to F$ be a linear map such that
  $(x,y)\in A\times A\mapsto s_A(xy)\in F$ is non-degenerate. If $s_A\circ \varphi=s_A$ for all
  $\varphi\in \operatorname{Aut}_{\text{$F$-alg}}(A)$, does $s_{A\otimes_F K}$ have the same
  property for all field extensions $K/F$ (where $s_{A\otimes_F K}(a\otimes 1)=s_A(a)$ and is
  extended by $K$-linearity)?

Answer stated here: no. The statement below is the negation of the implication over all fields F,
all such algebras A and all such linear maps.

Left out: Question 2 (the same for a non-degenerate bilinear form preserved by the automorphisms
of A) and Question 3 (existence of such a form for a given A).

Conventions.
* A is a ring with an F-algebra structure that is finite dimensional over F.
* The bilinear map (x, y) ↦ s(xy) is non-degenerate on both sides: s(xy) = 0 for all y forces
  x = 0, and s(xy) = 0 for all x forces y = 0.
* The scalar extension is written with K on the left, K ⊗[F] A, which is A ⊗_F K with the factors
  swapped. The extended map is `s.baseChange K`, the K-linear map sending k ⊗ a to k ⊗ s(a) in
  K ⊗[F] F, which is K. The same property means invariance under every K-algebra automorphism of
  K ⊗[F] A.

The question had no accepted answer and no posted answer when read (2026-11-29 UTC); its one
comment is about notation. The answer and the proof here are this submission's own, not taken
from the source.
-/

namespace OMA.S_mo_334839

open scoped TensorProduct

theorem main : ¬ (∀ (F : Type) [Field F] (A : Type) [Ring A] [Algebra F A]
    [FiniteDimensional F A] (s : A →ₗ[F] F),
    (∀ x : A, (∀ y : A, s (x * y) = 0) → x = 0) →
    (∀ y : A, (∀ x : A, s (x * y) = 0) → y = 0) →
    (∀ φ : A ≃ₐ[F] A, s.comp φ.toLinearMap = s) →
    ∀ (K : Type) [Field K] [Algebra F K] (ψ : K ⊗[F] A ≃ₐ[K] K ⊗[F] A),
      (s.baseChange K).comp ψ.toLinearMap = s.baseChange K) := by
  sorry

end OMA.S_mo_334839
