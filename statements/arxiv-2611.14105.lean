import Mathlib

/-!
# Monic polynomial models carry a relative Frobenius trace

Source: https://arxiv.org/abs/2611.14105, Lemma 5.5, parts (1) and (2) (Paul-Eugène Parent,
"Thom morphisms, self-intersection, and the sectional category of a section")

Let `B` be a commutative ring and `p = x^(r+1) + a_r x^r + ⋯ + a_1 x` a monic polynomial of
degree `r + 1` over `B`, and put `S = B[x]/(p)`. Then `S` is a finite free `B`-module (with
basis `1, x, …, x^r`), and the `B`-linear form `λ : S → B` taking the coefficient of `x^r`
is a relative Frobenius trace: the pairing `(s, t) ↦ λ(st)` is perfect, that is, the adjoint
map `S → Hom_B(S, B)`, `s ↦ (t ↦ λ(st))`, is an isomorphism of `B`-modules.

Modelling notes. In the paper `B` is a connected commutative differential graded algebra
over `ℚ`, `x` has positive even degree, `p` is homogeneous with closed coefficients and
`r ≥ 1`. The statement here is the underlying ungraded algebra, which is where the content
of the perfectness claim lies; it is stated for every commutative ring `B` and every monic
`p` of degree `r + 1` (the vanishing of the constant term of `p` and `r ≥ 1`, which the
paper uses for the augmentation, are not needed and are not assumed). The degree shift, the
closedness of `λ` and part (3) of the lemma (the Koszul type model `B ⊗ Λ(x, y)`) are not
formalized. This is a result proved in the paper, not its open question on module versus
relative sectional category.
-/

namespace OMA.S_arxiv_2611_14105

open Polynomial

/-- The trace `λ : B[x]/(p) → B`: the coefficient of `x^r` of the reduced representative
(the remainder modulo the monic polynomial `p`). -/
noncomputable def trace {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ) :
    AdjoinRoot p →ₗ[B] B :=
  (Polynomial.lcoeff B r) ∘ₗ (AdjoinRoot.modByMonicHom hp)

/-- The adjoint of the trace pairing: `s ↦ (t ↦ λ(s * t))`, from `S = B[x]/(p)` to its
`B`-linear dual. -/
noncomputable def pairing {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ) :
    AdjoinRoot p →ₗ[B] Module.Dual B (AdjoinRoot p) :=
  (LinearMap.mul B (AdjoinRoot p)).compr₂ (trace p hp r)

/-- Lemma 5.5 (1)-(2): for monic `p` of degree `r + 1`, the quotient `B[x]/(p)` is finite free
over `B`, and the coefficient of `x^r` is a Frobenius trace (the trace pairing is perfect). -/
theorem main :
    ∀ (B : Type) [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ), p.natDegree = r + 1 →
      Module.Free B (AdjoinRoot p) ∧ Module.Finite B (AdjoinRoot p) ∧
        Function.Bijective (pairing p hp r) := by
  sorry

end OMA.S_arxiv_2611_14105
