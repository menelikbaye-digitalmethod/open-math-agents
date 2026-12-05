import Mathlib

/-!
# The Weak Lefschetz Property for height four equigenerated complete intersections

Source: https://arxiv.org/abs/2212.09890 (Mats Boij, Juan Migliore, Rosa M. Miró-Roig and Uwe Nagel,
On the Weak Lefschetz Property for height four equigenerated complete intersections, 2022)
Credit: @K0-3A

Abstract: "We consider the conjecture that all artinian height 4 complete intersections of forms of
the same degree d have the Weak Lefschetz Property (WLP)." The paper proves it for `d = 3, 4, 5`
(Proposition 5.2, Theorem 5.3, Corollary 5.4; `d = 2` was known); the introduction notes that WLP
for complete intersections "has been asked and conjectured by many authors", first in 1991. `main`
is this conjecture for every degree `d ≥ 1`.

Conventions, from the paper.
* "R = k[x1,x2,x3,x4] is the polynomial ring in four variables where k is an algebraically closed
  field of characteristic zero." `main` quantifies over every such `k : Type`.
* The complete intersection is `I = ⟨F₁, F₂, F₃, F₄⟩` with each `Fᵢ` a form (homogeneous
  polynomial) of degree `d`, and `A = R/I` artinian. Four homogeneous generators of an ideal of
  height 4 in four variables form a regular sequence, and `R/I` is artinian exactly when it is a
  finite-dimensional `k`-vector space; so "artinian height 4 complete intersection of forms of
  degree `d`" is stated as: each `F i` is homogeneous of degree `d` and `R/I` is finite-dimensional.
* `[A]_t` is the image in `A` of the forms of degree `t` (`piece`).
* WLP: "for a general linear form L, the homomorphism ×L: [A]_t → [A]_{t+1} has maximal rank for
  all t." Maximal rank (injective or surjective) is stated as: the image `L·[A]_t` has dimension
  `min (dim [A]_t) (dim [A]_{t+1})` (it lies in `[A]_{t+1}` and has dimension at most `dim [A]_t`).
  The forms `L` with this property for all `t` form a Zariski-open subset of the space of linear
  forms (finitely many `t` matter, each a non-vanishing minor), so over the infinite field `k` a
  general `L` has it as soon as one does; `HasWLP` asks for one such linear form.
* Numerical check (Python, exact rationals): for the monomial complete intersections
  `(x₁^d, …, x₄^d)`, `d = 2, 3, 4`, the form `L = x₁ + x₂ + x₃ + x₄` has maximal rank in every degree
  (Hilbert functions `1,4,6,4,1`, `1,4,10,16,19,16,10,4,1`, …), as Stanley's theorem predicts.
-/

namespace OMA.S_arxiv_2212_09890

open MvPolynomial

variable {k : Type} [Field k]

/-- `[R/I]_t`: the image in `R/I` of the forms of degree `t`. -/
noncomputable def piece (I : Ideal (MvPolynomial (Fin 4) k)) (t : ℕ) :
    Submodule k (MvPolynomial (Fin 4) k ⧸ I) :=
  (homogeneousSubmodule (Fin 4) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- `R/I` has the Weak Lefschetz Property: for some linear form `ℓ`, multiplication by `ℓ` from
`[R/I]_t` to `[R/I]_{t+1}` has maximal rank for every `t`. -/
def HasWLP (I : Ideal (MvPolynomial (Fin 4) k)) : Prop :=
  ∃ ℓ ∈ homogeneousSubmodule (Fin 4) k 1, ∀ t : ℕ,
    Module.finrank k ((piece I t).map (LinearMap.mulLeft k (Ideal.Quotient.mk I ℓ))) =
      min (Module.finrank k (piece I t)) (Module.finrank k (piece I (t + 1)))

/-- Conjecture (Boij–Migliore–Miró-Roig–Nagel): every artinian complete intersection of four forms of
the same degree `d` in four variables, over an algebraically closed field of characteristic zero,
has the Weak Lefschetz Property. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 1 ≤ d →
      ∀ F : Fin 4 → MvPolynomial (Fin 4) k,
        (∀ i, F i ∈ homogeneousSubmodule (Fin 4) k d) →
        FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F)) →
        HasWLP (Ideal.span (Set.range F)) := by
  sorry

end OMA.S_arxiv_2212_09890
