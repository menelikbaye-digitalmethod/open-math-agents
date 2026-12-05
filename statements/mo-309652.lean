import Mathlib

/-!
# Questions on weakly symmetric algebras

Source: https://mathoverflow.net/questions/309652
Credit: @lucataco

The question (asked by Mare). A finite dimensional algebra `A` over a field `K` is called
*weakly symmetric* in case `soc(P) = top(P)` for every indecomposable projective module `P`, and
*symmetric* in case `D(A) ≅ A` as `A`-bimodules. The second of the three displayed questions
asks: *Is there a construction of weakly symmetric algebras over the field `F_2` with two
elements that are not symmetric?*

Status on the page: two answers. Mare (answer 374280) reports that, according to the computer
algebra package QPA, the algebra `K<x,y>/(x^2, y^3, (x+y)^3)` over the field with two elements is
weakly symmetric but not symmetric. Dave Benson (answer 451973) gives a four dimensional algebra
over `F_2` built from the field with four elements and its nontrivial automorphism, and argues
that it is weakly symmetric but not symmetric.

What `main` states: there is a finite dimensional algebra over `ZMod 2` (the field with two
elements) that is weakly symmetric and not symmetric.

Conventions and encoding.
* Modules are right modules; a right `A`-module is a module over the opposite ring `Aᵐᵒᵖ`, and
  `A` itself is a right `A`-module by right multiplication.
* The socle `soc(M)` is the sum of all simple submodules of `M` (the atoms of the lattice of
  submodules). The top is `top(M) = M / rad(M)`, where `rad(M)` is the intersection of the
  maximal submodules, which is Mathlib's `Module.jacobson`. `soc(P) = top(P)` is read, as usual,
  as an isomorphism of right `A`-modules.
* The indecomposable projective right modules of a finite dimensional algebra are, up to
  isomorphism, exactly the right ideals `eA` with `e` a primitive idempotent (a nonzero
  idempotent that is not the sum of two nonzero orthogonal idempotents). Weakly symmetric is
  encoded with these: for every primitive idempotent `e`, `soc(eA) ≅ eA / rad(eA)`.
* `D(A) = Hom_K(A, K)` with its usual bimodule structure `(x · f · z)(a) = f(z a x)`. Symmetric
  means that there is an additive bijection `φ : A → D(A)` with `φ(x y z) = x · φ(y) · z` for all
  `x, y, z`, i.e. `φ (x * y * z) a = φ y (z * a * x)`.

Not stated here: the first question (whether weakly symmetric implies symmetric for
representation-finite algebras) and the third question (about monoid algebras).
-/

namespace OMA.S_mo_309652

universe u v

/-- The socle of a module: the sum of its simple submodules, i.e. of the atoms of the lattice of
submodules. -/
def socle (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {N : Submodule R M | IsAtom N}

/-- A primitive idempotent: a nonzero idempotent that is not the sum of two nonzero orthogonal
idempotents. -/
def IsPrimitiveIdempotent {A : Type u} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : A, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 →
      e = f + g → f = 0 ∨ g = 0

/-- The right ideal `eA`, as a right `A`-module (a submodule of `A` over `Aᵐᵒᵖ`). -/
def rightIdeal {A : Type u} [Ring A] (e : A) : Submodule Aᵐᵒᵖ A :=
  Submodule.span Aᵐᵒᵖ {e}

/-- Weakly symmetric: for every primitive idempotent `e`, the socle of the indecomposable
projective right module `eA` is isomorphic to its top `eA / rad(eA)`. -/
def IsWeaklySymmetric (A : Type u) [Ring A] : Prop :=
  ∀ e : A, IsPrimitiveIdempotent e →
    Nonempty (socle Aᵐᵒᵖ (rightIdeal e) ≃ₗ[Aᵐᵒᵖ]
      (rightIdeal e ⧸ Module.jacobson Aᵐᵒᵖ (rightIdeal e)))

/-- Symmetric: `D(A) = Hom_K(A, K)` is isomorphic to `A` as an `A`-bimodule, where
`(x · f · z)(a) = f(z a x)`. -/
def IsSymmetric (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ φ : A ≃+ Module.Dual K A, ∀ x y z a : A, φ (x * y * z) a = φ y (z * a * x)

/-- There is a finite dimensional algebra over the field with two elements that is weakly
symmetric but not symmetric. -/
theorem main : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A),
    FiniteDimensional (ZMod 2) A ∧ IsWeaklySymmetric A ∧ ¬ IsSymmetric (ZMod 2) A := by
  sorry

end OMA.S_mo_309652
