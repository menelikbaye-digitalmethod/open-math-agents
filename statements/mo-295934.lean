import Mathlib

/-!
# Two definitions of the super-Virasoro algebra: `Der ℂ[x, ε] ≅ K(1|2)`

Source: https://mathoverflow.net/questions/295934

Question (quoted): Let `A = ℂ[x, ε]` where `x` is an even variable and `ε` is an odd variable
(thus `A` is a commutative super-algebra). Let `𝔤` denote the Lie super-algebra of vector fields
(i.e. differentiations) on `A`. On the other hand, let `B = ℂ[x, ε₁, ε₂]` where `x` is even and
the `ε_i` are odd. Let `θ_i = ε_i ∂/∂x + ∂/∂ε_i`. Let `𝔤'` be the Lie super-algebra of vector
fields on `B` preserving the odd distribution `L` spanned by `θ₁, θ₂`.
Is it true that `𝔤` is isomorphic to `𝔤'`?

Formalized part: the yes/no question, stated affirmatively (`𝔤 ≅ 𝔤'` as Lie superalgebras).
The requests for a reference and for a simple proof are not mathematical claims.

Conventions and reading choices.
* Mathlib has no supercommutative polynomial algebras and no Lie superalgebras, so everything is
  spelled out. `A` is the type of pairs `(f₀, f₁)` of complex polynomials in `x`, read as
  `f₀ + f₁ ε`; `B` is the type of quadruples `(f₀, f₁, f₂, f₁₂)`, read as
  `f₀ + f₁ ε₁ + f₂ ε₂ + f₁₂ ε₁ε₂`. The products `mulA`, `mulB` are the supercommutative ones
  (`ε² = 0`, `ε_i² = 0`, `ε₂ε₁ = -ε₁ε₂`, `x` central). The componentwise product that Lean puts
  on a product type is never used. The vector space structure is the componentwise one.
* `parA`, `parB` are the parity (grading) involutions: identity on the even part, `-1` on the odd
  part. For an operator `D`, `evenPart P D = (D + P D P)/2` and `oddPart P D = (D - P D P)/2` are
  its parity-preserving and parity-reversing components.
* A vector field is a `ℂ`-linear superderivation (`IsSDer`): an operator `D` whose even component
  satisfies `D (a b) = D a * b + a * D b` and whose odd component satisfies
  `D (a b) = D a * b + (-1)^|a| a * D b` (written with the parity involution, so that no
  homogeneity hypothesis on `a` is needed). So `𝔤` (`gA`) contains even and odd derivations and
  their sums, as the question's Lie superalgebra of all derivations does.
* The superbracket `sbr P D E` is the bilinear extension of
  `[D, E] = D E - (-1)^(|D||E|) E D`, i.e. `D E - E₀ D - E₁ (P D P)`.
* `∂/∂ε_i` is the left derivative (`∂/∂ε₁ (ε₁ε₂) = ε₂`, `∂/∂ε₂ (ε₁ε₂) = -ε₁`), and
  `θ_i = ε_i ∂/∂x + ∂/∂ε_i` with `ε_i` multiplying from the left.
* `X` preserves the distribution `L = B θ₁ + B θ₂` when `[X, θ_i] ∈ L` for `i = 1, 2`, i.e.
  `[X, θ_i] = a θ₁ + b θ₂` for some `a, b` in `B` (this gives `[X, L] ⊆ L` by the Leibniz rule).
  `𝔤'` (`gB`) is the set of superderivations of `B` with this property.
* Isomorphism of Lie superalgebras: a `ℂ`-linear bijection `𝔤 → 𝔤'` that preserves parity and
  superbrackets. Since `gA`, `gB` are sets of operators, the bijection is given as a `ℂ`-linear
  map `φ` between the ambient operator spaces that restricts to a bijection `gA → gB`
  (`Set.BijOn`; a linear bijection between two linear subspaces always extends to such a map, so
  nothing is lost or gained). Parity preservation is `φ (evenPart D) = evenPart (φ D)` on `gA`;
  bracket preservation includes the assertion that `gA` is closed under the superbracket.
-/

namespace OMA.S_mo_295934

open Polynomial

noncomputable section

/-- `ℂ[x, ε]`: the pair `(f₀, f₁)` stands for `f₀ + f₁ ε`. -/
abbrev A : Type := ℂ[X] × ℂ[X]

/-- `ℂ[x, ε₁, ε₂]`: `(f₀, f₁, f₂, f₁₂)` stands for `f₀ + f₁ ε₁ + f₂ ε₂ + f₁₂ ε₁ε₂`. -/
abbrev B : Type := ℂ[X] × ℂ[X] × ℂ[X] × ℂ[X]

/-- The product of `ℂ[x, ε]` (`ε² = 0`). -/
def mulA (f g : A) : A := (f.1 * g.1, f.1 * g.2 + f.2 * g.1)

/-- The product of `ℂ[x, ε₁, ε₂]` (`ε₁² = ε₂² = 0`, `ε₂ε₁ = -ε₁ε₂`). -/
def mulB (f g : B) : B :=
  (f.1 * g.1,
   f.1 * g.2.1 + f.2.1 * g.1,
   f.1 * g.2.2.1 + f.2.2.1 * g.1,
   f.1 * g.2.2.2 + f.2.2.2 * g.1 + f.2.1 * g.2.2.1 - f.2.2.1 * g.2.1)

/-- Parity involution of `A`: `f₀ + f₁ ε ↦ f₀ - f₁ ε`. -/
def parA : A →ₗ[ℂ] A :=
  (LinearMap.fst ℂ ℂ[X] ℂ[X]).prod (-LinearMap.snd ℂ ℂ[X] ℂ[X])

/-- Coefficient of `1` in an element of `B`. -/
def c0 : B →ₗ[ℂ] ℂ[X] := LinearMap.fst ℂ ℂ[X] (ℂ[X] × ℂ[X] × ℂ[X])

/-- Coefficient of `ε₁`. -/
def c1 : B →ₗ[ℂ] ℂ[X] :=
  LinearMap.fst ℂ ℂ[X] (ℂ[X] × ℂ[X]) ∘ₗ LinearMap.snd ℂ ℂ[X] (ℂ[X] × ℂ[X] × ℂ[X])

/-- Coefficient of `ε₂`. -/
def c2 : B →ₗ[ℂ] ℂ[X] :=
  LinearMap.fst ℂ ℂ[X] ℂ[X] ∘ₗ LinearMap.snd ℂ ℂ[X] (ℂ[X] × ℂ[X]) ∘ₗ
    LinearMap.snd ℂ ℂ[X] (ℂ[X] × ℂ[X] × ℂ[X])

/-- Coefficient of `ε₁ε₂`. -/
def c12 : B →ₗ[ℂ] ℂ[X] :=
  LinearMap.snd ℂ ℂ[X] ℂ[X] ∘ₗ LinearMap.snd ℂ ℂ[X] (ℂ[X] × ℂ[X]) ∘ₗ
    LinearMap.snd ℂ ℂ[X] (ℂ[X] × ℂ[X] × ℂ[X])

/-- The `ℂ`-linear derivative `d/dx` of `ℂ[x]`. -/
def der : ℂ[X] →ₗ[ℂ] ℂ[X] := Polynomial.derivative

/-- Parity involution of `B`: `(f₀, f₁, f₂, f₁₂) ↦ (f₀, -f₁, -f₂, f₁₂)`. -/
def parB : B →ₗ[ℂ] B := c0.prod ((-c1).prod ((-c2).prod c12))

/-- `∂/∂x` on `B`, coefficientwise. -/
def dX : B →ₗ[ℂ] B :=
  (der ∘ₗ c0).prod ((der ∘ₗ c1).prod ((der ∘ₗ c2).prod (der ∘ₗ c12)))

/-- `∂/∂ε₁` on `B`: `(f₀, f₁, f₂, f₁₂) ↦ (f₁, 0, f₁₂, 0)`. -/
def dE1 : B →ₗ[ℂ] B := c1.prod ((0 : B →ₗ[ℂ] ℂ[X]).prod (c12.prod 0))

/-- `∂/∂ε₂` on `B`: `(f₀, f₁, f₂, f₁₂) ↦ (f₂, -f₁₂, 0, 0)`. -/
def dE2 : B →ₗ[ℂ] B := c2.prod ((-c12).prod ((0 : B →ₗ[ℂ] ℂ[X]).prod 0))

/-- Left multiplication by `a` on `B`, as a `ℂ`-linear map. -/
def lmulB (a : B) : B →ₗ[ℂ] B where
  toFun f := mulB a f
  map_add' f g := by
    simp only [mulB, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  map_smul' c f := by
    simp only [mulB, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, Prod.mk.injEq,
      smul_eq_C_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `ε₁` as an element of `B`. -/
def eps1 : B := (0, 1, 0, 0)

/-- `ε₂` as an element of `B`. -/
def eps2 : B := (0, 0, 1, 0)

/-- `θ₁ = ε₁ ∂/∂x + ∂/∂ε₁`. -/
def theta1 : B →ₗ[ℂ] B := lmulB eps1 ∘ₗ dX + dE1

/-- `θ₂ = ε₂ ∂/∂x + ∂/∂ε₂`. -/
def theta2 : B →ₗ[ℂ] B := lmulB eps2 ∘ₗ dX + dE2

/-- Parity-preserving component `(D + P D P)/2` of an operator, `P` the parity involution. -/
def evenPart {V : Type} [AddCommGroup V] [Module ℂ V] (P D : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (1 / 2 : ℂ) • (D + P ∘ₗ D ∘ₗ P)

/-- Parity-reversing component `(D - P D P)/2` of an operator. -/
def oddPart {V : Type} [AddCommGroup V] [Module ℂ V] (P D : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (1 / 2 : ℂ) • (D - P ∘ₗ D ∘ₗ P)

/-- Even derivation: preserves parity and `D (a b) = D a * b + a * D b`. -/
def IsEvenDer {V : Type} [AddCommGroup V] [Module ℂ V] (mul : V → V → V) (P D : V →ₗ[ℂ] V) :
    Prop :=
  D ∘ₗ P = P ∘ₗ D ∧ ∀ a b : V, D (mul a b) = mul (D a) b + mul a (D b)

/-- Odd derivation: reverses parity and `D (a b) = D a * b + (-1)^|a| a * D b`. -/
def IsOddDer {V : Type} [AddCommGroup V] [Module ℂ V] (mul : V → V → V) (P D : V →ₗ[ℂ] V) :
    Prop :=
  D ∘ₗ P = -(P ∘ₗ D) ∧ ∀ a b : V, D (mul a b) = mul (D a) b + mul (P a) (D b)

/-- Superderivation (vector field): the even component is an even derivation and the odd
component is an odd derivation. -/
def IsSDer {V : Type} [AddCommGroup V] [Module ℂ V] (mul : V → V → V) (P D : V →ₗ[ℂ] V) :
    Prop :=
  IsEvenDer mul P (evenPart P D) ∧ IsOddDer mul P (oddPart P D)

/-- Superbracket `[D, E] = D E - (-1)^(|D||E|) E D`, extended bilinearly:
`D E - E₀ D - E₁ (P D P)`. -/
def sbr {V : Type} [AddCommGroup V] [Module ℂ V] (P D E : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  D ∘ₗ E - evenPart P E ∘ₗ D - oddPart P E ∘ₗ P ∘ₗ D ∘ₗ P

/-- `𝔤`: all vector fields (superderivations) of `A = ℂ[x, ε]`. -/
def gA : Set (A →ₗ[ℂ] A) := {D | IsSDer mulA parA D}

/-- `𝔤'`: the vector fields of `B = ℂ[x, ε₁, ε₂]` preserving the distribution spanned by
`θ₁, θ₂`. -/
def gB : Set (B →ₗ[ℂ] B) :=
  {X | IsSDer mulB parB X ∧
    (∃ a b : B, sbr parB X theta1 = lmulB a ∘ₗ theta1 + lmulB b ∘ₗ theta2) ∧
    (∃ a b : B, sbr parB X theta2 = lmulB a ∘ₗ theta1 + lmulB b ∘ₗ theta2)}

theorem main : ∃ φ : (A →ₗ[ℂ] A) →ₗ[ℂ] (B →ₗ[ℂ] B),
    Set.BijOn φ gA gB ∧
    (∀ D ∈ gA, φ (evenPart parA D) = evenPart parB (φ D)) ∧
    (∀ D ∈ gA, ∀ E ∈ gA, sbr parA D E ∈ gA ∧ φ (sbr parA D E) = sbr parB (φ D) (φ E)) := by
  sorry

end

end OMA.S_mo_295934
