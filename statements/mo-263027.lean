import Mathlib

/-!
# Length 4 modules over `ℂ[x, y]` supported at the origin: is the list of ten types complete?

Source: https://mathoverflow.net/questions/263027

The asker classifies the modules of length `4` over `A = ℂ[x, y]` supported at the origin,
with `𝔪 = (x, y)` and `k = A/𝔪`, and lists ten modules:
`A/(x, y^4)`, `A/(x^2, y^2)`, `A/(x^3, xy, y^2)`, `k^4`, `k ⊕ A/(x, y^3)`, `k ⊕ A/𝔪^2`,
`k ⊕ Hom_k(A/𝔪^2, k)`, `k^2 ⊕ A/(x, y^2)`, `A/(x, y^2) ⊕ A/(x, y^2)`, `Hom_k(A/(x^3, xy, y^2), k)`.
The question: are these all the isomorphism types, or is any other module hiding?

`main` is the affirmative claim of that question (the first, precise part; the second part of
the post, a request for references in arbitrary length, is not a mathematical claim): every
`A`-module of length `4` supported at the origin is of one of the ten listed types.

Conventions and reading choices.
* `A = MvPolynomial (Fin 2) ℂ`, `x = X 0`, `y = X 1`, `𝔪 = maxIdeal = (x, y)`, `k = A ⧸ 𝔪`.
* Length is `Module.length A M = 4` (in `ℕ∞`). Supported at the origin means that every point
  of `Module.support A M` is the prime `𝔪` (the support is nonempty since the length is not `0`).
* Direct sums are binary products `×`; `k^4` is `k × k × k × k`, `k^2` is `k × k`.
* `Hom_k(A/I, k)` is `KDual I`: the `ℂ`-linear maps `A ⧸ I → ℂ` (the residue field `k` is `ℂ`),
  with the usual `A`-module structure `(a • f) b = f (a b)`.
* Type of a module. The post says isomorphism types up to `A`-linear isomorphism, but its list
  is visibly written up to a change of the coordinates `x, y` (for instance `A/(x, y^4)` stands
  for all curvilinear schemes, and `A/(y, x^4)`, which has a different annihilator, is not
  listed separately). To avoid a claim that fails for that cheap reason, two modules are taken
  to have the same type when they are isomorphic after twisting by a `ℂ`-algebra automorphism
  `σ` of `A` (`IsoUpToCoord`): an additive bijection `f` with `f (a • m) = σ a • f m`. With
  `σ = id` this is exactly an `A`-linear isomorphism, so `main` is implied by the literal
  reading (every module is `A`-linearly isomorphic to a listed one), and a refutation of `main`
  refutes the literal reading as well.
-/

namespace OMA.S_mo_263027

open MvPolynomial

/-- The ring `A = ℂ[x, y]`. -/
abbrev A : Type := MvPolynomial (Fin 2) ℂ

/-- The coordinate `x`. -/
noncomputable abbrev x : A := X 0

/-- The coordinate `y`. -/
noncomputable abbrev y : A := X 1

/-- The maximal ideal `𝔪 = (x, y)` of the origin. -/
noncomputable abbrev maxIdeal : Ideal A := Ideal.span {x, y}

/-- The residue field `k = A/𝔪` as an `A`-module. -/
abbrev k : Type := A ⧸ maxIdeal

/-- `Hom_k(A/I, k)`: the `ℂ`-linear functionals on `A ⧸ I`. -/
def KDual (I : Ideal A) : Type := (A ⧸ I) →ₗ[ℂ] ℂ

noncomputable instance (I : Ideal A) : AddCommGroup (KDual I) :=
  inferInstanceAs (AddCommGroup ((A ⧸ I) →ₗ[ℂ] ℂ))

/-- The functional underlying an element of `KDual I`. -/
def KDual.fn {I : Ideal A} (f : KDual I) : (A ⧸ I) →ₗ[ℂ] ℂ := f

/-- The `A`-module structure on `Hom_k(A/I, k)`: `(a • f) b = f (a b)`. -/
noncomputable instance (I : Ideal A) : Module A (KDual I) where
  smul a f := LinearMap.comp f.fn (LinearMap.mulLeft ℂ (Ideal.Quotient.mk I a))
  one_smul f := LinearMap.ext fun b =>
    show f.fn (Ideal.Quotient.mk I 1 * b) = f.fn b from congrArg _ (by rw [map_one, one_mul])
  mul_smul a c f := LinearMap.ext fun b =>
    show f.fn (Ideal.Quotient.mk I (a * c) * b) =
      f.fn (Ideal.Quotient.mk I c * (Ideal.Quotient.mk I a * b)) from
      congrArg _ (by rw [map_mul]; ring)
  smul_zero a := LinearMap.ext fun b => rfl
  smul_add a f g := LinearMap.ext fun b => rfl
  add_smul a c f := LinearMap.ext fun b =>
    show f.fn (Ideal.Quotient.mk I (a + c) * b) =
      f.fn (Ideal.Quotient.mk I a * b) + f.fn (Ideal.Quotient.mk I c * b) by
      rw [map_add, add_mul, map_add]
  zero_smul f := LinearMap.ext fun b =>
    show f.fn (Ideal.Quotient.mk I 0 * b) = 0 by rw [map_zero, zero_mul, map_zero]

/-- `M` and `N` have the same type: they are isomorphic after a change of coordinates, that is
after twisting by a `ℂ`-algebra automorphism `σ` of `A`. For `σ = id` this is an `A`-linear
isomorphism. -/
def IsoUpToCoord (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    Prop :=
  ∃ σ : A ≃ₐ[ℂ] A, ∃ f : M ≃+ N, ∀ (a : A) (m : M), f (a • m) = σ a • f m

theorem main : ∀ (M : Type) [AddCommGroup M] [Module A M],
    Module.length A M = 4 → (∀ p ∈ Module.support A M, p.asIdeal = maxIdeal) →
    IsoUpToCoord M (A ⧸ Ideal.span {x, y ^ 4}) ∨
    IsoUpToCoord M (A ⧸ Ideal.span {x ^ 2, y ^ 2}) ∨
    IsoUpToCoord M (A ⧸ Ideal.span {x ^ 3, x * y, y ^ 2}) ∨
    IsoUpToCoord M (k × k × k × k) ∨
    IsoUpToCoord M (k × A ⧸ Ideal.span {x, y ^ 3}) ∨
    IsoUpToCoord M (k × A ⧸ maxIdeal ^ 2) ∨
    IsoUpToCoord M (k × KDual (maxIdeal ^ 2)) ∨
    IsoUpToCoord M ((k × k) × A ⧸ Ideal.span {x, y ^ 2}) ∨
    IsoUpToCoord M ((A ⧸ Ideal.span {x, y ^ 2}) × A ⧸ Ideal.span {x, y ^ 2}) ∨
    IsoUpToCoord M (KDual (Ideal.span {x ^ 3, x * y, y ^ 2})) := by
  sorry

end OMA.S_mo_263027
