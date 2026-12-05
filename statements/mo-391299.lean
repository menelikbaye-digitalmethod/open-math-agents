import Mathlib

/-!
# Cartier operator and logarithmic differentials (MathOverflow 391299)

Source: https://mathoverflow.net/questions/391299

Question: let `k` be an algebraically closed field of characteristic `p`, let `C` be a curve
over `k` and let `ω` be a meromorphic differential form on `C`. If `ω` gets mapped to itself by
the Cartier operator, does it follow that `ω` is of the form `df / f` for some meromorphic
function `f` on `C`?

`main` is the affirmative claim.

Conventions and reading choices.
* `p` is a prime number and `k` is an algebraically closed field with `CharP k p`.
* A curve is read as an integral curve, and it enters only through its field `K` of meromorphic
  (rational) functions: a finitely generated field extension of `k`
  (`Algebra.EssFiniteType k K`) of transcendence degree one (`Algebra.trdeg k K = 1`). Every such
  field is the function field of an integral curve over `k`, and conversely.
* A meromorphic differential form on the curve is an element of the module of Kaehler
  differentials `Ω[K⁄k]` of the function field, and `df` is `KaehlerDifferential.D k K f`.
* The Cartier operator on meromorphic differentials is not in Mathlib. It is the unique additive
  map `𝒞 : Ω[K⁄k] → Ω[K⁄k]` with `𝒞 (f ^ p • ω) = f • 𝒞 ω`, `𝒞 (df) = 0` and
  `𝒞 (f ^ (p - 1) • df) = df` for all `f` in `K` and all `ω` (it exists and these three
  properties determine it, because `K` has a separating element `x`, `Ω[K⁄k] = K dx` and
  `1, x, ..., x ^ (p - 1)` is a basis of `K` over `K ^ p`). This characterisation is the
  predicate `IsCartierOperator`, and `main` quantifies over every map satisfying it.
* `ω` is of the form `df / f` means: there is `f` in `K` with `f ≠ 0` and `ω = f⁻¹ • df`.
-/

namespace OMA.S_mo_391299

open KaehlerDifferential

/-- The defining properties of the Cartier operator on the meromorphic differentials `Ω[K⁄k]` of a
field `K` of characteristic `p` over `k`: it is additive (bundled in `→+`), `p⁻¹`-linear
(`𝒞 (f ^ p • ω) = f • 𝒞 ω`), kills exact forms (`𝒞 (df) = 0`), and satisfies
`𝒞 (f ^ (p - 1) • df) = df`. -/
def IsCartierOperator (p : ℕ) (k K : Type*) [Field k] [Field K] [Algebra k K]
    (𝒞 : Ω[K⁄k] →+ Ω[K⁄k]) : Prop :=
  (∀ (f : K) (ω : Ω[K⁄k]), 𝒞 (f ^ p • ω) = f • 𝒞 ω) ∧
  (∀ f : K, 𝒞 (D k K f) = 0) ∧
  (∀ f : K, 𝒞 (f ^ (p - 1) • D k K f) = D k K f)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [IsAlgClosed k] [CharP k p]
    (K : Type*) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
    Algebra.trdeg k K = 1 →
    ∀ 𝒞 : Ω[K⁄k] →+ Ω[K⁄k], IsCartierOperator p k K 𝒞 →
    ∀ ω : Ω[K⁄k], 𝒞 ω = ω → ∃ f : K, f ≠ 0 ∧ ω = f⁻¹ • D k K f := by
  sorry

end OMA.S_mo_391299
