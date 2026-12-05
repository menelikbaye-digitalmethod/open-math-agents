import Mathlib

/-!
# Simple Ore extensions

Source: https://mathoverflow.net/questions/68233 (Johan Öinert, 2011-06-19; CC BY-SA).
Credit: @Toolbloxindex

The question is “If $R[x;\sigma,\delta]$ is a simple ring, is $\sigma$ necessarily an injective map?” It asks whether simplicity forces injectivity for every Ore extension of an associative unital ring, with an arbitrary ring endomorphism and its associated twisted derivation.

Conventions: Mathlib’s `Ring` allows noncommutative associative unital rings. The endomorphism and coefficient map are unital `RingHom`s, and the derivation is an `AddMonoidHom` with the left `σ`-twisted Leibniz rule. A candidate extension is an ambient ring with a coefficient map and an element `x` satisfying the Ore relation. Exponents run over `ℕ`, with the constant term at zero. Using `Finsupp` for the finitely supported coefficients, bijectivity of the sum of left coefficients times powers of `x` expresses existence and uniqueness of normal forms. Simplicity is Mathlib’s `IsSimpleRing`, using the simple order of two-sided ideals. Injectivity is `Function.Injective`.

Not stated here: The request for a counterexample, the commuting case, the kernel-stability observations, the reduced abelian case, and the examples of nonsimple extensions.
-/

namespace OMA.S_mo_68233

universe u v

/-- An Ore extension with left coefficients, specified by the twisted Leibniz rule,
the Ore relation, and unique finite expansions in powers of the generator. -/
def IsOreExtension {R : Type u} {A : Type v} [Ring R] [Ring A]
    (σ : R →+* R) (δ : R →+ R) (ι : R →+* A) (x : A) : Prop :=
  (∀ r s : R, δ (r * s) = σ r * δ s + δ r * s) ∧
  (∀ r : R, x * ι r = ι (σ r) * x + ι (δ r)) ∧
  Function.Bijective (fun f : ℕ →₀ R => f.sum (fun n r => ι r * x ^ n))

theorem main :
    ∀ (R : Type u) [Ring R] (σ : R →+* R) (δ : R →+ R)
      (A : Type v) [Ring A] (ι : R →+* A) (x : A),
      (IsOreExtension σ δ ι x → (IsSimpleRing A → Function.Injective σ)) := by
  sorry

end OMA.S_mo_68233
