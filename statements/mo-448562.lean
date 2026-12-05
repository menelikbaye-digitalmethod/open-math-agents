import Mathlib

/-!
# MathOverflow 448562: $f(x)\equiv 0\pmod p$ has a solution if and only if the Artin symbol $\sigma_p$ fix some root of $f$?

Source: https://mathoverflow.net/questions/448562
Credit: @YevhenDiachenko0

The post: `f ∈ ℤ[X]` is monic irreducible of degree `> 1`, `K` is its splitting field over `ℚ`,
`p` is a rational prime unramified in `K`, and `σ_p` is the conjugacy class of the Frobenius
automorphisms attached to the primes of `K` above `p`. Is it true that `f(x) ≡ 0 (mod p)` has a
solution if and only if `σ_p` fixes some root of `f`? We state this equivalence for all such `f`
and `p`.

Conventions. `K` is Mathlib's `SplittingField` of the image of `f` in `ℚ[X]`. `p` is unramified
in `K` when no prime ideal `P` of the ring of integers containing `p` has `p ∈ P ^ 2` (all
ramification indices are `1`). A Frobenius automorphism at such a `P` is a `σ ∈ Gal(K/ℚ)` with
`σ x ≡ x ^ p (mod P)` for every algebraic integer `x`. Since the Frobenius automorphisms above `p`
form a conjugacy class and conjugation permutes the roots, `σ_p` fixes some root is read as: some
Frobenius automorphism above `p` fixes some root of `f` in `K`.
-/

namespace OMA.S_mo_448562

open Polynomial NumberField

/-- The splitting field of `f` over `ℚ`. -/
abbrev SF (f : ℤ[X]) : Type := (f.map (Int.castRingHom ℚ)).SplittingField

/-- The rational prime `p` is unramified in `K`: no prime ideal `P` of the ring of integers lying
above `p` satisfies `P ^ 2 ∣ p`. -/
def Unramified (K : Type) [Field K] (p : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → (p : 𝓞 K) ∉ P ^ 2

/-- `σ` is a Frobenius automorphism at the prime ideal `P` above `p`:
`σ x ≡ x ^ p (mod P)` for every algebraic integer `x` of `K`. -/
def IsFrob (K : Type) [Field K] [Algebra ℚ K] (p : ℕ) (P : Ideal (𝓞 K)) (σ : K ≃ₐ[ℚ] K) : Prop :=
  P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧ ∀ x : 𝓞 K, ∃ y : 𝓞 K, (y : K) = σ (x : K) ∧ y - x ^ p ∈ P

theorem main :
    ∀ f : ℤ[X], f.Monic → Irreducible f → 1 < f.natDegree →
      ∀ p : ℕ, p.Prime → Unramified (SF f) p →
        ((∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval x = 0) ↔
          ∃ (P : Ideal (𝓞 (SF f))) (σ : SF f ≃ₐ[ℚ] SF f),
            IsFrob (SF f) p P σ ∧ ∃ β : SF f, aeval β f = 0 ∧ σ β = β) := by
  sorry

end OMA.S_mo_448562
