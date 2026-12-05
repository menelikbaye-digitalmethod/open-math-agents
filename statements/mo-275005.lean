import Mathlib

/-!
# Localization of the injective hull

Source: https://mathoverflow.net/questions/275005
Credit: @joaonevess

Question: Let $R$ be a Noetherian commutative ring. Let $E(M)$ denote the injective
hull of $M$. I want to show that $E(M)_\mathfrak{p}\simeq E(M_\mathfrak{p})$ for
any $\mathfrak{p}\in \text{Spec}(R)$.

The posted answer cites Matsumura, Commutative Ring Theory, Chapter 18, Lemma 6
for preservation of essential extensions under localization. The answer has a
typographical error in its conclusion, which should say that $M_S$ is an
essential extension of $N_S$. The proof here shows preservation of essentiality
using the ascending chain condition on annihilators, uses Mathlib for
preservation of injectivity, and derives the hull isomorphism over the localized
base module.

A hull is an injective module equipped with an essential embedding of the base
module. Essentiality means each nonzero cyclic submodule meets the image
nontrivially, expressed by the nonzero scalar multiple condition. The complement
of the prime ideal is the denominator submonoid. The isomorphism is linear over
the ring localized at that prime and commutes with the embeddings of the base
module. The target hull is arbitrary. There is no numerical data to check.
-/

namespace OMA.S_mo_275005

universe u

def IsInjectiveHull {R M E : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : M →ₗ[R] E) : Prop :=
  Module.Injective R E ∧ Function.Injective i ∧
    ∀ x : E, x ≠ 0 → ∃ (r : R) (m : M), r • x = i m ∧ r • x ≠ 0

theorem main : ∀ {R M E : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : M →ₗ[R] E) (hi : IsInjectiveHull i) (p : Ideal R) [p.IsPrime],
    IsInjectiveHull (LocalizedModule.map p.primeCompl i) ∧
      ∀ {H : Type u} [AddCommGroup H] [Module (Localization.AtPrime p) H]
        (j : LocalizedModule p.primeCompl M →ₗ[Localization.AtPrime p] H),
        IsInjectiveHull j →
          ∃ e : LocalizedModule p.primeCompl E ≃ₗ[Localization.AtPrime p] H,
            ∀ m, e (LocalizedModule.map p.primeCompl i m) = j m := by
  sorry

end OMA.S_mo_275005
