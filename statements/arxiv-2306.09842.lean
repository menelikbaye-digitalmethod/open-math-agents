import Mathlib

/-!
# Hecke relation for twisted power divisor sums

Source: https://arxiv.org/abs/2306.09842, identity (4) in Section 3.1 (Dan Fretwell and
Jenny Roberts, "Newform Eisenstein congruences of local origin")

For Dirichlet characters ψ, φ and a weight k, the generalised power divisor sum is
σ(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^(k-1); these are the Fourier coefficients of the Eisenstein
series E_k^{ψ,φ}. Identity (4) of the paper says that for a prime p and n ≥ 1,

  σ(np) + χ(p) p^(k-1) σ(n/p) = (ψ(p) + φ(p) p^(k-1)) σ(n),   χ = ψφ,

where σ(n/p) is read as 0 when p does not divide n (the usual Hecke convention of the paper).
It is the computation showing that the Eisenstein series is a Hecke eigenform at p.

Modelling notes. The identity only uses that ψ and φ are completely multiplicative on the
positive integers, so they are taken to be monoid homomorphisms ℕ →* R into an arbitrary
commutative ring R. A Dirichlet character of any modulus, extended by zero to all of ℕ, is such
a homomorphism into ℂ, so this contains the identity of the paper (for every prime p, also those
dividing the level). The exponent k - 1 uses truncated subtraction on ℕ; the paper has k > 2.
This is a lemma proved in the paper, not one of its conjectures or open questions.
-/

namespace OMA.S_arxiv_2306_09842

/-- The generalised power divisor sum σ_{k-1}^{ψ,φ}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^(k-1). -/
noncomputable def sigma {R : Type*} [CommRing R] (ψ φ : ℕ →* R) (k n : ℕ) : R :=
  ∑ d ∈ n.divisors, ψ (n / d) * φ d * (d : R) ^ (k - 1)

theorem main : ∀ {R : Type*} [CommRing R] (ψ φ : ℕ →* R) (k n p : ℕ), p.Prime → 0 < n →
    sigma ψ φ k (n * p) +
        ψ p * φ p * (p : R) ^ (k - 1) * (if p ∣ n then sigma ψ φ k (n / p) else 0) =
      (ψ p + φ p * (p : R) ^ (k - 1)) * sigma ψ φ k n := by
  sorry

end OMA.S_arxiv_2306_09842
