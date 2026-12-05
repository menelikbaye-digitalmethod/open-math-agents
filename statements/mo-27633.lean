import Mathlib

/-!
# Roots of unity in completions of a Galois extension

Source: https://mathoverflow.net/questions/27633

Credit: @max-otc

Claim: for a number field k and non-archimedean primes v, w of k with distinct residue characteristics, there is a finite Galois extension K/k with primes v', w' of K over v, w such that μ(K) = μ(K_{v'}) = μ(K_{w'}).
Conventions: primes are nonzero primes of the ring of integers (HeightOneSpectrum). Residue characteristics are distinct when no rational primes p, q with p ∈ v, q ∈ w are equal. μ(K) ⊆ μ(K_{v'}) is automatic, so the condition is that every root of unity in the completion lies in the image of K.
-/

namespace OMA.S_mo_27633

open IsDedekindDomain NumberField

/-- Every root of unity in the completion of `K` at `v` comes from `K`. -/
def RootsFromField (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ x : v.adicCompletion K, (∃ n : ℕ, 0 < n ∧ x ^ n = 1) →
    x ∈ Set.range (algebraMap K (v.adicCompletion K))

theorem main : ∀ (k : Type) [Field k] [NumberField k]
    (v w : HeightOneSpectrum (𝓞 k)),
    (∀ p q : ℕ, p.Prime → q.Prime → ((p : ℕ) : 𝓞 k) ∈ v.asIdeal →
      ((q : ℕ) : 𝓞 k) ∈ w.asIdeal → p ≠ q) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K)
      (_ : FiniteDimensional k K) (_ : IsGalois k K)
      (v' w' : HeightOneSpectrum (𝓞 K)),
      v'.asIdeal.comap (algebraMap (𝓞 k) (𝓞 K)) = v.asIdeal ∧
      w'.asIdeal.comap (algebraMap (𝓞 k) (𝓞 K)) = w.asIdeal ∧
      RootsFromField K v' ∧ RootsFromField K w' := by
  sorry

end OMA.S_mo_27633
