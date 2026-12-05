import Mathlib

/-!
# Totally ramified extensions of p-adic fields

Source: https://mathoverflow.net/questions/374116
Credit: @A. Maarefparvar

The question asks: for a prime `p` and a prime `q ≠ p`, does there exist a totally
ramified Galois extension `K / ℚ_p` with Galois group isomorphic to
`(ℤ / qℤ) × (ℤ / qℤ)`?

Answer: No. Because `q ≠ p`, any such extension is tamely ramified, so its inertia
group (which equals the full Galois group under total ramification) embeds into the
cyclic multiplicative group `(ℤ / pℤ)ˣ` of the residue field; hence the Galois group
must be cyclic, contradicting `ZMod q × ZMod q` not being cyclic.

What is stated: for primes `p` and `q` with `q ≠ p`, there is no finite Galois
extension `K / ℚ_[p]` (with `K : Type`) that is totally ramified—meaning there
exists a uniformizer `π : K` whose unique extended `p`-adic norm (`spectralNorm`)
satisfies `(spectralNorm ℚ_[p] K π) ^ (Module.finrank ℚ_[p] K) = (p : ℝ)⁻¹`—and
whose Galois group `K ≃ₐ[ℚ_[p]] K` is isomorphic to
`Multiplicative (ZMod q × ZMod q)`.
-/

namespace OMA.S_mo_374116

/-- For distinct primes `p` and `q`, there is no totally ramified finite Galois
extension `K / ℚ_[p]` with Galois group isomorphic to
`Multiplicative (ZMod q × ZMod q)`. -/
theorem main :
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
      q ≠ p →
      ¬ ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ_[p] K)
          (_ : FiniteDimensional ℚ_[p] K) (_ : IsGalois ℚ_[p] K),
          (∃ π : K, (spectralNorm ℚ_[p] K π) ^ (Module.finrank ℚ_[p] K) = (p : ℝ)⁻¹) ∧
          Nonempty ((K ≃ₐ[ℚ_[p]] K) ≃* Multiplicative (ZMod q × ZMod q)) := by
  sorry

end OMA.S_mo_374116
