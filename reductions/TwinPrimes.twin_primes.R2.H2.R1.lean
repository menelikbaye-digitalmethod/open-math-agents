import OMAReductions.R_TwinPrimes_twin_primes_R2

-- Credit: @Oceanswave

/-!
# Twin Primes Chen-Reversal Triple-Prime Leftover: Mod-6 Wheel and Explicit Prime-Triple Form

`TwinPrimes.twin_primes.R2.H2` asks for the eventual upper bound
`∑ p ∈ S3, (log p / p) * (1 / 2) ≤ (1 / 4) * log (log X)`
on the set `S3` of primes `p ∈ [32, X]` whose shifted integer `p + 2` has `Ω(p + 2) = 3`,
all prime factors `q` satisfying `p < q ^ 10`, and exactly one prime factor (with multiplicity)
satisfying `q ^ 5 ≤ p ^ 2`.

This reduction completely eliminates `Nat.primeFactorsList`, `List.filter`, `decide`, the `1 / 2`
rescaling, and all primes `p < 59049 = 3 ^ 10`:
1. The finite prefix `32 ≤ p ≤ 59048` contributes a bounded constant `M`, which is absorbed by
   any strict constant `c < 1 / 2` since `log (log X) → ∞`.
2. For every `p ∈ S3` with `p ≥ 59049 = 3 ^ 10`, the roughness condition `p < q ^ 10` forbids
   `3 ∣ p + 2`, forcing `p % 6 = 5` and an explicit ordered prime triple `p + 2 = q₁ * q₂ * q₃`
   with `5 ≤ q₁ < q₂ ≤ q₃`, `p < q₁ ^ 10`, `q₁ ^ 5 ≤ p ^ 2`, and `p ^ 2 < q₂ ^ 5`.

* `H1`: Bridge proving that any eventual upper bound with constant `c < 1 / 2` on the explicit
  mod-6 ordered prime-triple sum over `[59049, X]` implies `TwinPrimes.twin_primes.R2.H2`.
* `H2`: Explicit mod-6 ordered prime-triple upper bound with constant `c < 1 / 2` over `[59049, X]`.
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1

/-- Bridge: prefix absorption for `p < 59049`, mod-6 congruence `p % 6 = 5`, and equivalence to
ordered prime triples `p + 2 = q₁ * q₂ * q₃` (`5 ≤ q₁ < q₂ ≤ q₃`, `p < q₁ ^ 10`,
`q₁ ^ 5 ≤ p ^ 2 < q₂ ^ 5`). -/
def H1 : Prop :=
  ∀ c : ℝ, c < 1 / 2 →
    (∀ᶠ X : ℕ in Filter.atTop,
      let T : Finset ℕ := (Finset.Icc 59049 X).filter (fun p =>
        p.Prime ∧ p % 6 = 5 ∧
        ∃ q₁ ∈ Finset.Icc 5 (p + 2), ∃ q₂ ∈ Finset.Icc (q₁ + 1) (p + 2),
          ∃ q₃ ∈ Finset.Icc q₂ (p + 2),
            q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
            p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5)
      (∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ)) ≤ c * Real.log (Real.log (X : ℝ))) →
    ∀ᶠ X : ℕ in Filter.atTop,
      let S3 : Finset ℕ := (Finset.Icc 32 X).filter (fun p =>
        p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
        (p + 2).primeFactorsList.length = 3 ∧
        ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1)
      (∑ p ∈ S3, (Real.log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)) ≤
        (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ))

/-- Explicit mod-6 ordered prime-triple logarithmic sum bound for `p ≥ 59049`: there exists
`c < 1 / 2` such that eventually `∑_{p ∈ T(X)} log p / p ≤ c * log (log X)`. -/
def H2 : Prop :=
  ∃ c : ℝ, c < 1 / 2 ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      let T : Finset ℕ := (Finset.Icc 59049 X).filter (fun p =>
        p.Prime ∧ p % 6 = 5 ∧
        ∃ q₁ ∈ Finset.Icc 5 (p + 2), ∃ q₂ ∈ Finset.Icc (q₁ + 1) (p + 2),
          ∃ q₃ ∈ Finset.Icc q₂ (p + 2),
            q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
            p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5)
      (∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ)) ≤ c * Real.log (Real.log (X : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  intro h1 h2
  obtain ⟨c, hc, hT⟩ := h2
  exact h1 c hc hT

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1
