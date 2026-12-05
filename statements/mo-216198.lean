import Mathlib

/-!
# Counting prime divisors in a residue class modulo a power of two

Source: https://mathoverflow.net/questions/216198
Credit: @romechenko

Integers are sampled uniformly from `1` through `X`, and prime factors
are counted without multiplicity. For powers `2^k` with `k ≥ 2`, the
transition for a cutoff expressed in terms of `ω(n)` is Gaussian.
The zero-cutoff case in the title has a separate asymptotic.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_216198

def primeCount (n : ℕ) : ℕ := n.primeFactors.card

def classCount (n k t : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p % (2 ^ k) = 2 * t + 1).card

noncomputable def density (X : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ((Finset.Icc 1 X).filter P).card / (X : ℝ)

noncomputable def gaussianCDF (u : ℝ) : ℝ :=
  ∫ y in Set.Iic u, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)

noncomputable def zeroCutoffConstant : ℝ :=
  Real.sqrt (8 * ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then
    (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1) / Real.pi

theorem main :
    (∀ (k t : ℕ), 2 ≤ k → t < 2 ^ (k - 1) →
      ∀ (r : ℕ → ℕ) (u : ℝ),
        let p : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
        Tendsto (fun m : ℕ =>
          ((r m : ℝ) - p * (m : ℝ)) / Real.sqrt (p * (1 - p) * (m : ℝ)))
          atTop (𝓝 u) →
        Tendsto (fun X : ℕ =>
          density X fun n => classCount n k t ≤ r (primeCount n))
          atTop (𝓝 (gaussianCDF u))) ∧
    (∀ (k t : ℕ), 2 ≤ k → t < 2 ^ (k - 1) →
      ∀ β : ℝ, 0 < β →
        Tendsto (fun X : ℕ =>
          density X fun n =>
            (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β)
          atTop (𝓝 (if β < 1 then 0 else 1))) ∧
    (∀ n : ℕ, classCount n 1 0 =
      primeCount n - (if 2 ∈ n.primeFactors then 1 else 0)) ∧
    Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X))
      atTop (𝓝 zeroCutoffConstant) := by
  sorry

end OMA.S_mo_216198
