import Mathlib

/-!
# Smooth integers with a lower bound on the number of distinct prime factors

Source: https://mathoverflow.net/questions/351757
Credit: @romechenko

The finite formula separates the exponent of each permitted prime. In a band
of fixed positive powers of the sample bound, repeated prime factors contribute
only lower-order terms. Replacing the prime-product count by its prime number
theorem integral gives the second formula. See also Loebenberger and Nüsken,
https://arxiv.org/abs/1003.2165, for estimates on coarse-grained integers.
-/

namespace OMA.S_mo_351757

open Filter MeasureTheory

/-- Among 1 through x, count integers with all prime factors in (c,b) and
at least d distinct prime factors. Taking d = 0 gives the marginal count. -/
noncomputable def bandCount (x : ℕ) (b c : ℝ) (d : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n =>
    (∀ p : ℕ, p ∈ n.primeFactors → c < (p : ℝ) ∧ (p : ℝ) < b) ∧ d ≤ n.primeFactors.card).card

/-- Process the permitted primes by choosing an exponent for each. Only a
positive exponent contributes one to the number of distinct prime factors. -/
def exponentCount : List ℕ → ℕ → ℕ → ℕ
  | [], x, d => if 1 ≤ x ∧ d = 0 then 1 else 0
  | p :: ps, x, d =>
      exponentCount ps x d +
        ∑ e ∈ Finset.Icc 1 (Nat.log p x), exponentCount ps (x / p ^ e) (d - 1)

/-- Coefficient for products of r+1 primes. The variable for the final prime
is fixed by the condition that the logarithmic exponents sum to one. -/
noncomputable def bandCoefficient (a b : ℝ) (r : ℕ) : ℝ :=
  (∫ u : Fin r → ℝ,
    let last := 1 - ∑ i, u i
    if (∀ i, a < u i ∧ u i < b) ∧ a < last ∧ last < b then
      (last * ∏ i, u i)⁻¹
    else 0) / ((r + 1).factorial : ℝ)

/-- An exact formula for arbitrary endpoints and an asymptotic for endpoints
that grow as fixed powers of x. Divide the finite count by x to obtain the
probability for a uniformly sampled integer from 1 through x. -/
theorem main :
    (∀ (x : ℕ) (b c : ℝ) (d : ℕ),
      let allowed := ((Finset.Icc 2 x).filter fun (p : ℕ) =>
        p.Prime ∧ c < (p : ℝ) ∧ (p : ℝ) < b).sort (· ≤ ·)
      bandCount x b c d = exponentCount allowed x d) ∧
    (∀ (a b : ℝ), 0 < a → a < b → b < 1 → ∀ d : ℕ,
      Tendsto
        (fun x : ℕ =>
          (bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d : ℝ) * Real.log x / (x : ℝ))
        atTop
        (nhds (∑ r ∈ Finset.range ⌊1 / a⌋₊,
          if d ≤ r + 1 then bandCoefficient a b r else 0))) := by
  sorry

end OMA.S_mo_351757
