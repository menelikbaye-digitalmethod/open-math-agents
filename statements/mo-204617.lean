import Mathlib

/-!
# Concentration of large prime factors of polynomials

Source: https://mathoverflow.net/questions/204617
Credit: @i-kacba

For a fixed polynomial, the admissible exponents are the positive `δ` for which
some `κ` covers all but `o(B)` positive integers in `[1, B]`. The main question
asks whether every sufficiently small positive `δ` is admissible. The final
question asks for the supremum of the admissible exponents for particular
polynomials and for exponents that work uniformly at a given degree.

We use the prime factors of `|f(n)|` for signed polynomial values. The source's
preliminary finite-cover claim can fail at unit values, for example at `n = 1`
for `f(X) = X² - X + 1`. The theorem states the asymptotic question.
-/

namespace OMA.S_mo_204617

open Filter
open scoped Topology

/-- The largest prime factor, with the source's convention `P(1) = 1`. -/
def largestPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.max.unbotD 1

def positiveIntegersUpTo (B : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ (n : ℝ) ≤ B}

/-- The source's set `Aₖ^δ(B)`. Injectivity ensures the primes are distinct. -/
def A (f : Polynomial ℤ) (δ B : ℝ) (k : ℕ) : Set ℕ :=
  {n | n ∈ positiveIntegersUpTo B ∧
    if k = 1 then
      B ^ (1 + δ) < (largestPrimeFactor (f.eval (n : ℤ)).natAbs : ℝ)
    else
      2 ≤ k ∧ ∃ p : Fin k → ℕ, Function.Injective p ∧
        ∀ i, (p i).Prime ∧ (p i : ℤ) ∣ f.eval (n : ℤ) ∧
          B ^ ((1 + δ) / (k : ℝ)) < (p i : ℝ)}

/-- Positive exponents admitting a fixed `κ` as the real cutoff `B` tends to infinity. -/
def admissibleDeltas (f : Polynomial ℤ) : Set ℝ :=
  {δ | 0 < δ ∧ ∃ κ : ℕ, 1 ≤ κ ∧
    Tendsto
      (fun B : ℝ =>
        ((positiveIntegersUpTo B \ ⋃ k ∈ Set.Icc (1 : ℕ) κ, A f δ B k).ncard : ℝ) / B)
      atTop (𝓝 0)}

theorem main :
    ∀ f : Polynomial ℤ, Irreducible f → 2 ≤ f.natDegree →
      (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, δ ∈ admissibleDeltas f := by
  sorry

end OMA.S_mo_204617
