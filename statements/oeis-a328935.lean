import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A328935: Imprimitive Carmichael numbers

Source: https://oeis.org/A328935
Credit: @scipher888

Conjecture (Granville and Pomerance): Most Carmichael numbers are primitive
(`g(m) ≤ sqrt(λ(m))`), and most 3-Carmichael numbers (A087788) are imprimitive
(`g(m) > sqrt(λ(m))`), where `g(m) = gcd_{p | m} (p - 1)` and `λ(m)` is the
Carmichael lambda function (`lcm_{p | m} (p - 1)` for squarefree `m`).
-/

namespace OMA.S_oeis_a328935

/-- `m` is a Carmichael number (by Korselt's criterion: composite, squarefree, and
`p - 1 ∣ m - 1` for every prime factor `p` of `m`). -/
def IsCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, p - 1 ∣ m - 1

/-- `m` is a 3-Carmichael number (OEIS A087788): a Carmichael number with 3 prime factors. -/
def IsThreeCarmichael (m : ℕ) : Prop :=
  IsCarmichael m ∧ m.primeFactors.card = 3

/-- `g(m) = gcd(p_1 - 1, ..., p_k - 1)` over the prime factors of `m`. -/
def gVal (m : ℕ) : ℕ :=
  m.primeFactors.gcd (fun p => p - 1)

/-- For squarefree `m`, Carmichael's `λ(m) = lcm(p_1 - 1, ..., p_k - 1)`. -/
def lambdaVal (m : ℕ) : ℕ :=
  m.primeFactors.lcm (fun p => p - 1)

/-- A Carmichael number `m` is primitive if `g(m) ≤ sqrt(λ(m))`, i.e., `g(m)^2 ≤ λ(m)`. -/
def IsPrimitive (m : ℕ) : Prop :=
  (gVal m) ^ 2 ≤ lambdaVal m

/-- A Carmichael number `m` is imprimitive (OEIS A328935) if `g(m) > sqrt(λ(m))`,
i.e., `λ(m) < g(m)^2`. -/
def IsImprimitive (m : ℕ) : Prop :=
  lambdaVal m < (gVal m) ^ 2

open Classical in
theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun m => IsCarmichael m ∧ IsPrimitive m)).card : ℝ) /
        (((Finset.Icc 1 N).filter IsCarmichael).card : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun m => IsThreeCarmichael m ∧ IsImprimitive m)).card : ℝ) /
        (((Finset.Icc 1 N).filter IsThreeCarmichael).card : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a328935
