import Mathlib

/-!
# OEIS A301554: expansion of Product_{k>=1} ((1 + x^k)/(1 - x^k))^(sigma_0(k))

Source: https://oeis.org/A301554
Credit: @max-otc

Claim: log(a(n)) ~ Pi * sqrt(n*log(n)/2) as n tends to infinity (Kotesovec's conjecture).
Conventions: offset 0. a(n) is the coefficient of x^n in the product. It is computed with
truncated coefficient lists of length n+1 and the factors k = 1..n, since the other factors are
1 modulo x^(n+1). Here (1+x^k)/(1-x^k) = 1 + 2*sum_{j>=1} x^(k*j), and sigma_0(k) is the number of
divisors of k.
-/

namespace OMA.S_oeis_a301554

/-- Truncated product of coefficient lists, keeping indices 0..n. -/
def mulT (n : ℕ) (f g : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun m =>
    ∑ i ∈ Finset.range (m + 1), f.getD i 0 * g.getD (m - i) 0

/-- The constant series 1, truncated to indices 0..n. -/
def oneT (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun m => if m = 0 then 1 else 0

/-- Coefficients of (1+x^k)/(1-x^k), truncated to indices 0..n. -/
def factor (n k : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun m => if m = 0 then 1 else if k ∣ m then 2 else 0

/-- Truncated power f^e. -/
def powT (n : ℕ) (f : List ℕ) (e : ℕ) : List ℕ :=
  (mulT n f)^[e] (oneT n)

/-- Truncated product over k = 1..n of ((1+x^k)/(1-x^k))^(sigma_0 k). -/
def prodT (n : ℕ) : List ℕ :=
  (List.range n).foldl
    (fun acc k => mulT n acc (powT n (factor n (k + 1)) (Nat.divisors (k + 1)).card))
    (oneT n)

/-- A301554: coefficient of x^n in Product_{k>=1} ((1+x^k)/(1-x^k))^sigma_0(k). -/
def a (n : ℕ) : ℕ := (prodT n).getD n 0

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a301554
