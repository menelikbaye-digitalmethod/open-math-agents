import Mathlib

/-!
# OEIS A379153: binary weights of the Apéry numbers

Source: https://oeis.org/A379153
Credit: @max-otc

Claim: a(n) is the number of 1s in the binary expansion of the Apéry number A005259(n), n ≥ 0.
Conjecture (Knopfmacher and Luca, 2012): the limit as m → ∞ of (1/m^2) * Sum_{k=1..m} a(k)
equals log(sqrt 2 + 1)/log 2 = 1.2715533...
Conventions: offset 0; the sum runs over k = 1..m; the limit is taken in ℝ.
-/

namespace OMA.S_oeis_a379153

/-- Apéry numbers A005259: sum_{k=0..n} (C(n,k) * C(n+k,k))^2. -/
def apery (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k * (n + k).choose k) ^ 2

/-- A379153: the binary digit sum (number of 1s in binary) of the n-th Apéry number. -/
def a (n : ℕ) : ℕ := (Nat.digits 2 (apery n)).sum

theorem main :
    Filter.Tendsto
      (fun m : ℕ => (1 / (m : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 m, (a k : ℝ))
      Filter.atTop
      (nhds (Real.log (Real.sqrt 2 + 1) / Real.log 2)) := by
  sorry

end OMA.S_oeis_a379153
