import Mathlib

/-!
# A249807: a(0) = 1; afterwards a(n) is the smallest positive square that added to all previous terms produces a prime.

Source: https://oeis.org/A249807
Credit: @sobrien032

Definition (Zak Seidov, 2014; offset 0): a(0) = 1. For n ≥ 1, add each
candidate positive square to the sum of the terms at indices 0 through n - 1.
The least square yielding a prime is a(n). This is the running-sum reading
used by the entry's examples and Mathematica program. We use `none` if no
candidate exists or an earlier term is undefined, and `some s` for a term
with value s. The terms start 1, 1, 1, 4, 4, 36, 36.

Hardy and Littlewood's Conjecture F (Acta Mathematica 44, §5.43, p. 48,
doi:10.1007/BF02403921) ranges over integer quadratics A m² + B m + C with
A > 0, gcd(A,B,C) = 1, A+B and C not both even, and nonsquare discriminant
D = B² - 4AC. It asserts infinitely many distinct prime values at positive
integer inputs, and gives an asymptotic for the number of those values
strictly below N. The asymptotic is ε L √N / (√A log N), where ε is 2 for
even A+B and 1 otherwise. The constant L is the product over odd primes,
in increasing cutoff order, of p/(p-1) for p dividing both A and B,
1 for p dividing A but not B, and 1 - (D/p)/(p-1) for p not dividing A.
Here (D/p) is the Legendre symbol. Including the input m = 0 would change
the count by at most one.

The entry's conjecture (Charles R Greathouse IV, 2014):
"a(n) exists for all n under the Hardy-Littlewood Conjecture F."

The entry also says that all terms starting with a(5) are multiples of 36.
-/

namespace OMA.S_oeis_a249807

/-- The distinct prime values attained by the quadratic at positive integer inputs. -/
def quadraticPrimes (A B C : ℤ) : Set ℕ :=
  {p | p.Prime ∧ ∃ m : ℕ, 0 < m ∧ A * (m : ℤ)^2 + B * m + C = (p : ℤ)}

open Classical in
/-- The number of distinct prime values strictly below N. -/
noncomputable def quadraticPrimeCount (A B C : ℤ) (N : ℕ) : ℝ :=
  ((Finset.range N).filter fun p => p ∈ quadraticPrimes A B C).card

/-- The product of the odd-prime factors of Conjecture F through N. -/
noncomputable def singularProduct (A B C : ℤ) (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range (N + 1),
    if hp : p.Prime then
      if 2 < p then
        if (p : ℤ) ∣ A then
          if (p : ℤ) ∣ B then (p : ℝ) / ((p : ℝ) - 1) else 1
        else
          letI : Fact p.Prime := ⟨hp⟩
          1 - (legendreSym p (B^2 - 4 * A * C) : ℝ) / ((p : ℝ) - 1)
      else 1
    else 1

/-- Hardy–Littlewood Conjecture F for primitive quadratics with the stated parity
and discriminant conditions, including the asymptotic for distinct prime values. -/
noncomputable def hardyLittlewoodF : Prop :=
  ∀ A B C : ℤ, 0 < A →
    (Int.gcd (Int.gcd A B : ℤ) C = 1) →
    ¬ (Even (A + B) ∧ Even C) →
    ¬ IsSquare (B^2 - 4 * A * C) →
    (quadraticPrimes A B C).Infinite ∧
      ∃ L : ℝ, Filter.Tendsto (singularProduct A B C) Filter.atTop (nhds L) ∧
        Asymptotics.IsEquivalent Filter.atTop (quadraticPrimeCount A B C)
          (fun N => (if Even (A + B) then 2 else 1) * L * Real.sqrt (N : ℝ) /
            (Real.sqrt (A : ℝ) * Real.log (N : ℝ)))

/-- Positive squares that produce a prime when added to the given sum. -/
def nextSquares (total : ℕ) : Set ℕ :=
  {s | 0 < s ∧ IsSquare s ∧ Nat.Prime (total + s)}

open Classical in
/-- The least eligible square, or `none` if the set of eligible squares is empty. -/
noncomputable def nextTerm (total : ℕ) : Option ℕ :=
  if h : (nextSquares total).Nonempty then some (Nat.find h) else none

/-- At index n, the pair consists of the sum through n and the term at n. -/
noncomputable def state : ℕ → Option (ℕ × ℕ)
  | 0 => some (1, 1)
  | n + 1 => (state n).bind fun (total, _) =>
      (nextTerm total).map fun s => (total + s, s)

/-- The term at index n, when defined. -/
noncomputable def a (n : ℕ) : Option ℕ := (state n).map Prod.snd

/-- Under Conjecture F every index has a term. -/
theorem main : hardyLittlewoodF → ∀ n : ℕ, ∃ s : ℕ, a n = some s := by
  sorry

end OMA.S_oeis_a249807
