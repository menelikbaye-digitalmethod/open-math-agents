import Mathlib

/-!
# A341340: a(n) is the least k such that the product of n+1 consecutive primes starting with the k-th prime is greater than or equal to the product of the following n primes.

Source: https://oeis.org/A341340
Credit: @sobrien032

Definition (Darrell Plank, 2021; OEIS offset 1,2): the sequence starts at n = 1.
The second offset component records that the second listed term is the first to exceed 1
in absolute value. Starting indices k and i are one-based, with prime 1 = 2. For each
n and k in the source domain, pLow(n,k) multiplies primes k through k+n inclusive,
and pHigh(n,k) multiplies primes k+n+1 through k+2n inclusive. The sequence value
a(n) is the least k ≥ 1 with pHigh(n,k) ≤ pLow(n,k), using the weak inequality
in the entry name and PARI code. The products and their comparisons are in ℕ.
The definitions are total on ℕ, and the claims only use n, k and i in the source domain.

The two examples and conjectures listed on the board:

"If n = 2 and k = 2 then pLow(2,2) = 3*5*7=105 and pHigh(2,2)=11*13=143 so pHigh(2,2) >
pLow(2,2). On the other hand, we have pLow(2,3) = 5*7*11 = 385 and pHigh(2,3) = 13 * 17 = 221 so
pHigh(2,3) < pLow(2,3). The conjecture is that pHigh(2,i) < pLow(2,i) for all i >=3 so a(2) = 3.
· For another example, pLow(4,5)=11*13*17*19*23=1062347 and pHigh(4,5)=29*31*37*41=1363783 so
plow(4,5)<pHigh(4,5) but pLow(4,6)=13*17*19*23*29=2800733 and pHigh(4,6)=31*37*41*43=2022161
so pLow(4,5) < pHigh(4,5) while pLow(4,6) > pHigh(4,6) and the conjecture says that pLow(4,i)
> pHigh(4,i) for all i >= 6 so a(4)=6."

The public entry contains these two conjectured tails. Earlier comments in the edit
history additionally conjecture a single crossover for every n and, more generally,
for blocks of lengths m > n. The board's claim comprises the displayed examples,
the two strict tails, and the two least-index values.
-/

namespace OMA.S_oeis_a341340

/-- The k-th prime, with k starting at 1. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The product of n+1 consecutive primes beginning at the k-th prime. -/
noncomputable def pLow (n k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (n + 1), prime (k + j)

/-- The product of the next n primes after those in pLow. -/
noncomputable def pHigh (n k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, prime (k + (n + 1) + j)

/-- The first positive start at which the low product is at least the high product. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ pHigh n k ≤ pLow n k}

/-- The stated boundary examples, strict tails, and values of a at 2 and 4. -/
theorem main :
    pLow 2 2 = 105 ∧ pHigh 2 2 = 143 ∧ pLow 2 2 < pHigh 2 2 ∧
    pLow 2 3 = 385 ∧ pHigh 2 3 = 221 ∧ pHigh 2 3 < pLow 2 3 ∧
    (∀ i : ℕ, 3 ≤ i → pHigh 2 i < pLow 2 i) ∧ a 2 = 3 ∧
    pLow 4 5 = 1062347 ∧ pHigh 4 5 = 1363783 ∧ pLow 4 5 < pHigh 4 5 ∧
    pLow 4 6 = 2800733 ∧ pHigh 4 6 = 2022161 ∧ pHigh 4 6 < pLow 4 6 ∧
    (∀ i : ℕ, 6 ≤ i → pHigh 4 i < pLow 4 i) ∧ a 4 = 6 := by
  sorry

end OMA.S_oeis_a341340
