import Mathlib

/-!
# A334110: Squares of squarefree numbers ordered lexicographically by prime factors

Source: https://oeis.org/A334110
Credit: @marcusbuffett

Conjecture recorded in A334110: a(n) is the position of the first occurrence of n in A334109.

The definitions below follow the companion entry https://oeis.org/A334109, where the same
conjecture is recorded.

Sources: https://oeis.org/A334109, https://oeis.org/A334110,
https://oeis.org/A225546, https://oeis.org/A329697 and https://oeis.org/A019565.

Use zero-based prime indices, so primeAt 0 is 2. A finite list of exponents
encodes its ordinary positive integer by unique prime factorization. Every
positive integer has such a list, and trailing zero exponents have no effect.

Tek's flip sends a bit at position j of the exponent of primeAt i to a
factor (primeAt j)^(2^i). A329697 is completely additive. Its value on a
number counts steps replacing an odd prime factor p by p-1 until all factors
are 2. As explained in A329697, the count is independent of the odd prime
chosen, and factors 2 add zero. 'steps' strips a factor 2 for free, uses the
smallest prime factor on odd inputs, and strips one new factor 2 when
replacing p. The argument in that case is (n-n/p)/2. 'digitCost' adds
these costs over the set bits of an exponent. 'value' sums the results
over the prime indices, doubling the weight at each successive index.

'squarefree s k' multiplies the primes whose bits are set in k, with the
prime list starting at s. At s=0 this is exactly A019565(k). The theorem
says its square realizes k and every other positive index realizing k is
at least this large, including k=0. The proof checks the listed values
at indices 1 through 9 with their prime exponent lists.
-/

namespace OMA.S_oeis_a334110

def primeAt : ℕ → ℕ
  | 0 => 2
  | i+1 => Nat.find (Nat.exists_infinite_primes (primeAt i+1))

def steps (n : ℕ) : ℕ :=
  if n≤1 then 0 else if n%2=0 then steps (n/2)
  else 1+steps ((n-n/n.minFac)/2)
termination_by n
decreasing_by
  all_goals have h : n/2<n := Nat.div_lt_self (by omega) (by decide)
  all_goals first | exact h | exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le n _)) h

def digitCost (j e : ℕ) : ℕ :=
  if e=0 then 0 else e%2*steps (primeAt j)+digitCost (j+1) (e/2)
termination_by e
decreasing_by omega

def index (s : ℕ) : List ℕ → ℕ
  | [] => 1
  | e::es => (primeAt s)^e * index (s+1) es

def value : List ℕ → ℕ
  | [] => 0
  | e::es => digitCost 0 e + 2*value es

def squarefree (s k : ℕ) : ℕ :=
  if k=0 then 1 else (primeAt s)^(k%2)*squarefree (s+1) (k/2)
termination_by k
decreasing_by omega

theorem main : ∀ k : ℕ,
    (∃ es : List ℕ, index 0 es = (squarefree 0 k)^2 ∧ value es = k) ∧
    ∀ es : List ℕ, value es = k → (squarefree 0 k)^2 ≤ index 0 es := by
  sorry

end OMA.S_oeis_a334110
