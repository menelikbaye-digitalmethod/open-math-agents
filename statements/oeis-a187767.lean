import Mathlib

/-!
# A187767: number of bicolored cyclic patterns n X n

Source: https://oeis.org/A187767
Credit: @marcusbuffett

OEIS A187767 records the conjecture: a(1) = 0; a(n) = 2^(n-1)-1 if n is odd,
and a(n) = 2^(n-1)+a(n/2) if n is even.

As in the merged statement of the companion entry https://oeis.org/A127804 (by @KoaOkano), the
nth term is given by Andrew Howroyd's divisor formula (2017) for A187767: a primitive first-row
necklace of period d contributes d distinct rotation steps, and the monochromatic pattern is
excluded. The number of primitive binary necklaces modulo color interchange is A000048(d), whose
standard formula is (1/(2d)) times the sum of μ(e)·2^(d/e) over odd e|d. Consequently d·A000048(d)
is the Dirichlet convolution of the odd part of μ with the function m ↦ 2^(m-1), evaluated at d.

Sources: https://oeis.org/A187767, https://oeis.org/A127804 and https://oeis.org/A000048
-/

namespace OMA.S_oeis_a187767

def oddTerms (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if Odd n then f n else 0, by simp⟩

def binaryWords : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (2:ℤ)^(n-1), by simp⟩

/-- A187767(n) by Howroyd's divisor formula. -/
def cyclicPatternCount (n : ℕ) : ℤ :=
  (∑ d ∈ n.divisors, (oddTerms ArithmeticFunction.moebius * binaryWords) d) - 1

theorem main :
    cyclicPatternCount 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → cyclicPatternCount n = 2 ^ (n - 1) - 1) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → cyclicPatternCount n = 2 ^ (n - 1) + cyclicPatternCount (n / 2)) := by
  sorry

end OMA.S_oeis_a187767
