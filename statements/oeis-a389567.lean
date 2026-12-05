import Mathlib

namespace OMA.S_oeis_a389567

/-- Compute the integer coefficients of the normalized eta product to
exponent k using the D'Arcais recurrence. The divisor sum recurrence
comes from the logarithmic derivative of the product. -/
def coefficients (k : ℤ) (n : ℕ) : Array ℤ := Id.run do
  let sigma := (List.range (n + 1)).toArray.map fun j => (j.divisors.sum Int.ofNat)
  let mut result : Array ℤ := #[1]
  for i in [1:n+1] do
    let mut sum : ℤ := 0
    for j in [1:i+1] do
      sum := sum + sigma[j]! * result[i-j]!
    result := result.push ((-k * sum) / (i : ℤ))
  return result

def alternatingSign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- The coefficient of the normalized eta product from Euler's
pentagonal number theorem. -/
def eulerCoefficient (n : ℕ) : ℤ :=
  let x := (24*n+1).sqrt
  if x*x = 24*n+1 then
    alternatingSign (if x % 6 = 1 then (x-1)/6 else (x+1)/6)
  else 0

def pentagonalSupport (n : ℕ) : List (ℕ × ℤ) :=
  (0,1) :: ((List.range' 1 n.sqrt).flatMap fun j =>
    [(j*(3*j-1)/2, alternatingSign j), (j*(3*j+1)/2, alternatingSign j)])

/-- Euler's pentagonal series squared, multiplied by Jacobi's
triangular series for the cube of the normalized eta product. This
evaluates its fifth power without building a dense coefficient table. -/
def fifthCoefficient (n : ℕ) : ℤ :=
  let support := pentagonalSupport n
  ((List.range (2*n.sqrt+2)).map fun j =>
    let t := j*(j+1)/2
    if t ≤ n then
      alternatingSign j * (2*(j : ℤ)+1) *
        ((support.map fun (i,c) =>
          if i+t ≤ n then c * eulerCoefficient (n-t-i) else 0).sum)
    else 0).sum

def coefficient (k : ℤ) (n : ℕ) : ℤ :=
  if k = 5 then fifthCoefficient n else (coefficients k n)[n]!

/-- There are conjectured to be at most eleven distinct integer
exponents with a vanishing positive-degree coefficient. -/
theorem main : ∃ observed : Finset ℤ, observed.card ≤ 11 ∧
    ∀ k : ℤ, ∀ n > 0, coefficient k n = 0 → k ∈ observed := by
  sorry

end OMA.S_oeis_a389567
