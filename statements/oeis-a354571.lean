import Mathlib

/-!
# A354571: Ordered even legs of primitive Pythagorean triangles whose odd prime factors are 3 mod 4

Source: https://oeis.org/A354571
Credit: @marcusbuffett

Conjecture (Lothar Selle), recorded in A354571: lim_{n->oo} a(n)/n = Pi. Also, lim_{n->oo} A354570(n)/n = Pi.

The definitions below follow the companion entry https://oeis.org/A354570, where the same
conjecture is recorded.

Lothar Selle asks whether the one-indexed ordered odd legs A354570 and even legs
A354571, each listed with multiplicity, both satisfy a(n)/n → π.
See https://oeis.org/A354570 and https://oeis.org/A354571.

The counts below use the coprime factor-pair parametrization of primitive triangles.
For an odd leg m, an increasing coprime factorization m = d e gives Euclid parameters
(e+d)/2 and (e-d)/2. Conversely their sum and difference recover the factors.
Thus interchanging the factors accounts for the factor two. For an even leg 2^j m
with m odd and j ≥ 2, an ordered coprime pair d e = m gives Euclid parameters
2^(j-1)d and e, uniquely distinguished by parity. The even sequence requires an
odd prime factor, so both counts start the odd kernel at m = 2. In both cases
Selle restricts the odd prime factors of the leg to 3 modulo 4.

This fixed-leg parametrization is classical. See Amitabha Tripathi, “On
Pythagorean triples containing a fixed integer,” Fibonacci Quarterly 46/47,
331–340. Selle's handbook, §2.3.10, is cited in A354570 for equality of the limits.
-/

namespace OMA.S_oeis_a354571

/-- Ordered coprime factor pairs of m with all its prime factors equal to 3 mod 4. -/
def pairs (m : ℕ) : ℕ :=
  if ∀ p ∈ m.primeFactors, p % 4 = 3 then
    (m.divisorsAntidiagonal.filter (fun z ↦ z.1.Coprime z.2)).card
  else 0

def kernel (x : ℕ) : ℕ := ∑ m ∈ Finset.Icc 2 x, pairs m

/-- The number of admissible odd legs at most x, including repeats. -/
def oddCount (x : ℕ) : ℕ := kernel x / 2

/-- The number of admissible even legs at most x, including repeats. The j-th summand
corresponds to legs with exact 2-adic valuation j+2. -/
def evenCount (x : ℕ) : ℕ := ∑ j ∈ Finset.range (x+1), kernel (x / 2^(j+2))

/-- The first length whose cumulative count reaches index n. -/
noncomputable def ordered (C : ℕ → ℕ) (n : ℕ) : ℕ := sInf {x | n ≤ C x}

def Statement : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (ordered oddCount n : ℝ) / n) Filter.atTop (nhds Real.pi) ∧
  Filter.Tendsto (fun n : ℕ ↦ (ordered evenCount n : ℝ) / n) Filter.atTop (nhds Real.pi)

theorem main : Statement := by sorry

end OMA.S_oeis_a354571
