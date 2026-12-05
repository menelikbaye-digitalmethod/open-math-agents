import Mathlib

/-!
# On p-adic expansions of Ramanujan-like series

Source: https://arxiv.org/abs/1910.01961
Author: Jesús Guillera
Credit: @marcusbuffett

The initial expansion (5) and the four examples (9), (12)–(13), (16)–(17),
and (20)–(21), through their displayed terms. The ellipses leave higher-order
terms unspecified. We use the finite congruences given in the paper, replacing
the p-adic zeta and L-values by the classical special values congruent to them
modulo p at the stated precision. In particular the term in (13) is
`-(35/216) L₅(4-p) p³` modulo `p⁴`, as printed.

The ranges keep the denominator parameters and geometric ratios p-integral
where required, and use the interpolation range p ≥ k + 2 for degree k.
-/

namespace OMA.S_arxiv_1910_01961

open scoped BigOperators

/-- The rational numbers x and y agree modulo p to the given p-adic order. -/
def PadicCongruence (p order : ℕ) (x y : ℚ) : Prop :=
  p^order ∣ (x-y).num.natAbs ∧ ¬ p ∣ (x-y).den

def rising (a : ℚ) (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, (a+j)

def hyper (p : ℕ) (num den : List ℚ) (z : ℚ) (factor : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range p,
    (num.map fun a => rising a j).prod / (den.map fun a => rising a j).prod *
      z^j * factor j

/-- Euler's criterion for the Legendre symbol at an odd prime. -/
def symbol (a : ℤ) (p : ℕ) : ℤ :=
  if a % (p : ℤ) = 0 then 0
  else if a^((p-1)/2) % (p : ℤ) = 1 then 1 else -1

def bernoulliAt (k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℚ) * bernoulli j * x^(k-j)

/-- The value L(1−k,χ) from the generalized Bernoulli number for conductor f. -/
def specialL (χ : ℕ → ℤ) (f k : ℕ) : ℚ :=
  -((f : ℚ)^(k-1)) / k *
    ∑ a ∈ Finset.range f, (χ (a+1) : ℚ) * bernoulliAt k ((a+1 : ℕ) / (f : ℚ))

def L5 (k : ℕ) : ℚ := specialL (fun a => symbol a 5) 5 k

def Lneg4 (k : ℕ) : ℚ :=
  specialL (fun a => if a % 2 = 0 then 0 else if a % 4 = 1 then 1 else -1) 4 k

def Lneg23 (k : ℕ) : ℚ := specialL (fun a => symbol a 23) 23 k

def zetaAtFourSub (p : ℕ) : ℚ := - bernoulli (p-3) / ((p-3 : ℕ) : ℚ)

def base (p : ℕ) : ℚ :=
  hyper p (List.replicate 5 (1/2)) (List.replicate 5 1) (-1/4)
    fun n => 20*(n : ℚ)^2 + 8*n + 1

def exampleOne (p : ℕ) : ℚ :=
  hyper p [1/2, 1/6, 5/6] (List.replicate 3 1) (27/64)
    fun n => (74*(n : ℚ)+7)/(2*n+1)

def exampleTwo (p : ℕ) : ℚ :=
  hyper p [1/2, 1/3, 2/3, 1/6, 5/6] (List.replicate 5 1) (-1 / 80^3)
    fun n => 5418*(n : ℚ)^2 + 693*n + 29

def exampleThree (p : ℕ) : ℚ :=
  hyper p (List.replicate 7 (1/2)) (List.replicate 7 1) (1/64)
    fun n => 168*(n : ℚ)^3 + 76*(n : ℚ)^2 + 14*n + 1

def exampleFour (p : ℕ) : ℚ :=
  hyper p [1/8, 3/8, 5/8, 7/8] [1/2, 1, 1, 1] (-(2:ℚ)^14 / 23^4)
    fun n => (6970*(n : ℚ)^2 + 4037*n + 280)/(2*n+1)

theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      -- Equations (1) and (5).
      PadicCongruence p 6 (base p) ((p : ℚ)^2 - (7/2) * zetaAtFourSub p * (p : ℚ)^5) ∧
      -- Equations (8) and (9).
      PadicCongruence p 4 (exampleOne p) (7 - (105/2) * zetaAtFourSub p * (p : ℚ)^3) ∧
      -- Example 2, equation (13) and the expansion immediately after it.
      (p ≠ 5 → PadicCongruence p 4 (exampleTwo p)
        (29 * (symbol 5 p : ℚ) * (p : ℚ)^2 - (35/216) * L5 (p-3) * (p : ℚ)^3)) ∧
      -- Equations (16) and (17).
      (6 ≤ p → PadicCongruence p 8 (exampleThree p)
        ((symbol (-4) p : ℚ) * (p : ℚ)^3 - 6 * Lneg4 (p-4) * (p : ℚ)^7)) ∧
      -- Equations (20) and (21).
      (p ≠ 23 → PadicCongruence p 4 (exampleFour p)
        (280 * (symbol (-23) p : ℚ) * p + 280 * Lneg23 (p-2) * (p : ℚ)^3)) := by
  sorry

end OMA.S_arxiv_1910_01961
