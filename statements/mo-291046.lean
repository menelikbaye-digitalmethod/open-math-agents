import Mathlib

/-!
# Extracting coefficients from the generalized Gegenbauer generating function

MathOverflow question by Edward Lilley, CC BY-SA 3.0.
Source: https://mathoverflow.net/questions/291046
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The degree-n Taylor jet of the kernel (1-2xt+t²)^(-a) is computed by its
binomial expansion. Terms with binomial index above n cannot contribute to
t^n. The target polynomials use the classical explicit Gegenbauer formula.
The finite extractor applies after any complex linear functional on the
polynomial coefficients, including an already integrated kernel. Its
adjacent-parameter special case only uses two Taylor coefficients.
-/

open Polynomial Finset
open scoped BigOperators
namespace OMA.S_mo_291046
noncomputable section
def rising (a : ℂ) (n : ℕ) : ℂ := ∏ i ∈ range n, (a+i)

/-- Monomial coefficient indexed by its exponent m and number j of quadratic terms. -/
def weight (a : ℂ) (m j : ℕ) : ℂ :=
  (-1)^j * 2^m * rising a (m+j) / ((m.factorial:ℂ)*j.factorial)

def gegen (a : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (n/2+1), weight a (n-2*j) j • (X^(n-2*j) : ℂ[X])

def recover (a : ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | n+1 => (f (n+1) - ∑ j ∈ range ((n+1)/2),
      weight a ((n+1)-2*(j+1)) (j+1) * recover a f ((n+1)-2*(j+1))) /
        weight a (n+1) 0
termination_by n => n
decreasing_by omega

/-- Linear coefficient extraction after applying an arbitrary linear functional to the kernel. -/
def extract (a b : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n/2+1), weight b (n-2*j) j * recover a f (n-2*j)

def jetTerm (a : ℂ) (k : ℕ) : Polynomial (Polynomial ℂ) :=
  C (C ((-1)^k * rising a k / (k.factorial:ℂ))) *
    (X^k * (X + C (C (-2:ℂ) * X))^k)

def kernelJet (a : ℂ) (n : ℕ) := ∑ k ∈ range (n+1), jetTerm a k
theorem main : ∀ (a : ℂ), (∀ i : ℕ, a+i≠0) → ∀ (b : ℂ)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ),
    (kernelJet a n).coeff n = gegen a n ∧
    extract a b (fun k => L ((kernelJet a k).coeff k)) n = L (gegen b n) ∧
    (((n+2:ℕ):ℂ)+b) * L (gegen b (n+2)) =
       b * (L (gegen (b+1) (n+2)) - L (gegen (b+1) n)) := by
  sorry

end
end OMA.S_mo_291046
