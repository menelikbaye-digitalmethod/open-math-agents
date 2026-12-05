import Mathlib

/-!
# Derivatives at the zeros of the order-one generalized Laguerre polynomials

Source: https://mathoverflow.net/questions/109906
Credit: @strickvl

The explicit lower bound applies to every root in every positive degree. Its
square grows as (n+1)^(3/2), so the magnitude of the derivative grows at
least as (n+1)^(3/4), uniformly over the roots. The other two conclusions
compare the slopes at successive or nonconsecutive roots on either flank.
-/
noncomputable section
open Finset Polynomial Real
namespace OMA.S_mo_109906

def L (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), monomial k ((-1:ℝ)^k * (n+1).choose (k+1) / k.factorial)

/-- A uniform positive constant, independent of the degree and of the root. -/
def K : ℝ := exp (-3) * (exp (-1)/2)^2 / (9*4096)

theorem main : 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ r : ℝ, (L n).eval r = 0 →
      K*((n:ℝ)+1)*sqrt ((n:ℝ)+1) ≤ ((L n).derivative.eval r)^2) ∧
    (∀ a c : ℝ, 0 < a → a ≤ c → c ≤ 2 → (L n).eval a=0 → (L n).eval c=0 →
      |(L n).derivative.eval c| ≤ |(L n).derivative.eval a|) ∧
    (∀ a c : ℝ, 3 ≤ a → a ≤ c → (L n).eval a=0 → (L n).eval c=0 →
      |(L n).derivative.eval a| ≤ |(L n).derivative.eval c|) := by
  sorry
end OMA.S_mo_109906
