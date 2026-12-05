import Mathlib
/-! # Have you seen this Lie algebra?
https://mathoverflow.net/questions/461737

The cutoff labels i,u are not defined in the displayed question. We treat both residue conventions. With usual remainders the formula is not Lie. With one-based residue labels i=r+1,u=s+1 the answer is the truncated algebra of fractional cotangent symbols: layer r is C[t] ξ^(1-r/d), d=N-1. Its homogeneous bracket, given by the canonical Poisson formula (∂t F)(∂ξ G)-(∂ξ F)(∂t G), lands in layer r+s and is discarded at r+s≥d. We identify the algebras on bases: an index bijection, compatibility of the surviving output index, and the polynomial bracket on every pair of basis monomials. -/
namespace OMA.S_mo_461737
open Polynomial
noncomputable section
/-- Coefficient with ordinary division remainders. -/
def ordinary (d l m : ℤ) : ℂ := if l%d + m%d > d+1 ∨ l+m < -d then 0 else ((l:ℂ)*((m/d:ℤ)+1)-(m:ℂ)*((l/d:ℤ)+1))/d
def idx (d a r : ℕ) : ℤ := (d : ℤ) * ((a : ℤ)-1) + r
def symbolBracket (d r s : ℕ) (f g : Polynomial ℂ) : Polynomial ℂ :=
  if r+s ≥ d then 0 else C (1-(s:ℂ)/d) * derivative f * g - C (1-(r:ℂ)/d) * f * derivative g
 theorem main : (∃ l m n : ℤ, -2 ≤ l ∧ -2 ≤ m ∧ -2 ≤ n ∧ -2 ≤ l+m+n ∧ ordinary 2 m n * ordinary 2 l (m+n) + ordinary 2 n l * ordinary 2 m (n+l) + ordinary 2 l m * ordinary 2 n (l+m) ≠ 0) ∧
 ∀ (d : ℕ), 0 < d → (∃ E : (ℕ × Fin d) ≃ {l : ℤ // -(d:ℤ) ≤ l}, ∀ a r, (E (a,r)).val = idx d a r) ∧
 ∀ a b r s : ℕ, r < d → s < d →
 (r+s < d → -(d:ℤ) ≤ idx d a r + idx d b s → idx d (a+b-1) (r+s) = idx d a r + idx d b s) ∧
  symbolBracket d r s (monomial a 1) (monomial b 1) =
  if r+1+(s+1)>d+1 ∨ idx d a r + idx d b s < -(d:ℤ) then 0 else
  monomial (a+b-1) (((idx d a r : ℂ)*b - (idx d b s : ℂ)*a)/d) := by sorry
end
end OMA.S_mo_461737
