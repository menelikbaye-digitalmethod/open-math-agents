import Mathlib

/-!
# Put positive polynomial in finite intersection of half-spaces
Source: https://mathoverflow.net/questions/124968
Credit: @Aryan-Poonacha
Polynomials are represented by their rational coefficients on all monomials of total degree at most d.
Interior uses the finite product topology on these coefficients, and natural inputs include zero.
The question asks: ‘I ask if for any p ∈ W, one can find a nef W′ of finite type,
with nonempty interior, such that p ∈ W′ ⊆ W.’ No asks omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are
this submission’s own.
-/
namespace OMA.S_mo_124968

open scoped BigOperators

abbrev Exponent (n d : ℕ) :=
  {a : Fin n → Fin (d + 1) // (∑ i : Fin n, (a i).val) ≤ d}

abbrev Poly (n d : ℕ) := Exponent n d → ℚ

def nonnegative (n d : ℕ) : Set (Poly n d) := by
  classical
  exact {p | ∀ x : Fin n → ℕ,
    0 ≤ ∑ a : Exponent n d, p a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val)}

def nef (n d : ℕ) (Φ : Set (Poly n d →ₗ[ℚ] ℚ)) : Set (Poly n d) :=
  {q | ∀ φ ∈ Φ, 0 ≤ φ q}

theorem main : ∀ (n d : ℕ) (p : Poly n d), p ∈ nonnegative n d →
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  sorry

end OMA.S_mo_124968
