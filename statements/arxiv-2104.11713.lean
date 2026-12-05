import Mathlib

/-!
# Character weights of Brieskorn–Pham monomials

Jonathan David Evans and Yankı Lekili, *Symplectic cohomology of compound Du Val
singularities*, Lemma 3.2 and its character calculation.
https://arxiv.org/abs/2104.11713

On the diagonal group of a Brieskorn–Pham polynomial the weight of a monomial
is a power of the common character exactly when each total exponent is congruent
to the zeroth exponent modulo the corresponding Brieskorn–Pham exponent.
The power is the zeroth exponent minus the sum of the congruence quotients.
The index type enumerates variables 1 through n+1, with the zeroth variable separate.
-/

namespace OMA.S_arxiv_2104_11713

open scoped BigOperators

def CharacterWeight {n : ℕ} (a : Fin (n + 1) → ℕ) (b₀ : ℤ)
    (b : Fin (n + 1) → ℤ) (u : ℤ) : Prop :=
  ∀ (t₀ : ℂˣ) (t : Fin (n + 1) → ℂˣ),
    (∀ i, t i ^ a i = t₀ * ∏ j, t j) →
    t₀ ^ b₀ * ∏ i, t i ^ b i = (t₀ * ∏ i, t i) ^ u

theorem main : ∀ (n : ℕ) (a : Fin (n + 1) → ℕ) (_ : ∀ i, 2 ≤ a i)
    (b₀ : ℤ) (b : Fin (n + 1) → ℤ),
    ((∃ u : ℤ, CharacterWeight a b₀ b u) ↔ ∀ i, (a i : ℤ) ∣ b₀ - b i) ∧
    (∀ m : Fin (n + 1) → ℤ, (∀ i, b₀ = b i + m i * a i) →
      CharacterWeight a b₀ b (b₀ - ∑ i, m i)) := by
  sorry

end OMA.S_arxiv_2104_11713
