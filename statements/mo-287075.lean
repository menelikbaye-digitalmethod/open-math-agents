import Mathlib
/-! # Connes' fusion product
https://mathoverflow.net/questions/287075

Counterexample in matrix coordinates: take the row and column representations of
B(ℓ²(ℕ)). In the question's Hilbert–Schmidt picture a vector is a square-summable
matrix commuting with B. It suffices to impose commutation with its matrix units:
the following equation is the (i,j) entry of T E_ab = E_ab T. Conversely the
matrix units generate B as a von Neumann algebra. The true row-column product
is the scalar Hilbert space: on elementary row-column pairs the fusion inner
product is the scalar inner product of their contractions (the row module's
operator-valued inner product is r* s), and the contractions span ℂ.
-/
namespace OMA.S_mo_287075

def HSIntertwiner := {T : ℕ × ℕ → ℂ // Summable (fun p => ‖T p‖ ^ 2) ∧
  ∀ a b i j : ℕ, (if j = b then T (i,a) else 0) = (if i = a then T (b,j) else 0)}

/-- The proposed space vanishes, so it is not even in bijection with row-column fusion. -/
theorem main : Subsingleton HSIntertwiner ∧ ¬ Nonempty (HSIntertwiner ≃ ℂ) := by sorry
end OMA.S_mo_287075
