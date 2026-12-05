import Mathlib

/-!
# A065558: maximal degree of an irreducible representation of GL_2(Z/n)

Source: https://oeis.org/A065558
Credit: @max-otc

Conjecture (Ralf Stephan): a(2n) = 2*A001615(n) for n ≥ 1, where A001615 is the Dedekind psi function.
Conventions: offset 1; a(n) is the largest dimension of a finite-dimensional complex irreducible
representation of GL_2(Z/n), taken as the supremum over all such representations on types in Type.
psi(n) = n * prod_{p | n prime} (1 + 1/p), computed in ℚ.
-/

namespace OMA.S_oeis_a065558

/-- The set of dimensions of complex finite-dimensional irreducible representations of GL_2(Z/n). -/
def degrees (n : ℕ) : Set ℕ :=
  {d | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) V),
      Nontrivial V ∧
      (∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      Module.finrank ℂ V = d}

/-- a(n): maximal degree of an irreducible representation of GL_2(Z/n). -/
noncomputable def a (n : ℕ) : ℕ := sSup (degrees n)

/-- Dedekind psi function over ℚ. -/
def psi (n : ℕ) : ℚ := (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ))

theorem main : ∀ n : ℕ, 1 ≤ n → (a (2 * n) : ℚ) = 2 * psi n := by
  sorry

end OMA.S_oeis_a065558
