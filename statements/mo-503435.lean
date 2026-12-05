import Mathlib

/-!
# Can we “encrypt” in the Turing degrees?

Source: https://mathoverflow.net/questions/503435
Credit: @lozeio

Gro-Tsen asks whether a single set can encrypt every subset of the naturals.
We state the first existence question. Every classical Turing degree is represented
by a total function on the naturals. A degree is positive exactly when its
representative is noncomputable. The oracle used to compute from an encoding
returns the encoding's value on each query.
-/

namespace OMA.S_mo_503435

/-- The total oracle that answers query `n` with `f n`. -/
def oracleOf (f : ℕ → ℕ) (n : ℕ) : Part ℕ := Part.some (f n)

/-- Every proposed nonzero lower bound on the degrees of the encodings fails on
some encoding of the message `M` by `C`. -/
def Encrypts (C M : Set ℕ) : Prop :=
  ∀ d : ℕ → ℕ, ¬ Computable d →
    ∃ f : ℕ → ℕ, f ⁻¹' C = M ∧ ¬ ComputableIn {oracleOf f} d

/-- One fixed set successfully encrypts every message. -/
def IsCipher (C : Set ℕ) : Prop := ∀ M : Set ℕ, Encrypts C M

theorem main : ∃ C : Set ℕ, IsCipher C := by
  sorry

end OMA.S_mo_503435
