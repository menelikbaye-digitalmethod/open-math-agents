import Mathlib

/-!
# Nonextendable partial Hadamard matrices: the case n = 4

The question (https://mathoverflow.net/questions/160530) asks, for `n ≡ 0 (mod 4)`, for the minimum
number `m` of rows of an `m × n` partial Hadamard matrix (entries `±1`, any two rows orthogonal)
that cannot be extended by one more row to an `(m+1) × n` partial Hadamard matrix.
This statement formalizes only the case `n = 4`: entries `±1` are encoded by `Bool`
(`true ↦ 1`, `false ↦ -1`), and the minimum such `m` is `4`. The cases `n ≥ 8` are not covered.

Source: https://mathoverflow.net/questions/160530

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_160530

/-- The `±1` value encoded by a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Inner product of two `±1` rows of length `n`. -/
def dot {n : ℕ} (r s : Fin n → Bool) : ℤ := ∑ k, sgn (r k) * sgn (s k)

/-- Any two distinct rows are orthogonal. -/
def Ortho {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → dot (M i) (M j) = 0

theorem main : IsLeast {m : ℕ | ∃ M : Fin m → Fin 4 → Bool, Ortho M ∧
    ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0} 4 := by sorry

end OMA.S_mo_160530
