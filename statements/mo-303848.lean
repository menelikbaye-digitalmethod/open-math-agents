import Mathlib

/-!
# Relations among hyperplane mirror symmetries

Source: https://mathoverflow.net/questions/303848
Credit: @yhay81

A mirror symmetry of `K^n` in an `(n-1)`-plane through the origin is a matrix `1 - 2 v vᵀ`
with `v ⬝ v = 1`. The question records that any three mirror symmetries `a, b, c` of `ℝ^2`
satisfy the nontrivial relation `abcabc = 1`, and asks whether such relations exist for
`n > 2`, and whether the answer depends on the field, say `ℤ/p` instead of `ℝ`.

Stated here: the relation `(abc)^2 = 1` for all mirror symmetries of `ℝ^2`, and, for the field
dependence, that over `ℤ/p` (for every prime `p` and every `n`) all mirror symmetries satisfy a
nontrivial relation of the form `(ab)^N = 1` with `N > 0`, as the comments point out. The case
`n > 2` over `ℝ` (no relation, by the Tits alternative) is not stated.
-/

namespace OMA.S_mo_303848

open Matrix

/-- `A` is the mirror symmetry `1 - 2 v vᵀ` in the hyperplane orthogonal to a unit vector `v`. -/
def IsMirror {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ v : Fin n → K, v ⬝ᵥ v = 1 ∧ A = 1 - (2 : K) • vecMulVec v v

theorem main :
    (∀ a b c : Matrix (Fin 2) (Fin 2) ℝ, IsMirror a → IsMirror b → IsMirror c →
      a * b * c * a * b * c = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ N : ℕ, 0 < N ∧
      ∀ a b : Matrix (Fin n) (Fin n) (ZMod p), IsMirror a → IsMirror b → (a * b) ^ N = 1) := by
  sorry

end OMA.S_mo_303848
