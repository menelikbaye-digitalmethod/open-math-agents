import Mathlib

/-!
# Hurwitz–Radon problem for ℚ^n

Source: https://mathoverflow.net/questions/392878
Credit: @thomasfredrickson

The question: what is the maximal number of orthogonal operators `A_1, …, A_m` on `ℚ^n` with
`A_i^2 = -I` and `A_i A_j + A_j A_i = 0` for `i ≠ j`? The asker adds: we can consider `n = 6`.
(Over `ℝ` the answer is `ρ(n) - 1`, the Hurwitz–Radon number minus one; `ρ(6) - 1 = 1`.)

Formalization notes:
* This formalizes the case `n = 6` that the asker proposes.
* Operators on `ℚ^6` are `6 × 6` rational matrices; orthogonal means `Aᵀ A = I`
  (orthogonal for the standard inner product).
* `main` states that the maximum is `1`: the set of `m` for which such a family
  `A : Fin m → Matrix (Fin 6) (Fin 6) ℚ` exists has greatest element `1`.
-/

namespace OMA.S_mo_392878

/-- The `m` for which there are `m` orthogonal operators on `ℚ^6` that square to `-I` and
pairwise anticommute. -/
def HRSet : Set ℕ :=
  {m | ∃ A : Fin m → Matrix (Fin 6) (Fin 6) ℚ,
    (∀ i, (A i).transpose * A i = 1) ∧ (∀ i, A i * A i = -1) ∧
    (∀ i j, i ≠ j → A i * A j + A j * A i = 0)}

theorem main : IsGreatest HRSet 1 := by
  sorry

end OMA.S_mo_392878
