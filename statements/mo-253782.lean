import Mathlib

/-!
# A lower bound for a signed count of generalized derangements

Source: https://mathoverflow.net/questions/253782
Credit: @jarrettbranch

There are `2N` objects, `n_i` of type `i` (`i = 1, …, 4`, objects of one type indistinguishable),
with `n_1 + n_2 = n_3 + n_4 = N`, and boxes `Q_1, …, Q_4`, `Q_i` holding `n_i` objects. For a
rearrangement `A` of the objects into the boxes let `A_i` be the number of objects of type `i` in
`Q_i`, and `B(n_1, …, n_4) = Σ_A (-1)^{A_1 + A_2 + A_3 + A_4}`. *My conjecture is that
`B(n_1, …, n_4) ≥ ε 4^N / N`, where `ε` is a positive number independent of `n_1, n_2, n_3, n_4`*
(as `N → ∞`; `B > 0` is known).

Conventions:
* Types and boxes are indexed by `Fin 4`. The `2N` slots are `Fin (n 0 + n 1 + n 2 + n 3)`, the
  first `n 0` forming box `0`, the next `n 1` box `1`, and so on; a rearrangement is a word `w`
  assigning a type to each slot, with exactly `n t` slots of type `t`. `A_1 + ⋯ + A_4` is the number
  of slots whose type equals their box.
* Since `B > 0` always, a bound for large `N` is equivalent to one for all `N ≥ 1`, after
  shrinking `ε`; `main` states the bound for all `N ≥ 1`.
-/

namespace OMA.S_mo_253782

/-- The box of slot `p`. -/
def box (n : Fin 4 → ℕ) (p : ℕ) : Fin 4 :=
  if p < n 0 then 0 else if p < n 0 + n 1 then 1 else if p < n 0 + n 1 + n 2 then 2 else 3

/-- The signed count `B`. -/
def B (n : Fin 4 → ℕ) : ℤ :=
  ∑ w : Fin (n 0 + n 1 + n 2 + n 3) → Fin 4,
    if ∀ t, (Finset.univ.filter fun p => w p = t).card = n t then
      (-1) ^ (Finset.univ.filter fun p => w p = box n p).card
    else 0

/-- The conjecture of mo-253782. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (n : Fin 4 → ℕ), 1 ≤ N → n 0 + n 1 = N →
    n 2 + n 3 = N → ε * 4 ^ N / N ≤ B n := by
  sorry

end OMA.S_mo_253782
