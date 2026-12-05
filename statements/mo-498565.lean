import Mathlib

/-!
# Most and least number of ways to extend a Latin rectangle

Source: https://mathoverflow.net/questions/498565
-- Credit: @max-otc

The question asks for the most and least number of ways to extend a `k × n` Latin rectangle
to a `(k+1) × n` one. It then gives a concrete claim for `2 × n` rectangles whose first row
is `1, 2, ..., n` (without loss of generality):

* For `n = 8`, the most number of ways to extend is `4752`, obtained by taking the second
  row to be any permutation with cycle lengths `2,2,2,2`. The least number of ways is
  `4738`, obtained by taking the second row to be any permutation with cycle lengths `8`
  or `5,3`.
* For `n = 7`, the least number of ways to extend is obtained by taking the second row to
  have cycle lengths `4,3` (but not `7`).

Conventions: the first row is the identity, the second row is a permutation `σ` of `Fin n`
with no fixed points (columns have distinct entries), and a third row is a permutation `τ`
with `τ i ≠ i` and `τ i ≠ σ i` for every column `i`. `extCount n σ` is the number of such
third rows. Cycle lengths are read from `Equiv.Perm.cycleType`, which for a fixed-point-free
permutation lists all cycle lengths. In the `n = 7` part, "(but not 7)" is read as: a
second row of cycle type `{7}` gives strictly more extensions than one of cycle type `{4,3}`.
-/

namespace OMA.S_mo_498565

/-- The number of ways to add a third row to the `2 × n` Latin rectangle whose first row is
the identity and whose second row is `σ`. -/
def extCount (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i, τ i ≠ i ∧ τ i ≠ σ i)).card

theorem main :
    IsGreatest {m : ℕ | ∃ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) ∧ extCount 8 σ = m} 4752 ∧
    IsLeast {m : ℕ | ∃ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) ∧ extCount 8 σ = m} 4738 ∧
    (∀ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) → σ.cycleType = {2, 2, 2, 2} →
      extCount 8 σ = 4752) ∧
    (∀ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) →
      (σ.cycleType = {8} ∨ σ.cycleType = {5, 3}) → extCount 8 σ = 4738) ∧
    (∀ σ τ : Equiv.Perm (Fin 7), (∀ i, σ i ≠ i) → (∀ i, τ i ≠ i) →
      σ.cycleType = {4, 3} → τ.cycleType = {7} →
      (∀ ρ : Equiv.Perm (Fin 7), (∀ i, ρ i ≠ i) → extCount 7 σ ≤ extCount 7 ρ) ∧
      extCount 7 σ < extCount 7 τ) := by
  sorry

end OMA.S_mo_498565
