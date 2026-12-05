import Mathlib

/-!
# A023189, infinitely recurring prime patterns

Source: https://oeis.org/A023189
Credit: @SantaDemolisher

Jon E. Schoenfield's table (17 May 2024) names every conjecturally recurring pattern
for n from 1 through 7. Each word starts and ends with a prime. A pattern is stored
by the zero-based positions of its p's; all other positions within its width are c's.
Starting at an integer at least 2 makes every nonprime position composite.
-/

namespace OMA.S_oeis_a023189

def table : ℕ → Finset (Finset ℕ)
  | 1 => {{0}}
  | 2 => {{0, 2}}
  | 3 => {{0, 4}}
  | 4 => {{0, 6}, {0, 2, 6}, {0, 4, 6}}
  | 5 => {{0, 8}, {0, 2, 8}, {0, 6, 8},
          {0, 2, 6, 8}}
  | 6 => {{0, 10}, {0, 4, 10}, {0, 6, 10},
          {0, 4, 6, 10}}
  | 7 => {{0, 12}, {0, 2, 12}, {0, 4, 12},
          {0, 6, 12}, {0, 8, 12}, {0, 10, 12},
          {0, 2, 6, 12}, {0, 2, 8, 12}, {0, 4, 6, 12},
          {0, 4, 10, 12}, {0, 6, 8, 12}, {0, 6, 10, 12},
          {0, 2, 6, 8, 12}, {0, 4, 6, 10, 12}}
  | _ => ∅

def recurring (w : ℕ) (p : Finset ℕ) : Prop :=
  p ⊆ Finset.range w ∧ 0 ∈ p ∧ w - 1 ∈ p ∧
  {a : ℕ | 2 ≤ a ∧ ∀ i < w, (a + i).Prime ↔ i ∈ p}.Infinite

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∀ p : Finset ℕ,
    recurring (2 * n - 1) p ↔ p ∈ table n := by
  sorry

end OMA.S_oeis_a023189
