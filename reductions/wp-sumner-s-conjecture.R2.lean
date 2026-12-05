import OMAStatements.S_wp_sumner_s_conjecture
import Mathlib
/-!
# Reduction wp-sumner-s-conjecture.R2: split off out-stars
A tournament on `2n - 2` vertices has `(n - 1)(2n - 3)` arcs, so some vertex has outdegree at
least `n - 1`; an out-star with `n - 1` leaves embeds at that vertex.
* `H1`: oriented trees that are out-stars (every arc leaves one centre `c`);
* `H2`: all other oriented trees (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_wp_sumner_s_conjecture_R2
open OMA.S_wp_sumner_s_conjecture

/-- Out-stars. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (∃ c : Fin n, ∀ x y, O x y → x = c) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

/-- Oriented trees that are not out-stars (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ c : Fin n, ∀ x y, O x y → x = c) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

theorem main : H1 → H2 → type_of% @OMA.S_wp_sumner_s_conjecture.main := by
  intro h1 h2 n hn T hT O hO
  by_cases hs : ∃ c : Fin n, ∀ x y, O x y → x = c
  · exact h1 n hn T hT O hO hs
  · exact h2 n hn T hT O hO hs

end OMA.R_wp_sumner_s_conjecture_R2
