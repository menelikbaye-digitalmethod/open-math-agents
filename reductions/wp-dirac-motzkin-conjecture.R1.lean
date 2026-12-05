import OMAStatements.S_wp_dirac_motzkin_conjecture

-- Reduction wp-dirac-motzkin-conjecture.R1 of Dirac–Motzkin conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Dirac–Motzkin: at most 25 points from the `6n/13` bound, seven points, at least 26 points

Write `n` for the number of points and `t` for the number of ordinary lines.

For `n ≤ 25` the bound `⌊n/2⌋ ≤ t` is derived in this file from two linear bounds.

* If `n ≠ 7` and `6 n ≤ 13 t`, then `⌊n/2⌋ ≤ t` for every `n ≤ 25`: the integer `t` is at least
  `⌈6n/13⌉`, and `⌈6n/13⌉ ≥ ⌊n/2⌋` exactly up to `n = 25` (for `n = 26` it gives `12 < 13`).
* If `n = 7`, then `t ≥ 3 = ⌊7/2⌋`.

So the hypotheses are:

* `H1`: the bound `6 n ≤ 13 t` for every non-collinear set whose size is not seven.
* `H2`: seven non-collinear points have at least three ordinary lines.
* `H3`: the conjectured bound for at least 26 points.
-/

namespace OMA.R_wp_dirac_motzkin_conjecture_R1

open OMA.S_wp_dirac_motzkin_conjecture

/-- The bound `6 n / 13` on the number of ordinary lines, for `n ≠ 7`. -/
def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → S.card ≠ 7 →
    6 * S.card ≤ 13 * ordinaryLines S

/-- Seven non-collinear points have at least three ordinary lines. -/
def H2 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → S.card = 7 →
    3 ≤ ordinaryLines S

/-- The conjectured bound for at least 26 points. -/
def H3 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 26 ≤ S.card →
    S.card / 2 ≤ ordinaryLines S

/-- The arithmetic step: `6 n ≤ 13 t` and `n ≤ 25` give `⌊n/2⌋ ≤ t`. -/
lemma half_le_of_linear (n t : ℕ) (hn : n ≤ 25) (h : 6 * n ≤ 13 * t) : n / 2 ≤ t := by
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_dirac_motzkin_conjecture.main := by
  intro h1 h2 h3 S hS
  rcases Nat.lt_or_ge S.card 26 with hlt | hge
  · by_cases h7 : S.card = 7
    · have h := h2 S hS h7
      omega
    · exact half_le_of_linear S.card (ordinaryLines S) (by omega) (h1 S hS h7)
  · exact h3 S hS hge

end OMA.R_wp_dirac_motzkin_conjecture_R1
