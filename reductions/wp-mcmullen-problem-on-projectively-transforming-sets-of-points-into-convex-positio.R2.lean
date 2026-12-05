import OMAStatements.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

-- Reduction wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio.R2 of the McMullen problem
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# McMullen problem: the negative half only needs `n = 2 d + 2`

The statement has a positive half (`2 d + 1` points in general position can always be mapped
into convex position by a projective transformation) and a negative half for every
`n > 2 d + 1`.

* `H1` is the positive half, word for word.
* `H2` is the negative half for the single value `n = 2 d + 2`.
* `H3` is an elementary extension lemma with no projective map in it: a configuration of
  `n ≥ d + 1` points in general position in `ℝ^d` can be extended by one more point, still in
  general position (choose the new point off the finitely many hyperplanes spanned by `d` of
  the old ones).

The reduction proves that the McMullen property passes from `n + 1` points to `n` points when
`n ≥ d + 1`: extend the configuration by `H3`, apply the same projective transformation, and
note that a point outside the convex hull of the other `n` image points is outside the convex
hull of any subfamily of them. By induction the failure at `2 d + 2` gives the failure at every
`n > 2 d + 1`.
-/

namespace OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

/-- `2 d + 1` points in general position can be projectively mapped into convex position. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → McMullenProp d (2 * d + 1)

/-- Some `2 d + 2` points in general position cannot be mapped into convex position. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ¬ McMullenProp d (2 * d + 2)

/-- A configuration of `n ≥ d + 1` points in general position extends by one point. -/
def H3 : Prop :=
  ∀ d n : ℕ, d + 1 ≤ n → ∀ x : Fin n → (Fin d → ℝ), GenPos x →
    ∃ x' : Fin (n + 1) → (Fin d → ℝ), GenPos x' ∧ ∀ i : Fin n, x' i.castSucc = x i

/-- Given the extension lemma, the McMullen property descends from `n + 1` points to `n`. -/
lemma mcMullenProp_of_succ (h3 : H3) {d n : ℕ} (hn : d + 1 ≤ n)
    (hP : McMullenProp d (n + 1)) : McMullenProp d n := by
  intro x hx
  obtain ⟨x', hx', hext⟩ := h3 d n hn x hx
  have hx_eq : x = fun i => x' i.castSucc := funext fun i => (hext i).symm
  subst hx_eq
  obtain ⟨A, b, c, δ, hdet, hne, hconv⟩ := hP x' hx'
  refine ⟨A, b, c, δ, hdet, fun i => hne _, ?_⟩
  intro i hi
  apply hconv i.castSucc
  refine convexHull_mono ?_ hi
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j.castSucc, fun h => hj (Fin.castSucc_injective _ h), rfl⟩

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio.main := by
  intro h1 h2 h3 d hd
  refine ⟨h1 d hd, ?_⟩
  intro n hn
  have hn' : 2 * d + 2 ≤ n := hn
  induction n, hn' using Nat.le_induction with
  | base => exact h2 d hd
  | succ m hm ih =>
    intro hP
    exact ih (by omega) (mcMullenProp_of_succ h3 (by omega) hP)

end OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2
