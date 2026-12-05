import OMAStatements.S_oeis_a361190

-- Reduction oeis-a361190.R1 of A361190: Number of 4n-step lattice paths starting and ending at (0,0) that do not go above the diagonal x=y or below the x-axis using steps
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Kotesovec's asymptotic `a(n) ~ c * 2^(6n) / n^(1 + Pi/arctan (sqrt 2))` splits into a
combinatorial part and an analytic part. Give the walk the tilted step law
`p(NE) = p(SE) = 1/4, p(W) = 1/2`. Every valid excursion word of length `4n` has exactly
`n` NE, `n` SE and `2n` W steps (return to the origin forces this), so every excursion
carries tilted weight `2^(-6n)` and the tilted excursion probability of length `4n` is
`a(n) / 2^(6n)`. That weight identity is H1 (elementary combinatorics; it was
kernel-checked in desk notes #440119/#443221).

H2 is the remaining analytic input: the excursion probability is asymptotic to
`c / n^(1 + Pi/arctan (sqrt 2))`. This is the Denisov–Wachtel cone-excursion local limit
(arXiv:1110.1254) for the tilted centered walk in the wedge `0 ≤ y ≤ x` (whitened
covariance `diag(1, 1/2)`, wedge half-angle `arctan (sqrt 2)`), on the period-4
subsequence of returns to the origin; the walk is not strongly aperiodic, so the
periodic extension of Denisov–Wachtel Theorem 6 is what H2 asks for.

`main` is assembly: by H1 the H2 probability is `a(n) / 2^(6n)`, and multiplying the
H2 equivalence by `2^(6n)` gives the registered statement.
-/

namespace OMA.R_oeis_a361190_R1

open OMA.S_oeis_a361190 Asymptotics Filter

/-- The tilted excursion probability of length `4n` equals `a(n) / 2^(6n)`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
          pos w (4 * n) = (0, 0))).sum (fun w =>
          ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) =
      (a n : ℝ) / (2 : ℝ) ^ (6 * n)

/-- The tilted excursion probability is `~ c / n^(1 + Pi/arctan (sqrt 2))`
(Denisov–Wachtel, arXiv:1110.1254, periodic extension at wedge angle `arctan (sqrt 2)`). -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun n : ℕ =>
        (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
          (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
            pos w (4 * n) = (0, 0))).sum (fun w =>
            ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)))
      (fun n : ℕ => c / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361190.main := by
  intro h1 h2
  obtain ⟨c, -, hasym⟩ := h2
  refine ⟨c, ?_⟩
  have h1' : (fun n : ℕ =>
        (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
          (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
            pos w (4 * n) = (0, 0))).sum (fun w =>
            ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))) =ᶠ[atTop]
      fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (6 * n) :=
    Filter.Eventually.of_forall h1
  have hmul := (hasym.congr_left h1').mul (IsEquivalent.refl (l := atTop)
    (u := fun n : ℕ => (2 : ℝ) ^ (6 * n)))
  have hL : ((fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (6 * n)) *
        fun n : ℕ => (2 : ℝ) ^ (6 * n)) =ᶠ[atTop] fun n : ℕ => (a n : ℝ) :=
    Filter.Eventually.of_forall fun n => by
      rw [Pi.mul_apply, div_mul_cancel₀ _ (pow_ne_zero (6 * n) two_ne_zero)]
  have hR : ((fun n : ℕ => c / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))) *
        fun n : ℕ => (2 : ℝ) ^ (6 * n)) =ᶠ[atTop]
      fun n : ℕ => c * (2 : ℝ) ^ (6 * n) /
        (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2)) :=
    Filter.Eventually.of_forall fun n => by
      simp only [Pi.mul_apply]
      ring
  exact (hmul.congr_left hL).congr_right hR

end OMA.R_oeis_a361190_R1
