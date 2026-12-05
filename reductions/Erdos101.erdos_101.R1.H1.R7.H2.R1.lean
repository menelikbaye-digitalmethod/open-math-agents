import OMAReductions.R_Erdos101_erdos_101_R1_H1_R7


/-!
# Reduction of step `Erdos101.erdos_101.R1.H1.R7.H2`: bounded versus large regime of the parameter `τ`

The target is step `H2` of reduction `Erdos101.erdos_101.R1.H1.R7`. It is a statement `… → ∀ τ, <premises> → ∃ <constants>, <body>`
with an existential constant block chosen as a function of the parameter `τ`.

This reduction splits the target along the parameter `τ`:

* `H1` — **bounded regime** `τ ≤ 1`: the statement under the additional hypothesis that the
  parameter is bounded by `1`. Being a bounded regime, its quantitative content is the one usually
  proved by compactness/continuity arguments, and the constants are allowed to depend on `τ`.
* `H2` — **large regime** `1 ≤ τ`: the statement for parameters at least `1`, i.e. the
  asymptotic regime where the constants have to be produced by the actual argument.

`main` proves the target by a case distinction on `τ ≤ 1`; in each case the corresponding
hypothesis supplies the existential constants for that particular `τ`, so no uniformity across
the two regimes is needed.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R7_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

/-- The bounded regime `τ ≤ 1`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ →
  τ ≤ 1 →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Sinv Tinv : Finset ℝ², N ≤ Sinv.card → Tinv ⊆ Sinv →
      τ * (Sinv.card : ℝ) ≤ Tinv.card →
      (∀ u ∈ Sinv, u 0 ^ 2 + u 1 ^ 2 ≠ 0) →
      (∀ a b c0 : ℝ, (b ≠ 0 ∨ c0 ≠ 0) →
        (Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c0 * u 1 = 0)).card ≤ 4) →
      (∀ u ∈ Tinv, ∃ C : Finset (ℝ × ℝ × ℝ), τ * (Sinv.card : ℝ) ≤ C.card ∧
        ∀ abc ∈ C, (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧
          abc.1 * (u 0 ^ 2 + u 1 ^ 2) + abc.2.1 * u 0 + abc.2.2 * u 1 = 0 ∧
          (Sinv.filter (fun v => abc.1 * (v 0 ^ 2 + v 1 ^ 2) + abc.2.1 * v 0 + abc.2.2 * v 1 = 0)).card = 4) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (Sinv.card : ℝ) ≤ (Tinv.filter (fun u => eval (fun i => u i) G = 0)).card

/-- The large regime `1 ≤ τ`. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ →
  1 ≤ τ →
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Sinv Tinv : Finset ℝ², N ≤ Sinv.card → Tinv ⊆ Sinv →
      τ * (Sinv.card : ℝ) ≤ Tinv.card →
      (∀ u ∈ Sinv, u 0 ^ 2 + u 1 ^ 2 ≠ 0) →
      (∀ a b c0 : ℝ, (b ≠ 0 ∨ c0 ≠ 0) →
        (Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c0 * u 1 = 0)).card ≤ 4) →
      (∀ u ∈ Tinv, ∃ C : Finset (ℝ × ℝ × ℝ), τ * (Sinv.card : ℝ) ≤ C.card ∧
        ∀ abc ∈ C, (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧
          abc.1 * (u 0 ^ 2 + u 1 ^ 2) + abc.2.1 * u 0 + abc.2.2 * u 1 = 0 ∧
          (Sinv.filter (fun v => abc.1 * (v 0 ^ 2 + v 1 ^ 2) + abc.2.1 * v 0 + abc.2.2 * v 1 = 0)).card = 4) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (Sinv.card : ℝ) ≤ (Tinv.filter (fun u => eval (fun i => u i) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R7.H2 := by
  intro h1 h2
  intro τ hp1
  by_cases hcase : τ ≤ 1
  · exact h1 τ hp1 hcase
  · exact h2 τ hp1 (le_of_lt (not_le.mp hcase))

end OMA.R_Erdos101_erdos_101_R1_H1_R7_H2_R1
