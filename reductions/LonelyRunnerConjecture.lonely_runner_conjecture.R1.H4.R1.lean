import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4
-- Credit: @Oceanswave

/-!
# Pure-Integer Rational-Witness Modular Reduction for the Lonely Runner Frontier

Reduces the open bounded-velocity frontier `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4`
(`k ≥ 8` primitive non-lacunary integer velocity tuples bounded by `k ^ (2 * k)`) from a real-time
torus distance statement on `UnitAddCircle` to a purely natural-number modular-residue witness:
`∃ q a : ℕ, 1 ≤ q ∧ a < q ∧ ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q`.
Setting `t = (a : ℝ) / (q : ℝ)` eliminates `ℝ`, `UnitAddCircle`, `dist`, and `round` completely.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1

def H1 : Prop :=
  (∀ (k : ℕ), 8 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q) →
  (∀ (k : ℕ), 8 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ))

def H2 : Prop :=
  ∀ (k : ℕ), 8 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1.H4 :=
  fun h1 h2 => h1 h2

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1
