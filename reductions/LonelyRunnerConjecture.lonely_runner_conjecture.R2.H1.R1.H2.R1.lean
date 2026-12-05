import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2

/-!
# Rational-Time Modular-Residue Bridge and Singleton-Sum Extraction for 8-Runner Lonely Runner

Reduces the bounded 8-runner (`k = 7`) Lonely Runner branch
`LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2` to a purely natural-number
modular-residue witness `∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ≤ 7 * q`,
eliminating `ℝ`, `UnitAddCircle`, and `dist` while extracting explicit speed bounds `8 ≤ w 6`,
`∑ i : Fin 7, w i ≤ 28 ^ 6`, and the reduced lacunarity inequality `3 * w j < 7 * w i`.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1

/-- Rational-time modular-residue bridge to `UnitAddCircle` distance `≥ 1/8`, together with
singleton-sum extraction (`∑ i, w i ≤ 28^6`), max-speed lower bound (`8 ≤ w 6`), and reduced
lacunarity inequality (`3 * w j < 7 * w i`). -/
def H1 : Prop :=
  (∀ (w : Fin 7 → ℕ) (a q : ℕ), 0 < q →
    (∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ)) ∧
  (∀ (w : Fin 7 → ℕ),
    (∀ i : Fin 7, 0 < w i) →
    StrictMono w →
    (∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i) →
    (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ (7 - 1) * w j < 2 * 7 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6 →
    8 ≤ w 6 ∧
      (∑ i : Fin 7, w i) ≤ 28 ^ 6 ∧
      (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ 3 * w j < 7 * w i))

/-- Pure-`ℕ` modular-residue formulation of the bounded prime-sieved 8-runner (`k = 7`) Lonely
Runner regime with explicit max-speed, singleton-sum, and simplified lacunarity bounds. -/
def H2 : Prop :=
  ∀ (w : Fin 7 → ℕ),
    (∀ i : Fin 7, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 4) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 3) →
    8 ≤ w 6 →
    (∑ i : Fin 7, w i) ≤ 28 ^ 6 →
    (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ 3 * w j < 7 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ 28 ^ 6 →
    ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q

theorem main :
    H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 w hpos hmono hgcd herase hdiv hq3 hq7 hlac hsum
  obtain ⟨hw6, hsing, hlac'⟩ := h1.2 w hpos hmono hdiv hlac hsum
  have hsum' : (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ 28 ^ 6 := by
    have hch : Nat.choose 8 2 = 28 := by decide
    have hpow : (Nat.choose 8 2) ^ 6 = 28 ^ 6 := congrArg (· ^ 6) hch
    exact le_trans hsum (le_of_eq hpow)
  obtain ⟨a, q, hq, hmod⟩ := h2 w hpos hmono hgcd herase hdiv hq3 hq7 hw6 hsing hlac' hsum'
  exact h1.1 w a q hq hmod

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1
