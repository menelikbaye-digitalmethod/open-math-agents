import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3
-- Credit: @Oceanswave

/-!
# Rational-Time `UnitAddCircle` Elimination & Small-Denominator Sieve for 8-Runner Lonely Runner

Reduces `OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.H3` (the 8-runner
`k = 7` Lonely Runner Conjecture) to a purely discrete integer rational-time search equipped with
explicit prime-multiplicity caps and all small-denominator covering constraints (`1 ≤ q ≤ 24`):

* `H1`: **Rational-Time `UnitAddCircle` Bridge & Prime-Multiplicity Caps** —
  1. For any `w : Fin 7 → ℕ` and rational time `t = a / q` (`0 < q`), if every residue
     `r_i = (a * w i) % q` satisfies `q ≤ 8 * r_i ≤ 7 * q`, then `t ≥ 0` satisfies
     `dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 8` for all `i : Fin 7`.
  2. From the subset-coprimality hypotheses of `R1.H2.R2.H3`, at most `5` speeds are divisible by
     `2`, at most `4` by `3`, at most `4` by `5`, and at most `3` by `7`.
* `H2`: **Discrete Rational-Time Core (`q ≤ 24` Sieved)** — eliminates `ℝ`, `UnitAddCircle`, and
  `dist`, equips `w : Fin 7 → ℕ` with the prime-multiplicity caps and the covering constraint
  `∀ q ∈ [1, 24], ∀ a, ∃ i, 8 * ((a * w i) % q) < q ∨ 7 * q < 8 * ((a * w i) % q)`, and asks
  for a rational witness `(a, q)` (`0 < q`) with `q ≤ 8 * ((a * w i) % q) ≤ 7 * q`.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1

/-- Exact rational-time `UnitAddCircle` distance bridge and prime-multiplicity caps at `2, 3, 5, 7`. -/
def H1 : Prop :=
  (∀ (w : Fin 7 → ℕ) (a q : ℕ), 0 < q →
    (∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ)) ∧
  (∀ (w : Fin 7 → ℕ),
    (∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ S : Finset (Fin 7), S.card = 5 → ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ p ∣ S.gcd w) →
    (∀ S : Finset (Fin 7), S.card = 4 → ∀ p : ℕ, Nat.Prime p → 7 ≤ p → ¬ p ∣ S.gcd w) →
    (Finset.univ.filter fun i : Fin 7 => 2 ∣ w i).card ≤ 5 ∧
    (Finset.univ.filter fun i : Fin 7 => 3 ∣ w i).card ≤ 4 ∧
    (Finset.univ.filter fun i : Fin 7 => 5 ∣ w i).card ≤ 4 ∧
    (Finset.univ.filter fun i : Fin 7 => 7 ∣ w i).card ≤ 3)

/-- Purely discrete 8-runner Lonely Runner core equipped with prime-multiplicity caps and all
small-denominator (`1 ≤ q ≤ 24`) rational covering constraints. -/
def H2 : Prop :=
  ∀ (w : Fin 7 → ℕ),
    (∀ i : Fin 7, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ S : Finset (Fin 7), S.card = 5 → ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ p ∣ S.gcd w) →
    (∀ S : Finset (Fin 7), S.card = 4 → ∀ p : ℕ, Nat.Prime p → 7 ≤ p → ¬ p ∣ S.gcd w) →
    (∀ d : ℕ, 1 ≤ d → d ≤ 8 → ∃ i : Fin 7, d ∣ w i) →
    w 6 < 7 * w 5 →
    (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ 6 * w j < 14 * w i) →
    (Finset.univ.filter fun i : Fin 7 => 2 ∣ w i).card ≤ 5 →
    (Finset.univ.filter fun i : Fin 7 => 3 ∣ w i).card ≤ 4 →
    (Finset.univ.filter fun i : Fin 7 => 5 ∣ w i).card ≤ 4 →
    (Finset.univ.filter fun i : Fin 7 => 7 ∣ w i).card ≤ 3 →
    (∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
      ∃ i : Fin 7, 8 * ((a * w i) % q) < q ∨ 7 * q < 8 * ((a * w i) % q)) →
    ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.H3 := by
  intro h1 h2 w hpos hmono hgcd herase h5 h4 hdvd htop hlac
  obtain ⟨hrat, hcaps⟩ := h1
  by_cases hsmall : ∃ q : ℕ, 1 ≤ q ∧ q ≤ 24 ∧ ∃ a : ℕ,
      ∀ i : Fin 7, q ≤ 8 * ((a * w i) % q) ∧ 8 * ((a * w i) % q) ≤ 7 * q
  · obtain ⟨q, hq1, _, a, ha⟩ := hsmall
    exact hrat w a q (by omega) ha
  · have hcov : ∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
        ∃ i : Fin 7, 8 * ((a * w i) % q) < q ∨ 7 * q < 8 * ((a * w i) % q) := by
      intro q hq1 hq24 a
      by_contra hno
      apply hsmall
      refine ⟨q, hq1, hq24, a, fun i => ?_⟩
      by_contra hbad
      apply hno
      exact ⟨i, by omega⟩
    obtain ⟨hc2, hc3, hc5, hc7⟩ := hcaps w herase h5 h4
    obtain ⟨a, q, hq, ha⟩ := h2 w hpos hmono hgcd herase h5 h4 hdvd htop hlac
      hc2 hc3 hc5 hc7 hcov
    exact hrat w a q hq ha

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1
