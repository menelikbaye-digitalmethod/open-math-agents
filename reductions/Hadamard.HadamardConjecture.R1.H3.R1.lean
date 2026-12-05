import OMAReductions.R_Hadamard_HadamardConjecture_R1
import Mathlib

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

/-!
# Hadamard order `4k`: Goethals–Seidel array, two small cores, and the rest

Goethals and Seidel (1970) build a Hadamard matrix of order `4k` from four
`±1` sequences on `ZMod k` whose autocorrelations sum to `4k` at lag `0` and to `0`
elsewhere. The first two odd orders not reached by either Paley construction are
`k = 23` (order 92, Baumert–Golomb–Hall 1962) and `k = 29` (order 116).
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1

open Matrix Hadamard
open scoped BigOperators

/-- Goethals–Seidel array (1970): four `±1` sequences with trivial joint autocorrelation
give a Hadamard matrix of order `4k`. -/
def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k],
    (∃ a b c d : ZMod k → ℝ,
      (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
            c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ t : ZMod k,
        (∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
          if t = 0 then (4 * k : ℝ) else 0) →
    ∃ M, IsHadamard' (n := 4 * k) M

/-- Explicit Goethals–Seidel / Williamson quadruples on `ZMod 23` and `ZMod 29`. -/
def H2 : Prop :=
  (∃ a b c d : ZMod 23 → ℝ,
    (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
          c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
    ∀ t : ZMod 23,
      (∑ x : ZMod 23, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * 23 : ℝ) else 0) ∧
  (∃ a b c d : ZMod 29 → ℝ,
    (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
          c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
    ∀ t : ZMod 29,
      (∑ x : ZMod 29, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * 29 : ℝ) else 0)

/-- Odd orders other than `23` and `29` that neither Paley construction covers. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    ∃ M, IsHadamard' (n := 4 * k) M

theorem main : H1 → H2 → H3 → OMA.R_Hadamard_HadamardConjecture_R1.H3 := by
  intro hGS hquad hrest k hk h4 h2pow
  by_cases h23 : k = 23
  · subst h23
    exact @hGS 23 ⟨by decide⟩ hquad.1
  · by_cases h29 : k = 29
    · subst h29
      exact @hGS 29 ⟨by decide⟩ hquad.2
    · exact hrest k hk h23 h29 h4 h2pow

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1
