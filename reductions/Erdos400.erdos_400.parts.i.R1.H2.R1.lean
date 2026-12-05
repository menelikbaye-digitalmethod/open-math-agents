import OMAReductions.R_Erdos400_erdos_400_parts_i_R1

-- Reduction Erdos400.erdos_400.parts.i.R1.H2.R1 of step Erdos400.erdos_400.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Integer-Sum Reduction of Erdős Problem 400 Part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos400_erdos_400_parts_i_R1.H2` completely out of `Tendsto`, `𝓝 0`,
`Filter.atTop`, and division `/`, and pulls the sum of obstructed-level counts inside `ℕ`,
giving `(m : ℝ) * ((∑ n ∈ Icc 1 x, losses n : ℕ) : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ)`
for all `m ≥ 1` and all `x ≥ X` (`2 ≤ X`).
-/

namespace OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1

open Nat Finset Filter
open scoped Asymptotics Topology Classical

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k →
    let candidate (n t : ℕ) (a : Fin k → ℕ) : Prop :=
      (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
        (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p
    let levels (n : ℕ) := (Icc 1 (k * n)).filter fun t => ∃ a, candidate n t a
    let obstructed (n t : ℕ) := ∀ a, candidate n t a →
      ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p + (∑ i, a i % p) ≤ n % p + t
    let losses (n : ℕ) := ((levels n).filter (obstructed n)).card
    ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 ≤ X ∧ ∀ x : ℕ, X ≤ x →
      (m : ℝ) * ((∑ n ∈ Icc 1 x, losses n : ℕ) : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ)) →
  (
    ∀ k : ℕ, 2 ≤ k →
      let candidate (n t : ℕ) (a : Fin k → ℕ) : Prop :=
        (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
        ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
          (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p
      let levels (n : ℕ) := (Icc 1 (k * n)).filter fun t => ∃ a, candidate n t a
      let obstructed (n t : ℕ) := ∀ a, candidate n t a →
        ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p + (∑ i, a i % p) ≤ n % p + t
      let losses (n : ℕ) := ((levels n).filter (obstructed n)).card
      Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x, (losses n : ℝ)) / (x * Real.log x))
        atTop (𝓝 0)
  )

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let candidate (n t : ℕ) (a : Fin k → ℕ) : Prop :=
      (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
        (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p
    let levels (n : ℕ) := (Icc 1 (k * n)).filter fun t => ∃ a, candidate n t a
    let obstructed (n t : ℕ) := ∀ a, candidate n t a →
      ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p + (∑ i, a i % p) ≤ n % p + t
    let losses (n : ℕ) := ((levels n).filter (obstructed n)).card
    ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 ≤ X ∧ ∀ x : ℕ, X ≤ x →
      (m : ℝ) * ((∑ n ∈ Icc 1 x, losses n : ℕ) : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1
