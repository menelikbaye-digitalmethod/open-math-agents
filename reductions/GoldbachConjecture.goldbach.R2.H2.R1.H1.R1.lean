import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

-- Reduction GoldbachConjecture.goldbach.R2.H2.R1.H1.R1 of step GoldbachConjecture.goldbach.R2.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Positive-Term Squarefree-Parity Reduction of the Goldbach Singular Series (`GoldbachConjecture`)

Eliminates `ArithmeticFunction.moebius`, `Even n`, `d = 1`, non-squarefree `d`, and unary minus
from `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1`: writing `n = 2 * m` (`25000 < m`),
discarding `d = 1` (`log 1 = 0`) and non-squarefree `d` (`μ(d) = 0`), and splitting squarefree
coprime divisors by the parity of `ArithmeticFunction.cardFactors d` reduces `1 < -∑ μ(d) log d / φ(d)`
equivalently to comparing the positive odd-parity and even-parity sums.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1

def H1 : Prop :=
  (∀ m : ℕ, 25000 < m →
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) →
  (∀ n : ℕ, 50000 < n → Even n →
    (1 : ℝ) <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)))

def H2 : Prop :=
  ∀ m : ℕ, 25000 < m →
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
