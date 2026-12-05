import OMAReductions.R_oeis_a366274_R1_H1_R1

-- Reduction oeis-a366274.R1.H1.R1.H2.R1 of step oeis-a366274.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free Cubic-Log Reduction of Dusart's Prime-Counting Lower Bound (`oeis-a366274`)

Eliminates all nested divisions by `Real.log x` from `OMA.R_oeis_a366274_R1_H1_R1.H2`,
reducing `(x : ℝ) / Real.log x * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2) ≤ Nat.primeCounting x`
for `88784 ≤ x` equivalently to the polynomial inequality in `Real.log x`:
`(x : ℝ) * ((Real.log x) ^ 2 + Real.log x + 2) ≤ (Nat.primeCounting x : ℝ) * (Real.log x) ^ 3`.
-/

namespace OMA.R_oeis_a366274_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ x : ℕ, 88784 ≤ x →
    (x : ℝ) * ((Real.log x) ^ 2 + Real.log x + 2) ≤
      (Nat.primeCounting x : ℝ) * (Real.log x) ^ 3) →
  (∀ x : ℕ, 88784 ≤ x →
    (x : ℝ) / Real.log x * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2) ≤
      (Nat.primeCounting x : ℝ))

def H2 : Prop :=
  ∀ x : ℕ, 88784 ≤ x →
    (x : ℝ) * ((Real.log x) ^ 2 + Real.log x + 2) ≤
      (Nat.primeCounting x : ℝ) * (Real.log x) ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a366274_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a366274_R1_H1_R1_H2_R1
