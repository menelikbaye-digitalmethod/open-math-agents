import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# The 2-adic exponent is below the odd part (`Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `a < n / 2 ^ a`.
From the balance equation `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`, `n` is even and
the odd factor `2 ^ a + 1` divides the odd part `n / 2 ^ a`, so `a < 2 ^ a < 2 ^ a + 1 ≤ n / 2 ^ a`.

`H2` is the step `R2.H1.R1.H2.R2.H2.R1.H2.R1.H2` with the bound `a < n / 2 ^ a` as an additional premise on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- The 2-adic exponent of a unitary perfect number is smaller than its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n < n / 2 ^ padicValNat 2 n

/-- The step with the bound on the 2-adic exponent as a premise. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n hn => hB n hn (h1 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
