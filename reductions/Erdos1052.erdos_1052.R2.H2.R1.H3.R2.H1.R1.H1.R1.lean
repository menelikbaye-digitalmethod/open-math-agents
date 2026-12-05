import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H1` to:

1. `H1`: the 2-adic budget of the balance equation: with `b = 2 ^ a * c`, `c` odd, `a ≥ 1` and odd primes `p ∈ S` not dividing `b`, `u * ∏ (1 + p) = 2 b * ∏ p` forces `v₂(u) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `c` and `∏ p` are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1

/-- The 2-adic budget of the balance equation `u * ∏ (1 + p) = 2 b * ∏ p`, `b = 2 ^ a * c`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2
      + ∑ p ∈ S, (1 + p).factorization 2 = a + 1

/-- The step with the 2-adic budget identity as an additional premise. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      let V := S.filter (fun r => r % 8 = 7)
      ((S \ V).biUnion (fun p => V.filter (fun r => r ∣ 1+p))).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 c hc hsq h2c h91
  obtain ⟨M, hM⟩ := h2 c hc hsq h2c h91
  refine ⟨M, fun a S => ?_⟩
  intro b u h5 h4 hsub hpr hbal
  exact hM a S h5 h4 hsub hpr hbal (h1 c a S hc (by omega) hpr hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R1
