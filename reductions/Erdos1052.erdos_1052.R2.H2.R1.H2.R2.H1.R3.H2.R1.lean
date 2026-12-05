import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H2` to:

1. `H1`: the 2-adic budget of the balance equation: with `b = 2 ^ a * c`, `c` odd, `a ≥ 1` and
   primes `p ∈ S` not dividing `b`, `u * ∏ (1 + p) = 2 b * ∏ p` forces
   `v₂(u) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `c` and `∏ p` are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1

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
    c.primeFactors.card = 1 → c ≠ 9 →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ r ∈ c.primeFactors,
        (S.filter (fun p => ¬ r ∣ 1 + p ∧ ordCompl[2] (1 + p) ≠ 1 ∧
          (ordCompl[2] (1 + p)).minFac ∈ S ∧
          2 * (ordCompl[2] (1 + p)).minFac ≤ 1 + p ∧
          ∀ s ∈ S.erase p, ¬ (ordCompl[2] (1 + p)).minFac ∣ 1 + s)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 c hp1 hp2 hp3 hp4
  obtain ⟨M, hB⟩ := h2 c hp1 hp2 hp3 hp4
  refine ⟨M, fun a S => ?_⟩
  intro b u hq0 hq1 hq2 hq3 hq4
  exact hB a S hq0 hq1 hq2 hq3 hq4 (h1 c a S hp1 (by omega) hq3 hq4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R1
