import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2` to:

1. `H1`: the 2-adic budget of the balance equation: with `q` odd, `a ≥ 1` and odd primes
   `p ∈ S`, `(1 + 2 ^ a) * (1 + q ^ e) * ∏ (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p` forces
   `v₂(1 + q ^ e) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `1 + 2 ^ a`, `q ^ e` and `∏ p`
   are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

/-- The 2-adic budget of the balance equation
`(1 + 2 ^ a) * (1 + q ^ e) * ∏ (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p`. -/
def H1 : Prop :=
  ∀ q e a : ℕ, ∀ S : Finset ℕ, Odd q → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1

/-- The step with the 2-adic budget identity as an additional premise. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (q % 3 = 2 → Even a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      (S.filter (fun p => ¬ p ∣ 1 + 2^a)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 q e hq hq2 he hodd hdvd hsq
  obtain ⟨K, hK⟩ := h2 q e hq hq2 he hodd hdvd hsq
  exact ⟨K, fun a S h5 h3 hr1 hr2 h4 hsub hpr hc1 hc2 hbal => hK a S h5 h3 hr1 hr2 h4 hsub hpr hc1 hc2 hbal
    (h1 q e a S (hq.odd_of_ne_two hq2) (by omega) (fun p hp => ⟨(hpr p hp).1, (hpr p hp).2.1⟩) hbal)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R2
