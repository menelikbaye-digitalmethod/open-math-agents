import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R2.H1` to:

1. `H1`: the 2-adic budget of the balance equation: with `q` odd, `a ≥ 1` and odd primes
   `p ∈ S`, `(1 + 2 ^ a) * (1 + q ^ e) * ∏ (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p` forces
   `v₂(1 + q ^ e) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `1 + 2 ^ a`, `q ^ e` and `∏ p`
   are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1

/-- The 2-adic budget of the balance equation
`(1 + 2 ^ a) * (1 + q ^ e) * ∏ (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p`. -/
def H1 : Prop :=
  ∀ q e a : ℕ, ∀ S : Finset ℕ, Odd q → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1

/-- The step with the 2-adic budget identity as an additional premise. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q^e ≠ 9 → (q % 3 ≠ 2 ∨ Even e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ p ∈ S, (1+p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 q e hq hq2 he h9 hmod
  obtain ⟨V, hV⟩ := h2 q e hq hq2 he h9 hmod
  exact ⟨V, fun a S h5 h4 hsub hpr hbal => hV a S h5 h4 hsub hpr hbal
    (h1 q e a S (hq.odd_of_ne_two hq2) (by omega) (fun p hp => ⟨(hpr p hp).1, by rintro rfl; exact (hpr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)⟩) hbal)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1
