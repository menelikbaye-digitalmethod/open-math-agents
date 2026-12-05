import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H2` to:

1. `H1`: the 2-adic budget of the balance equation: with `d` odd, `1 ≤ a`, `k ≤ a` and odd primes `p ∈ T`, `(2 ^ a + 1) * ∏ (1 + p) = 2 ^ (a + 1 - k) * d * ∏ p` forces `∑ v₂(1 + p) = a + 1 - k` (take 2-adic valuations; `2 ^ a + 1`, `d` and `∏ p` are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1

open scoped Classical

/-- The 2-adic budget of the balance equation `(2 ^ a + 1) * ∏ (1 + p) = 2 ^ (a + 1 - k) * d * ∏ p`. -/
def H1 : Prop :=
  ∀ d k a : ℕ, ∀ T : Finset ℕ, Odd d → 1 ≤ a → k ≤ a → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
    (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
    ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k

/-- The step with the 2-adic budget identity as an additional premise. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, T.filter (fun r => r ∣ p + 1) = {q} → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3.H2 := by
  intro h1 h2 d k hd h1d hdk hkd hcard hnA
  obtain ⟨M, hM⟩ := h2 d k hd h1d hdk hkd hcard hnA
  refine ⟨M, fun a ha T hT hbal => hM a ha T hT hbal (h1 d k a T hd ?_ ?_ hT hbal)⟩
  · exact le_trans (by norm_num) (le_of_max_le_left ha)
  · exact le_of_max_le_right ha

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R1
