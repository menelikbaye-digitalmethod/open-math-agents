import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3
import Mathlib

/-!
# Two-adic budget for the prime set S

Reduction of the step `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H3`.

`H1` (proved in a companion pull request) is the two-adic budget lemma: if `0 < a`, `c` is odd,
every `s ∈ S` is a prime not dividing `2 ^ a * c`, and `u * ∏ (1 + s) = 2 * (2 ^ a * c) * ∏ s`
for some `u`, then `S.card ≤ a + 1`. Each `s ∈ S` is odd, so `2 ^ S.card` divides
`∏ (1 + s)`, while the right side is `2 ^ (a + 1)` times an odd number.

`H2` is the step itself with the extra premise `S.card ≤ a + 1`; `main` discharges that premise
with `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R4

open scoped BigOperators

def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →
    (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,
    u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card ≤ a + 1 →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      ∀ p ∈ S, ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H3 := by
  intro h1 h2 c hc hc2 y3 y4
  obtain ⟨L, hB⟩ := h2 c hc hc2 y3 y4
  refine ⟨L, fun a S => ?_⟩
  intro l0 l1 l2 x0 x1 x2 x3 x4
  exact hB a S x0 x1 x2 x3 x4 (h1 a c S (by omega) hc x3 _ x4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R4
