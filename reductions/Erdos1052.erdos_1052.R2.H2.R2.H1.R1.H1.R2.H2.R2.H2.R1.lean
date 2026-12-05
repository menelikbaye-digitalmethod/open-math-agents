import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Two-adic budget for the prime set S

Reduction of the step `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2.R2.H2`.

`H1` (proved in a companion pull request) is the two-adic budget lemma: if `0 < a`, `c` is odd,
every `s ∈ S` is a prime not dividing `2 ^ a * c`, and `u * ∏ (1 + s) = 2 * (2 ^ a * c) * ∏ s`
for some `u`, then `S.card ≤ a + 1`. Each `s ∈ S` is odd, so `2 ^ S.card` divides
`∏ (1 + s)`, while the right side is `2 ^ (a + 1)` times an odd number.

`H2` is the step itself with the extra premise `S.card ≤ a + 1`; `main` discharges that premise
with `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R2_H2_R1



def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →
    (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,
    u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      S.card ≤ a + 1 →
      2 ^ a + 1 ∣ c * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 c hc hc2 
  obtain ⟨B, hB⟩ := h2 c hc hc2 
  refine ⟨B, fun a S => ?_⟩
  intro l0 l1 x0 x1 x2 x3 x4
  exact hB a S x0 x1 x2 x3 x4 (h1 a c S (by omega) hc x3 _ x4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R2_H2_R1
