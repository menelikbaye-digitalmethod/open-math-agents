import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Two-adic budget for the prime set S

Reduction of the step `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R2.H1`.

`H1` (proved in a companion pull request) is the two-adic budget lemma: if `0 < a`, `c` is odd,
every `s ∈ S` is a prime not dividing `2 ^ a * c`, and `u * ∏ (1 + s) = 2 * (2 ^ a * c) * ∏ s`
for some `u`, then `S.card ≤ a + 1`. Each `s ∈ S` is odd, so `2 ^ S.card` divides
`∏ (1 + s)`, while the right side is `2 ^ (a + 1)` times an odd number.

`H2` is the step itself with the extra premise `S.card ≤ a + 1`; `main` discharges that premise
with `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R1

open ArithmeticFunction Finset
open scoped Classical

def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →
    (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,
    u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let B := max 3 c
      let L := (Finset.Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ r ∈ L, ¬r ∣ 1+p
      let g := fun p : ℕ => ((S.filter clean).filter (fun r => r ∣ 1+p)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      S.card ≤ a + 1 →
      (∀ p ∈ S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r ∈ S.filter (fun r => r ∣ 1+p),r) ∧ ∀ r ∈ S, r ∣ 1+p → B < r) →
      (∑ p ∈ S.filter (fun p => clean p ∧ 3 ≤ g p), g p) ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 c hc hc2 
  obtain ⟨N, hB⟩ := h2 c hc hc2 
  refine ⟨N, fun a S => ?_⟩
  intro l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 x4
  exact hB a S x0 x1 x2 x3 x4 (h1 a c S (by omega) hc x3 _ x4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R1
