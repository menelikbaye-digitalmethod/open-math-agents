import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Two-adic budget for the prime set S

Reduction of the step `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2`.

`H1` (proved in a companion pull request) is the two-adic budget lemma: if `0 < a`, `c` is odd,
every `s ∈ S` is a prime not dividing `2 ^ a * c`, and `u * ∏ (1 + s) = 2 * (2 ^ a * c) * ∏ s`
for some `u`, then `S.card ≤ a + 1`. Each `s ∈ S` is odd, so `2 ^ S.card` divides
`∏ (1 + s)`, while the right side is `2 ^ (a + 1)` times an odd number.

`H2` is the step itself with the extra premise `S.card ≤ a + 1`; `main` discharges that premise
with `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Nat Finset
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →
    (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,
    u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    S.card ≤ a + 1 →
    ∀ q ∈ S, q ∣ 2^a+1 →
    (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
    let d := orderOf (2 : ZMod q)/2
    ∀ ell j z : ℕ, ell.Prime → ell≤M → 2≤j → max c 2≤ell^j → ell^j∣a/d →
      z∈S → z≠q → z∣2^a+1 → ¬z∣1+q → orderOf (-(2^d : ZMod z))=ell^j →
      min (min p r) z ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hc hc2 M
  obtain ⟨B, hB⟩ := h2 c hc hc2 M
  refine ⟨B, fun a S => ?_⟩
  intro l0 l1 x0 x1 x2 x3 x4
  exact hB a S x0 x1 x2 x3 x4 (h1 a c S (by omega) hc x3 _ x4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
