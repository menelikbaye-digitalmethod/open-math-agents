import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1
import Mathlib

/-!
# The 2-adic balance split by residues modulo 4

Reduces `Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H2` (`v₂(n)` exceeds the number of type `B`
primes, those with `p ^ e % 4 = 3`, by a bounded amount over unitary perfect `n`) to:

1. `H1` (exact 2-adic balance modulo 4): for every unitary perfect `n`,
   `v₂(n) + 1 = #A + ∑_{p ∈ B} v₂(1 + p ^ e)`, where `A` is the set of odd primes with
   `p ^ e % 4 = 1`. Reason: taking 2-adic valuations in `∏ (1 + p ^ e) = 2 n` gives
   `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd components (`1 + 2 ^ e` is odd), and a type `A`
   component contributes exactly `1` because `1 + p ^ e ≡ 2 (mod 4)`.
2. `H2` (the core in exact form): `#A + ∑_{p ∈ B} v₂(1 + p ^ e) ≤ K + 1 + #B` for some uniform `K`,
   that is, the type `B` components carry a bounded 2-adic excess beyond one each, up to the
   type `A` count.

`main` combines the identity with the bound by linear arithmetic.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1

/-- Exact 2-adic balance of a unitary perfect number, split by residues of `p ^ e` modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 + 1 =
      ((n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p % 4 = 1)).card
        + ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3),
            (1 + p ^ n.factorization p).factorization 2

/-- The type `B` components carry a uniformly bounded 2-adic excess. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p % 4 = 1)).card
        + ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3),
            (1 + p ^ n.factorization p).factorization 2
      ≤ K + 1 + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn => ?_⟩
  have e1 := h1 n hn
  have e2 := hK n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1
