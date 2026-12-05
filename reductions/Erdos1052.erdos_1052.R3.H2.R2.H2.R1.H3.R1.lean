import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1 of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3
-- Credit: @Salofe

/-!
# Erdős 1052: the mod 4 sharpening of the 2-adic count

The step asks for a bound on the number of distinct prime factors of unitary perfect numbers `n`,
that is of the `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

Call an odd prime `p` exactly dividing `n` to the power `q = p ^ e` of type `B` when `q % 4 = 3`
(so `p % 4 = 3` and `e` odd), and of type `A` otherwise. Every factor `1 + q` of an odd component
is even, and it is divisible by `4` when `p` has type `B`.

* `H1` (a structural inequality, sharpening the count `ω(n) ≤ v₂(n) + 2`): for every unitary
  perfect `n`, the number of odd prime factors plus the number of type `B` primes is at most
  `v₂(n) + 1`. Reason: `2 ^ (#odd + #B)` divides `∏ (1 + q)` over the odd components, which
  divides `2 n`, whose exponent of `2` is `v₂(n) + 1`.
* `H2` (the open core in relative form): the exponent of `2` in a unitary perfect number exceeds
  its number of type `B` primes by a bounded amount.

Given both, `#A + 2 #B ≤ v₂(n) + 1 ≤ K + 1 + #B`, so `n` has at most `K + 1` odd prime factors.
`H2` is not stronger than the step: a bound on the number of prime factors makes the set of
unitary perfect numbers finite (the step `Erdos1052.erdos_1052.R3.H2.R2.H1`), hence bounds
`v₂(n)` and therefore `v₂(n) - #B`; this implication is checked below
(`rel1052_H2_of_bound`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1

/-- For every unitary perfect `n`: (number of odd prime factors) + (number of primes `p` with
`p ^ e % 4 = 3`, `e` the exponent of `p` in `n`) is at most `v₂(n) + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card
      + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card
      ≤ n.factorization 2 + 1

/-- The open core: `v₂(n)` exceeds the number of primes `p` with `p ^ e % 4 = 3` by a bounded
amount, over all unitary perfect `n`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 ≤ K + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card

theorem rel1052_card_le_odd (n : ℕ) :
    n.primeFactors.card ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ≠ 2)
  have h2 : (n.primeFactors.filter (fun p => ¬ p ≠ 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter, not_not] at ha hb
    rw [ha.2, hb.2]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 _ _
  obtain ⟨K, hK⟩ := h2
  refine ⟨K + 2, fun n hn => ?_⟩
  have a1 := h1 n hn
  have a2 := hK n hn
  have a3 := rel1052_card_le_odd n
  omega

/-- `H2` follows from the step together with the finiteness step
`Erdos1052.erdos_1052.R3.H2.R2.H1`, so `H2` is not stronger than the step. -/
theorem rel1052_H2_of_bound (hfin : OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H1)
    (hb : ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K) : H2 := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨F, hF⟩ := (hfin K).exists_finset
  refine ⟨F.sup (fun n => n.factorization 2), fun n hn => ?_⟩
  have hmem : n ∈ F := (hF n).mpr ⟨hn, hK n hn⟩
  exact (Finset.le_sup (f := fun n => n.factorization 2) hmem).trans (Nat.le_add_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1
-- Re-run after the statement or reduction merged upstream.
