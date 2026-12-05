import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1 of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1
-- Credit: @Salofe

/-!
# Erdős 1052: the retained support is controlled by the power of 2

The step fixes a retained product `c` of repeated odd prime powers and asks for one bound `K`:
either the support outside the omitted repeated components (the prime 2, the simple odd primes
and the retained repeated primes) has at most `K` primes, or some omitted repeated component is
at most `K`.

* `H1` (a structural inequality, the 2-adic count of Subbarao and Warren): if `n = 2^a m` with
  `m` odd is unitary perfect, then `m` has at most `a + 1` distinct prime factors. Indeed
  `∏ (1 + p ^ a_p) = 2 n` over the primes of `n`, each odd prime contributes an even factor
  `1 + p ^ a_p`, and the 2-adic valuation of `2 n` is `a + 1`. The bound is attained by `90`.
* `H2` (the open core): the step restricted to the solutions whose exponent of 2 exceeds `K`.
  For a fixed retained product `c`, a large power of 2 must force a few retained primes or a
  small omitted repeated component.

By `H1`, a solution with exponent of 2 at most `K` has at most `K + 2` prime factors, so the
bound `K + 2` works for every solution. `H2` is the step restricted to a subfamily of
solutions, so it is not stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1

-- Subbarao and Warren: the odd part of a unitary perfect number 2^a m has at most a + 1
-- distinct prime factors (2-adic valuation of the unitary divisor sum).
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ n.factorization 2 + 1

-- The open core: the step for the solutions with exponent of 2 above K.
def H2 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    K < n.factorization 2 →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (n.primeFactors \ (R \ U)).card ≤ K ∨
        ∃ p ∈ R \ U, p ^ n.factorization p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1.H1 := by
  intro hcount hcore c
  obtain ⟨K, hK⟩ := hcore c
  refine ⟨K + 2, ?_⟩
  intro n hn hs
  dsimp only
  intro U hU hprod hpre hne
  by_cases ha : K < n.factorization 2
  · rcases hK n hn hs ha U hU hprod hpre hne with h | ⟨p, hp, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨p, hp, by omega⟩
  · left
    have h1 := hcount n hn
    have h3 := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ≠ 2)
    have h4 : (n.primeFactors.filter (fun p => ¬ p ≠ 2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [Finset.mem_filter, not_not] at hx hy
      omega
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1
-- Re-run after the statement or reduction merged upstream.
