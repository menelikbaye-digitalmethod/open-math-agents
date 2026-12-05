import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: at most five prime factors bounded, six or more open

The node asks for a bound `A` on the exponent `a` of `2` in every unitary perfect number `n`
with at least four distinct prime factors, that is every `n` with `∏ (1 + q) = 2 n` over the
prime powers `q` exactly dividing `n`.

* `H1` (a Mertens-type product inequality, solid): a unitary perfect number with at most five
  distinct prime factors has `a ≤ 8`. Writing `n = 2 ^ a m` with `m` odd and dividing the equation
  by `n` gives `(1 + 2 ^ (-a)) ∏ (1 + 1 / q) = 2` over the at most four odd prime powers `q`. For
  four or fewer distinct odd primes the product is at most
  `(4 / 3) (6 / 5) (8 / 7) (12 / 11) = 768 / 385`, since every odd prime other than `3, 5, 7`
  is at least `11`; hence `1 + 2 ^ (-a) ≥ 770 / 768` and `2 ^ a ≤ 384`. (For instance `87360`
  has five prime factors and `a = 6`.)
* `H2` (the open core): the exponent of `2` is bounded on unitary perfect numbers with at least
  six distinct prime factors. The fifth known unitary perfect number has twelve; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1

/-- Unitary perfect numbers with at most five distinct prime factors have `2`-adic valuation at
most `8`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 5 → padicValNat 2 n ≤ 8

/-- The open core: bounded exponent of `2` once there are at least six prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H3
  intro _ _
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 8, fun n hn _ => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 6 with hc | hc
  · exact le_trans (h1 n hn (by omega)) (le_max_right _ _)
  · exact le_trans (hA n hn hc) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1
-- Re-run after the statement or reduction merged upstream.
