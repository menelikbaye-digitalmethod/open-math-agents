import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2 with seven or more prime factors: fixed `k` is finite

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors, that is every `n` with `∏ (1 + q) = 2 n` over the prime
powers `q` exactly dividing `n`.

* `H1` (the theorem of Subbarao and Warren, 1966): for every `k` only finitely many unitary
  perfect numbers have exactly `k` distinct prime factors. Reason: the unitary prime-power
  parts `q_1 < ... < q_k` satisfy `∏ (1 + 1 / q_i) = 2`; the smallest part is below `2 ^ k`
  because `2 ≤ (1 + 1 / q_1) ^ k ≤ 1 + (2 ^ k - 1) / q_1`, and for each choice of it the remaining
  `k - 1` parts solve the same kind of equation with a new right-hand side, so induction on
  `k` leaves finitely many tuples, and `n` is the product of its parts.
* `H2` (the open core): the number of distinct prime factors of a unitary perfect number with
  at least seven of them is bounded. It is not stronger than the step: if `2 ^ a` exactly
  divides a unitary perfect number `n`, then each of the odd prime-power parts `q` makes
  `1 + q` even, and these factors divide `2 n`, so `n` has at most `a + 2` distinct prime
  factors; a bound on `a` therefore bounds their number. With `H1` the converse holds, so `H2`
  is the step in the language of prime-factor counts. All five known unitary perfect numbers
  have at most twelve prime factors; whether there are infinitely many is open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2

/-- Subbarao and Warren: finitely many unitary perfect numbers with exactly `k` distinct prime
factors, for every `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite

/-- The open core: the number of distinct prime factors of unitary perfect numbers with at
least seven of them is bounded. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  have hfin : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 7 ≤ n.primeFactors.card}.Finite := by
    apply (Set.Finite.biUnion (Set.finite_le_nat K) (fun k _ => h1 k)).subset
    rintro n ⟨hn, h7⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n.primeFactors.card, hK n hn h7, hn, rfl⟩
  obtain ⟨A, hA⟩ := (hfin.image (fun n => padicValNat 2 n)).bddAbove
  exact ⟨A, fun n hn h7 => hA ⟨n, ⟨hn, h7⟩, rfl⟩⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2
-- Re-run after the statement or reduction merged upstream.
