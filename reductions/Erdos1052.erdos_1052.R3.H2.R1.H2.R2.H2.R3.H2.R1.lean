import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the odd part: seven and eight prime factors excluded, nine or more open

The step asks for a bound `M` on the odd part `n / 2 ^ v_2(n)` of every unitary perfect number
with at least seven distinct prime factors. Write the unitary prime-power parts of a unitary
perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect
  number has seven or eight distinct prime factors. It is a finite statement: sorted pairwise
  coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are enumerated by a bounded search. Two facts
  keep the search small. A prime dividing a chosen part cannot divide `∏ (1 + q_i)` more often
  than it divides `2 ∏ q_i`, because the other parts are coprime to it. And exactly one part
  is even, so it is a power of `2`.
* `H2` (the open core): the same bound on the odd part for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger. Such a
  bound would give finiteness of these numbers, which is open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1

/-- No unitary perfect number has seven or eight distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → False

/-- The open core: bounded odd part once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2
  obtain ⟨M, hM⟩ := h2
  refine ⟨M, fun n hn hc => hM n hn ?_⟩
  by_contra hlt
  exact h1 n hn hc (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1
-- Re-run after the statement or reduction merged upstream.
