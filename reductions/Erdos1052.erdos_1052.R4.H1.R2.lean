import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H1.R2 of step Erdos1052.erdos_1052.R4.H1
-- Credit: @thehimalayanleo

/-!
# Odd prime count versus the 2-adic valuation

Step `R4.H1` asks for a uniform bound on the simple odd primes of a unitary perfect number.
For a unitary perfect `n` the balance equation `∏_{p^a ∥ n} (1 + p ^ a) = 2 n` holds, and every
odd prime `p` contributes an even factor `1 + p ^ a`. Comparing powers of `2` gives
`#(odd primes of n) ≤ v_2(n) + 1`. This splits the step into:
- `H1`: that counting inequality, for every unitary perfect `n`;
- `H2`: the open core, a uniform bound on `v_2(n)` (the same statement as step `R3.H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2

/-- A unitary perfect number has at most `v_2(n) + 1` distinct odd prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1

/-- The exponent of `2` in a unitary perfect number is uniformly bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H1 := by
  rintro h1 ⟨A, hA⟩
  refine ⟨A + 1, fun n hn => ?_⟩
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have h1n := h1 n hn
  have hAn := hA n hn
  have hcard := Finset.card_le_card hsub
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2
