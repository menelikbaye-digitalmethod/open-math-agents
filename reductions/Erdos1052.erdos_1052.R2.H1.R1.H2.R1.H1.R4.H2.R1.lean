import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4


/-!
# Reduction of step `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R4.H2`: large-`n` tail with its own constants, plus the finite prefix

The target is step `H2` of reduction `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R4`: a single tuple of natural-number constants bounds
the conclusion for every `n` satisfying the stated hypotheses.

This reduction splits the statement at a threshold `N₁` in `n`:

* `H1` — **the large-`n` tail**: there is a threshold `N₁` and a tuple of constants such that for
  every `n ≥ N₁` the whole statement (hypotheses and conclusion) holds. This is where the
  mathematical content lives; the constants are chosen for the asymptotic range.
* `H2` — **the finite prefix `n < N₁`**: for every threshold a tuple of constants covers all
  `n < N₁`. Only finitely many `n` are involved, so this bookkeeping half is the easy one.

`main` merges the two constant tuples by taking coordinatewise maxima. Every constant of the step
occurs monotonically (a larger constant only makes `C ≤ …` easier to satisfy and `… ≤ C` easier
to prove), so the maximal tuple works in the tail (via `H1`) and in the prefix (via `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

/-- The large-`n` tail, with the constants attached to it. -/
def H1 : Prop :=
  ∃ N₁ : ℕ,
    ∃ K A : ℕ,
      ∀ n : ℕ,
      N₁ ≤ n →
      Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → 2 ≤ R.card → K ≤ n.factorization 2 →
      Nat.gcd c (∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1)) ≤ A

/-- The finite prefix `n < N₁`, with one constant tuple covering all of it. -/
def H2 : Prop :=
  ∀ N₁ : ℕ,
    ∃ K A : ℕ,
      ∀ n : ℕ,
      n < N₁ →
      Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → 2 ≤ R.card → K ≤ n.factorization 2 →
      Nat.gcd c (∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1)) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4.H2 := by
  intro h1 h2
  obtain ⟨N₁, K₁, A₁, htail⟩ := h1
  obtain ⟨K₂, A₂, hsmall⟩ := h2 N₁
  refine ⟨max K₁ K₂, max A₁ A₂, ?_⟩
  intro n
  intro v1 v2 v3 v4 v5 v6 v7
  by_cases hN : N₁ ≤ n
  · 
    have w7 : K₁ ≤ n.factorization 2 := le_trans (le_max_left K₁ K₂) v7
    exact le_trans (htail n hN v1 v5 v6 w7) (le_max_left A₁ A₂)
  · have hlt : n < N₁ := Nat.lt_of_not_le hN
    
    have w7 : K₂ ≤ n.factorization 2 := le_trans (le_max_right K₁ K₂) v7
    exact le_trans (hsmall n hlt v1 v5 v6 w7) (le_max_right A₁ A₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R4_H2_R1
