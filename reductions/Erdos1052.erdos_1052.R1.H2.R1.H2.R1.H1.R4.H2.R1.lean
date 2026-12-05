import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4


/-!
# Reduction of step `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R4.H2`: large-`n` tail with its own constants, plus the finite prefix

The target is step `H2` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R4`: a single tuple of natural-number constants bounds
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

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_primeFactors_le)
open Filter in

/-- The large-`n` tail, with the constants attached to it. -/
def H1 : Prop :=
  ∃ N₁ : ℕ,
    ∃ A : ℕ,
      ∀ n : ℕ,
      N₁ ≤ n →
      Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    let mult := fun p : ℕ => 2 ^ padicValNat 2 (p+1)
    let pred := fun p : ℕ => (p+1) / mult p
    (P.filter (fun p => pred p ∈ P ∧ mult (pred p) < mult p)).card ≤ A

/-- The finite prefix `n < N₁`, with one constant tuple covering all of it. -/
def H2 : Prop :=
  ∀ N₁ : ℕ,
    ∃ A : ℕ,
      ∀ n : ℕ,
      n < N₁ →
      Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    let mult := fun p : ℕ => 2 ^ padicValNat 2 (p+1)
    let pred := fun p : ℕ => (p+1) / mult p
    (P.filter (fun p => pred p ∈ P ∧ mult (pred p) < mult p)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4.H2 := by
  intro h1 h2
  obtain ⟨N₁, A₁, htail⟩ := h1
  obtain ⟨A₂, hsmall⟩ := h2 N₁
  refine ⟨max A₁ A₂, ?_⟩
  intro n
  intro v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  by_cases hN : N₁ ≤ n
  · 
    exact le_trans (htail n hN v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) (le_max_left A₁ A₂)
  · have hlt : n < N₁ := Nat.lt_of_not_le hN
    
    exact le_trans (hsmall n hlt v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) (le_max_right A₁ A₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4_H2_R1
