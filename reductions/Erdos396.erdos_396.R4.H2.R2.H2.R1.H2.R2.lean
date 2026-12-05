import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-! Combine density bounds at the scale T = Y² with a reciprocal-square tail estimate. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2

open Finset
open scoped Classical BigOperators

/-- A positive proportion of windows are smooth at the square-root scale
along an unbounded sequence of cutoffs. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ B L : ℕ, k + 2 ≤ B → ∃ Y ≥ L,
    let M := B.factorial ^ (k + 1)
    Y ^ 2 ≤ A * ((range (Y ^ 2)).filter fun t =>
      ∀ i ≤ k, ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ≤ Y).card

/-- Among smooth windows a positive fraction survive the digit conditions.
The threshold may depend on the fixed progression. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ B : ℕ, k + 2 ≤ B → ∃ L : ℕ, ∀ Y ≥ L,
    let M := B.factorial ^ (k + 1)
    let S := (range (Y ^ 2)).filter fun t =>
      ∀ i ≤ k, ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ≤ Y
    S.card ≤ D * (S.filter fun t =>
      let n := M * (t + 1) - 1
      ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p →
        ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)).card

/-- The reciprocal-square tail and the endpoint errors together cost
an arbitrarily small fraction at this scale. -/
def H3 : Prop :=
  ∀ k C : ℕ, ∃ B ≥ k + 2, ∃ L ≥ B, ∀ Y ≥ L,
    C * ((k + 1) * ∑ p ∈ (Ioc B Y).filter Nat.Prime, (Y ^ 2 / p ^ 2 + 1)) < Y ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H2 := by
  intro hs hd hb k
  obtain ⟨A, ha⟩ := hs k
  obtain ⟨D, hD⟩ := hd k
  obtain ⟨B, hB, L, hL, hcost⟩ := hb k (A * D)
  obtain ⟨J, hj⟩ := hD B hB
  obtain ⟨Y, hY, hmass⟩ := ha B (max L J) hB
  have hYL := (le_max_left L J).trans hY
  have hYJ := (le_max_right L J).trans hY
  refine ⟨B, Y, Y ^ 2, hB, hL.trans hYL, ?_⟩
  have h := (hcost Y hYL).trans_le (hmass.trans (Nat.mul_le_mul_left A (hj Y hYJ)))
  rw [← Nat.mul_assoc A D] at h
  apply lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left h)
  apply card_le_card
  intro t ht
  simp only [mem_filter] at ht ⊢
  obtain ⟨⟨ht, hsmooth⟩, hdigit⟩ := ht
  exact ⟨ht, fun i hi p hp hlarge => ⟨hsmooth i hi p hp, hdigit i hi p hp hlarge⟩⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2
