import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Square-Root Boundary Elimination and Kummer Carry Reduction

This reduction splits the carry-density hypothesis into two parts:

1. `H1`: Kummer's carry criterion for central binomial coefficients, asserting
   that any prime `p` dividing `Nat.centralBinom n` forces a base-`p` carry at
   some position `j ≥ 1`.

2. `H2`: the remaining positive-density hypothesis split cleanly into
   square-root smoothness (`p ^ 2 ≤ 2 * n`) and interior central-binomial
   divisibility (`p ^ 2 ≤ n → p ∣ Nat.centralBinom n`) on `Nat.descFactorial`.
   Primes in the boundary band `n < p ^ 2 ≤ 2 * n` are discharged automatically
   at `j = 2` inside `main`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2

open Finset
open scoped Classical

private lemma dvd_descFactorial_of_dvd_sub {n k p i : ℕ} (hi : i ≤ k) (hpi : p ∣ n - i) :
    p ∣ n.descFactorial (k + 1) := by
  rw [Nat.descFactorial_eq_prod_range]
  exact dvd_trans hpi (Finset.dvd_prod_of_mem (fun j => n - j)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))

/-- Kummer carry criterion: any prime dividing `Nat.centralBinom n` produces
a base-`p` doubling carry at some exponent `j ≥ 1`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ Nat.centralBinom n → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- Positive-density windows satisfying square-root smoothness and interior
central-binomial divisibility for primes dividing `Nat.descFactorial`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n → p ∣ n.descFactorial (k + 1) →
          p ∣ Nat.centralBinom n)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, hC, hB⟩ := h2 k hk
  refine ⟨C, hC, fun B₀ => ?_⟩
  obtain ⟨B, hBge, hT⟩ := hB B₀
  refine ⟨B, hBge, fun T₀ => ?_⟩
  obtain ⟨T, hTge, S, hST, hcard, hS⟩ := hT T₀
  refine ⟨T, hTge, S, hST, hcard, fun u hu => ?_⟩
  intro n p hp hBp i hi hpi
  obtain ⟨hsmooth, hinterior⟩ := hS u hu
  have hdvd : p ∣ n.descFactorial (k + 1) := dvd_descFactorial_of_dvd_sub hi hpi
  by_cases hsq : p ^ 2 ≤ n
  · exact h1 p n hp (hinterior p hp hBp hsq hdvd)
  · have hlt : n < p ^ 2 := Nat.lt_of_not_ge hsq
    have h2n : p ^ 2 ≤ 2 * n := hsmooth p hp hBp hdvd
    refine ⟨2, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    exact h2n

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2
