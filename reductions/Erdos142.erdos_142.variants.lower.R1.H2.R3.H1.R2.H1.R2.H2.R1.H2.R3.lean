import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Bertrand prime and Freiman cyclic embedding reduction for k-AP-free sets (k >= 6)

Reduces the integer-interval `k`-AP-free upper bound on `Finset.range N` (`k ≥ 6`) to the cyclic
`ZMod p` bound via three classical ingredients:
1. `H1`: Bertrand's postulate yields a prime `p ∈ (k * N, 2 * k * N]`.
2. `H2`: Wraparound-free Freiman embedding maps any `k`-AP-free `A ⊆ range N` injectively to a
   `k`-AP-free `E ⊆ ZMod p` of equal cardinality.
3. `H3`: Analytic exponent absorption converts the `C * p * exp(-c * log p ^ ε)` bound at scale
   `p ∈ [N, 2 * k * N]` into `N * exp(-c' * log N ^ ε)` for `N ≥ N₀`.
4. `H4`: Cyclic `ZMod p` `k`-AP-free upper bound for sufficiently large primes `p`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3

def H1 : Prop :=
  ∀ k N : ℕ, 6 ≤ k → 1 ≤ N → ∃ p : ℕ, p.Prime ∧ k * N < p ∧ p ≤ 2 * k * N

def H2 : Prop :=
  ∀ (k N p : ℕ) (A : Finset ℕ), 6 ≤ k → p.Prime → k * N < p →
    A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
    ∃ E : Finset (ZMod p), E.card = A.card ∧
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E)

def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ C c ε : ℝ, 0 < C → 0 < c → 0 < ε →
    ∃ N₀ : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ N p : ℕ, N₀ ≤ N → N ≤ p → p ≤ 2 * k * N →
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) *
        Real.exp (c' * Real.log (N : ℝ) ^ ε) ≤ (N : ℝ)

def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ P₀ : ℕ, ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  rcases h4 k hk with ⟨P₀, C, c, ε, hC, hc, hε, hcyc⟩
  rcases h3 k hk C c ε hC hc hε with ⟨N₀, c', hc', habs⟩
  refine ⟨max (max N₀ P₀) 1, c', ε, hc', hε, ?_⟩
  intro N hN A hA hfree
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : P₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨p, hp, hgt, hple⟩ := h1 k N hk hN1
  have hNp : N ≤ p := by
    have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  obtain ⟨E, hEcard, hEfree⟩ := h2 k N p A hk hp hgt hA hfree
  have hEb : (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) :=
    hcyc p (le_trans hNP hNp) hp E hEfree
  have hAb : (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
    simpa [hEcard] using hEb
  calc
    (A.card : ℝ) * Real.exp (c' * Real.log (N : ℝ) ^ ε)
        ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) *
            Real.exp (c' * Real.log (N : ℝ) ^ ε) := by
          exact mul_le_mul_of_nonneg_right hAb (Real.exp_pos _).le
    _ ≤ (N : ℝ) := habs N p hN0 hNp hple

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3
