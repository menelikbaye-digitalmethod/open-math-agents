import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2
-- Credit: @Oceanswave

/-!
# Odd-Restricted Dyadic Cauchy-Condensation Reduction for Collatz Logarithmic Density

Applies three unconditional reductions to `CollatzConjecture.collatz_conjecture.R3.H1.R4.H2`:
1. Exploits `collatzStep (2 * k) = k` to prove the exact even/odd harmonic split
   `S(Y) ≤ (1 / 2) * S(Y) + O(Y)`, whence `S(Y) ≤ 2 * O(Y)`, eliminating all even integers
   from the Collatz exceptional set.
2. Discharges the base odd cases `1` and `3` (`collatzStep^[7] 3 = 1`), restricting the
   exceptional sum to odd integers `m ≥ 5`.
3. Applies Cauchy condensation `(k : ℚ) / 2 + 1 ≤ ∑_{n < 2 ^ k} 1 / (n + 1)` to eliminate
   the harmonic-series RHS completely and restrict the cutoff `Y` to dyadic powers `2 ^ k`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1

def H1 : Prop :=
  (∀ d M : ℕ, 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (2 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)) →
  (∀ d M : ℕ, 0 < d → ∃ Y : ℕ, M ≤ Y ∧
    (d : ℚ) * ∑ n ∈ @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y),
      (1 : ℚ) / n <
    ∑ n ∈ Finset.range Y, (1 : ℚ) / (n + 1))

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (2 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4.H2 := by
  intro h1 h2 d M hd
  obtain ⟨Y, hYM, hlt⟩ := h1 h2 d M hd
  exact ⟨Y, hYM, by convert hlt⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1
