import OMAReductions.R_Erdos396_erdos_396_R5

-- Reduction Erdos396.erdos_396.R5.H3.R1 of step Erdos396.erdos_396.R5.H3
-- Credit: @Oceanswave

/-!
# Square-Root Smoothness and Medium-Prime Kummer Carry Reduction for `R5.H3`

Reduces `OMA.R_Erdos396_erdos_396_R5.H3` (the large-prime core on the explicit progression
`n = (B !) ^ ((k + 1) ^ 2) * (t + 1) - 1`) by decoupling:
1. `H1`: Prime divisibility of the falling factorial `n.descFactorial (k + 1)` is equivalent to
   dividing one of the shifts `n - i` (`i ≤ k`).
2. `H2`: Kummer carry sufficiency: a single base-`p` carry (`p ^ j ≤ 2 * (n % p ^ j)` for some
   `j ≥ 1`) implies `p ∣ n.centralBinom`.
3. `H3`: The sharpened core splitting `p > Y` at `√(2 * n)`: requiring `√(2 * n)`-smoothness of
   the shifted block `{n - k, ..., n}` above `Y`, and at least one base-`p` carry for every medium
   prime `Y < p` with `p ^ 2 ≤ 2 * n` dividing some `n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1

open Finset

/-- Prime divisibility of a falling factorial is equivalent to dividing one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → k < n →
    (p ∣ n.descFactorial (k + 1) ↔ ∃ i ≤ k, p ∣ n - i)

/-- A single base-`p` carry in `n + n` implies `p ∣ n.centralBinom`. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) → p ∣ n.centralBinom

/-- Sharpened digit-sieve core split at `√(2 * n)`: `√(2 * n)`-smoothness above `Y` and explicit
base-`p` carries for medium primes `Y < p ≤ √(2 * n)`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    ∃ T Y : ℕ, ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k,
          (2 * n < p ^ 2 → ¬ p ∣ n - i) ∧
          (p ^ 2 ≤ 2 * n → p ∣ n - i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R5.H3 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, T, Y, R, G, hGT, hGcard, hG⟩ := h3 k
  refine ⟨B, hB2, hkB, T, Y, R, G, hGT, hGcard, fun t ht p hp hYp => ?_⟩
  dsimp only
  set n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
  intro hdvd
  have hBfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow : k + 1 < B.factorial ^ ((k + 1) ^ 2) := by
    by_cases hk0 : k = 0
    · subst hk0
      simpa using (show 1 < B.factorial by omega)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hexp : 2 ≤ (k + 1) ^ 2 := by nlinarith
      have h1' : B ^ 2 ≤ B.factorial ^ 2 := Nat.pow_le_pow_left hBfac 2
      have h2' : B.factorial ^ 2 ≤ B.factorial ^ ((k + 1) ^ 2) :=
        Nat.pow_le_pow_right (Nat.factorial_pos B) hexp
      have h3' : k + 1 < B ^ 2 := by nlinarith
      omega
  have hmul : B.factorial ^ ((k + 1) ^ 2) ≤ B.factorial ^ ((k + 1) ^ 2) * (t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hkn : k < n := by omega
  obtain ⟨i, hik, hi_dvd⟩ := (h1 n k p hp hkn).mp hdvd
  obtain ⟨hno_large, hmed⟩ := hG t ht p hp hYp i hik
  rcases le_or_gt (p ^ 2) (2 * n) with hle | hgt
  · exact h2 n p hp (hmed hle hi_dvd)
  · exact absurd hi_dvd (hno_large hgt)

end OMA.R_Erdos396_erdos_396_R5_H3_R1
