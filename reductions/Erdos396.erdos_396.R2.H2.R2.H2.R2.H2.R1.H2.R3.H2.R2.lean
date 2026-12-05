import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Erdos 396: Unify Medium and Large Prime Clauses via Lucas Cofactor Lifting

Target step `R2.H2.R2.H2.R2.H2.R1.H2.R3.H2` asks for few exceptional indices `t` such that, with
`n = M (t + 1) - 1`, every prime `p > B` dividing a factor `n - i` (`i ≤ k`) divides
`n.centralBinom` when `p ≤ 2 k` and divides `((n - i) / p).centralBinom` when `p > 2 k`.

By Lucas theorem applied to `(2 n).choose n` in base `p`:
1. `H1`: When `i < p ≤ 2 i` and `p ∣ n - i`, the last base-`p` digit `i` forces a carry in
   `n + n`, so `p ∣ n.centralBinom` unconditionally.
2. `H2`: When `2 i < p` and `p ∣ n - i`, divisibility of the cofactor central binomial
   coefficient `((n - i) / p).centralBinom` by `p` lifts to `p ∣ n.centralBinom`.
3. `H3`: The unified sieve core eliminates the split at `2 k` and requires
   `p ∣ ((n - i) / p).centralBinom` only for primes `p > B` and offsets `i ≤ k` with `2 i < p`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

/-- When `i < p`, `p ≤ 2 i`, `i ≤ n`, and `p ∣ n - i`, Lucas theorem gives `p ∣ n.centralBinom`. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i → p ≤ 2 * i → p ∣ n.centralBinom

/-- When `2 i < p`, `i ≤ n`, and `p ∣ n - i`, cofactor divisibility lifts to `p ∣ n.centralBinom`. -/
def H2 : Prop :=
  ∀ p n i : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →
    p ∣ ((n - i) / p).centralBinom → p ∣ n.centralBinom

/-- Unified sieve core requiring cofactor central binomial divisibility whenever `2 i < p`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        2 * i < p → p ∣ M * (t + 1) - 1 - i →
        p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, hM⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := hM M hkM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  refine ⟨fun _ i hi hdvd => ?_, fun hkp i hi hdvd => hgood t ht htE p hp hBp i hi (by omega) hdvd⟩
  by_cases h2i : 2 * i < p
  · exact h2 p (M * (t + 1) - 1) i hp h2i (by omega) hdvd
      (hgood t ht htE p hp hBp i hi h2i hdvd)
  · exact h1 p (M * (t + 1) - 1) i hp (by omega) (by omega) hdvd (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
