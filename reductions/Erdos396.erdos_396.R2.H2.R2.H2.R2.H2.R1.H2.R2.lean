import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# One carry condition for both prime ranges in `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2`

The step asks, for each large prime `p ∣ n - i` (`n = M (t + 1) - 1`, `i ≤ k < p`), for a base-`p`
carry: in `n` itself when `p ≤ 2k`, in the quotient `(n - i) / p` when `p > 2k`. Writing
`n = p q + i` with `q = (n - i) / p`, the digits of `n` are `i` followed by those of `q`, so a carry
of `q + q` at level `j` gives a carry of `n + n` at level `j + 1`:
`n mod p ^ (j + 1) = i + p (q mod p ^ j)`.

`H1` (unconditional): this digit shift. `H2`: the core asking for the quotient carry for every
large prime, which covers both ranges.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2

open Finset

/-- A carry of `q + q` with `q = (n - i) / p` lifts to a carry of `n + n` one level up. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- The sieve core asking for the quotient carry for every large prime. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, hM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hs => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := hM M hkM hs
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ⟨fun _ i hi hd => ?_, fun _ i hi hd => hgood t ht htE p hp hBp i hi hd⟩⟩
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  exact h1 p _ i hp (by omega) (by omega) hd (hgood t ht htE p hp hBp i hi hd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2
