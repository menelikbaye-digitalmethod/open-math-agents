import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
import Mathlib

/-!
# Divisibility of a shifted factor is a last-digit condition (`Erdos396.R2.H2.R1.H2.R1.H2.R2`)

The step asks for many `t` such that, with `n = M (t + 1) - 1`, every prime `p > B` dividing a
shifted factor `n - i` (`i ≤ k`) satisfies `p ≤ 2 i` or has a base-`p` digit of `n` of size at
least `p / 2` at some position `r ≥ 1`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1`. (Here `i ≤ k < B < p`, and `n ≥ M - 1 > k ≥ i`.)

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`: the core stated
through the residue of `n` modulo `p` alone.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2

open Finset

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The digit-carry sieve with the divisibility hypothesis read as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hdig t ht p hp hBp i hi (h1 (M * (t + 1) - 1) p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2
