import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

/-!
# Divisibility of a shifted factor is a last-digit condition (`Erdos396.R2.H2.R3.H2.R3.H2.R2`)

The step asks for `B`, `T` and a large set `G` such that, with `n = M (t + 1) - 1`, every prime
`p > B` dividing a factor `n - i` (`i ≤ k`) has strict digit-sum subadditivity in base `p`:
`s_p(2 n) < 2 s_p(n)`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1`. (Here `i ≤ k < 2 k + 2 ≤ B < p`, and `n ≥ M - 1 > k ≥ i`.)

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`: the core stated
through the residue of `n` modulo `p` alone.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2

open Finset

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The digit-sum sieve with the divisibility hypothesis read as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (Nat.digits p (2 * (M * (t + 1) - 1))).sum <
          2 * (Nat.digits p (M * (t + 1) - 1)).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := h M hM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hG t ht p hp hBp i hik (h1 (M * (t + 1) - 1) p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2
