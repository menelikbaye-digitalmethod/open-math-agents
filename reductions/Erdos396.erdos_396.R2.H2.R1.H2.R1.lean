import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1
import Mathlib

/-!
# The last base-`p` digit is the shift (`Erdos396.R2.H2.R1.H2.R1`)

The step asks for many `t` such that, with `n = M (t + 1) - 1`, every prime `p > B` dividing a
shifted factor `n - i` (`i ≤ k`) has a base-`p` digit of `n` of size at least `p / 2`.

For such a prime the last digit of `n` is not free: `p ∣ n - i` with `i < p` forces `n % p = i`.
This is `H1`. So the digit condition at position `0` reads `p ≤ 2 i`, a condition on the shift
alone, and every other witness is a digit at a position `r ≥ 1`, that is a digit of the cofactor
`(n - i) / p`.

`H2` is the step in that form: either `p ≤ 2 i`, or some digit at a position `r ≥ 1` is at least
`p / 2`. For `B ≥ 2 k` the first alternative never occurs, and the core is a statement about the
cofactors `(n - i) / p` only.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1

open Finset

/-- A prime dividing `n - i` with `i < p` pins the last base-`p` digit of `n` to `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The digit-carry sieve with the last digit separated from the higher digits. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  rcases hdig t ht p hp hBp i hi hdvd with h0 | ⟨r, _, hr⟩
  · refine ⟨0, ?_⟩
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hmod := h1 (M * (t + 1) - 1) p i (by omega) (by omega) hdvd
    rw [pow_zero, Nat.div_one, hmod]
    exact h0
  · exact ⟨r, hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
