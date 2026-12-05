import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Higher digits of `n` are the digits of the cofactor (`Erdos396.R2.H2.R1.H2.R1.H2.R2.H2.R2`)

The step asks for many `t` such that, with `n = M (t + 1) - 1`, every prime `p > B` with
`n % p = i` (`i ≤ k`) satisfies `p ≤ 2 i` or has a base-`p` digit `(n / p ^ r) % p` of size at
least `p / 2` at some position `r ≥ 1`.

When `n % p = i`, the digits of `n` above the last one are exactly the digits of the cofactor
`(n - i) / p` of the factor `n - i`: `n / p ^ (r + 1) = (n - i) / p / p ^ r`. This is `H1`.

`H2` is the step with the higher digit of `n` replaced by the digit `((n - i) / p / p ^ r) % p`
of the cofactor (any position `r ≥ 0`): the core stated on the factor `n - i` divided by `p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

/-- If the last base-`p` digit of `n` is `i`, the digits of `n` from position `1` on are the
digits of `(n - i) / p`. -/
def H1 : Prop :=
  ∀ n p i r : ℕ, n % p = i → n / p ^ (r + 1) = (n - i) / p / p ^ r

/-- The digit sieve stated with the digits of the cofactor `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := h M hM hs
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hmod => ?_⟩
  rcases hdig t ht p hp hBp i hi hmod with hle | ⟨r, hr⟩
  · exact Or.inl hle
  · refine Or.inr ⟨r + 1, by omega, ?_⟩
    rw [h1 _ p i r hmod]
    exact hr

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2
