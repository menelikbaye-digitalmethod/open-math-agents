import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

/-!
# Digit-sum defect is divisibility of the central binomial coefficient (`Erdos396.R2.H2.R3.H2.R3.H2.R1`)

The step asks for `B`, `T` and a large set `G` such that, with `n = M (t + 1) - 1`, every prime
`p > B` dividing a factor `n - i` (`i ≤ k`) has strict digit-sum subadditivity in base `p`:
`s_p(2 n) < 2 s_p(n)`, where `s_p` is the base-`p` digit sum.

By Kummer's theorem in digit-sum form, `(p - 1) v_p(C(2n, n)) = 2 s_p(n) - s_p(2 n)` (truncated
subtraction, Mathlib `sub_one_mul_padicValNat_choose_eq_sub_sum_digits'`). So
`s_p(2 n) < 2 s_p(n)` holds exactly when `p` divides the central binomial coefficient
`C(2n, n)`. This is `H1`.

`H2` is the step in that form: every prime `p > B` dividing a factor `n - i` divides
`Nat.centralBinom n`. No digit bookkeeping is left in the core.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1

open Finset

/-- Kummer: strict digit-sum subadditivity at `p` is `p ∣ C(2n, n)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum ↔ p ∣ Nat.centralBinom n)

/-- The sieve with the digit-sum condition replaced by divisibility of the central binomial. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ∣ Nat.centralBinom (M * (t + 1) - 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := h M hM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  exact (h1 (M * (t + 1) - 1) p hp).mpr (hG t ht p hp hBp i hik hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1
