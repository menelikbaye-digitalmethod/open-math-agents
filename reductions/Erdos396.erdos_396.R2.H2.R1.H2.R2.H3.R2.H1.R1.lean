import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Smooth-window mass indexed by the last digit (`Erdos396.R2.H2.R1.H2.R2.H3.R2.H1.R1`)

The step asks for `B` and arbitrarily large scales `m` with a large set `A` of windows such that,
with `n = M (t + 1) - 1`, every prime `p > B` dividing a factor `n - i` (`i ≤ k`) satisfies
`p ^ 2 ≤ 2 n`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here `i ≤ k < B < p` and `n ≥ M - 1 > k ≥ i`).

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1

open Finset Filter

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The smooth-window mass stated through the residue of `n` modulo `p`. -/
def H2 : Prop :=
  ∀ k L B₀ : ℕ, 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
      A ⊆ range (4^m) ∧
      4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M*(t+1)-1) % p = i → p^2 ≤ 2*(M*(t+1)-1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2 k L B₀ hL
  obtain ⟨B, hB2, hkB, hB₀, h⟩ := h2 k L B₀ hL
  refine ⟨B, hB2, hkB, hB₀, fun M hM hs => ?_⟩
  obtain ⟨D, hD, hH⟩ := h M hM hs
  refine ⟨D, hD, fun H => ?_⟩
  obtain ⟨m, hm, A, hA, hcard, hsm⟩ := hH H
  refine ⟨m, hm, A, hA, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hsm t ht p hp hBp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R1
