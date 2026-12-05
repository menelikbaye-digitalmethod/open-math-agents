import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2
import Mathlib

/-!
# A Legendre quotient jump is a carry (`Erdos396.R2.H2.R3.H2.R2.H3.R1`)

The step is an implication: from two carry-counting facts it concludes the sieve in which, with
`n = M (t + 1) - 1`, every prime `p > B` dividing a factor `n - i` (`i ≤ k`) has
`p ^ 2 ≤ 2 n` and a Legendre quotient jump `2 ⌊n / p ^ j⌋ < ⌊2 n / p ^ j⌋` at some `j ≥ 2`.

For any `q > 0`, `2 ⌊n / q⌋ < ⌊2 n / q⌋` holds exactly when `q ≤ 2 (n % q)`, that is, when
adding `n` to itself carries past the modulus `q`. This is `H1`. A carry at `p ^ j` with `j ≥ 2`
also gives `p ^ 2 ≤ p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the sieve stated with carries: some `j ≥ 2` has `p ^ j ≤ 2 (n % p ^ j)`. It gives the
step without using the two premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1

open Finset

/-- A Legendre quotient jump at modulus `q` is a carry of `n + n` past `q`. -/
def H1 : Prop :=
  ∀ n q : ℕ, 0 < q → (2 * (n / q) < (2 * n) / q ↔ q ≤ 2 * (n % q))

/-- The sieve stated with a carry at some position `j ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  obtain ⟨j, hj, hc⟩ := hcarry t ht p hp hBp i hi hdvd
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hle : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have hmod : (M * (t + 1) - 1) % p ^ j ≤ M * (t + 1) - 1 := Nat.mod_le _ _
  exact ⟨by omega, j, hj, (h1 (M * (t + 1) - 1) (p ^ j) hq).mpr hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1
