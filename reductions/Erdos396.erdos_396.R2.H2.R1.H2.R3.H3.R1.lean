import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3
import Mathlib

/-!
# Higher digits of `n` are the digits of the cofactor (`Erdos396.R2.H2.R1.H2.R3.H3.R1`)

The step is an implication: from two carry-counting facts it concludes the digit-carry sieve, in
which, with `n = M (t + 1) - 1`, every prime `p > B` dividing a shifted factor `n - i`
(`i ≤ k`) has some base-`p` digit of `n` of size at least `p / 2`.

When `p ∣ n - i` with `i < p`, write `n = p c + i` with `c = (n - i) / p`. Since `i < p`, the
digits of `n` at positions `r + 1` are exactly the digits of `c` at positions `r`:
`n / p ^ (r + 1) = c / p ^ r`. This is `H1`. The last digit of `n` is `i` itself.

`H2` is the sieve in that form: either `p ≤ 2 i` (the last digit is large), or some base-`p`
digit of the cofactor `(n - i) / p` is at least `p / 2`. It gives the step without using the two
premises, and its digit condition only involves the cofactors.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1

open Finset

/-- If `p ∣ n - i` with `i < p`, the higher base-`p` digits of `n` are the digits of `(n - i) / p`. -/
def H1 : Prop :=
  ∀ n p i r : ℕ, i < p → i ≤ n → p ∣ n - i → n / p ^ (r + 1) = (n - i) / p / p ^ r

/-- The digit-carry sieve stated with the shift and the digits of the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  rcases hdig t ht p hp hBp i hi hdvd with h0 | ⟨r, hr⟩
  · refine ⟨0, ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    have hn : M * (t + 1) - 1 = i + p * c := by omega
    have hmod : (M * (t + 1) - 1) % p = i := by
      rw [hn, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [pow_zero, Nat.div_one, hmod]
    exact h0
  · refine ⟨r + 1, ?_⟩
    rw [h1 (M * (t + 1) - 1) p i r (by omega) (by omega) hdvd]
    exact hr

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1
