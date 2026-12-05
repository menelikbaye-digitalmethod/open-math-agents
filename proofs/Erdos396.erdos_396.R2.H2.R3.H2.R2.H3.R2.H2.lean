import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2
import Mathlib

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H2

If the base-`p` digit `d = (n / p ^ r) % p` of `n` satisfies `p ≤ 2 d`, then adding `n + n` carries
out of position `r`: `n % p ^ (r + 1) = n % p ^ r + p ^ r * d` (`Nat.mod_pow_succ`), so
`p ^ (r + 1) ≤ 2 (n % p ^ (r + 1))`. By Kummer (`Nat.factorization_choose'`) the index `r + 1`
contributes to `v_p (centralBinom n)`, hence `p ∣ centralBinom n`.
-/

-- The Kummer step is adapted from SulkBash's merged proofs/Erdos396.erdos_396.R2.H2.R2.H1.lean.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H2 := by
  intro n p r hp hc
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hmod : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  have hkey : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    rw [hmod, pow_succ]
    nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 2 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  refine ⟨r + 1, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, hkey⟩
