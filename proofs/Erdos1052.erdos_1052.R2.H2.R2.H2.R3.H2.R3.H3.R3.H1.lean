import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Step `H1` of the reduction `Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3.R3`

`3 ∣ 1 + p ^ e` exactly when `p ≡ 2 (mod 3)` and `e` is odd: write `e = 2 m + 1`, then
`p ^ e = (p ^ 2) ^ m * p` with `(p ^ 2) ^ m ≡ 1 (mod 3)`; in the other two cases
`1 + p ^ e ≡ 2 (mod 3)`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3.H1 := by
  intro p e
  constructor
  · intro h
    obtain ⟨h2, hm⟩ := h
    obtain ⟨m, rfl⟩ := (odd_iff_exists_bit1 (α := ℕ)).2 hm
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
    have hsq : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, h2]
    have hpow : (p ^ 2) ^ m % 3 = 1 := by
      rw [Nat.pow_mod, hsq, Nat.one_pow]
    have hsum : (1 + (p ^ 2) ^ m * p) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hpow, h2]
    exact Nat.dvd_of_mod_eq_zero hsum
  · intro h
    rcases h with (h1 | ⟨h2, he⟩)
    · have hmod : (1 + p ^ e) % 3 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, h1, Nat.one_pow]
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    · obtain ⟨m, rfl⟩ := (even_iff_exists_two_mul (α := ℕ)).1 he
      rw [Nat.pow_mul]
      have hsq : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod, h2]
      have hmod : (1 + (p ^ 2) ^ m) % 3 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, hsq, Nat.one_pow]
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
