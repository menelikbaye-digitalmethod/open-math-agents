import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3

/-!
# Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H2.R3.H2

For `p ≡ 2 (mod 3)` and odd `e`, `p ^ e ≡ 2`, so `3 ∣ 1 + p ^ e`. Hence `3 ^ c` divides the product over
the filtered primes (`c` its card), hence the whole product, which is nonzero; so `c ≤ v₃`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2
-- Credit: @dogaozden (proof adapted from the identical merged step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H2)

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3.H2 := by
  intro P e
  have hodd : ∀ p f : ℕ, p % 3 = 2 → Odd f → 3 ∣ 1 + p ^ f := by
    rintro p f hp ⟨k, rfl⟩
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  have hne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization hne]
  calc 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∏ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 := (prod_const 3).symm
    _ ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) :=
        prod_dvd_prod_of_dvd _ _ (fun p hp => by
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
          exact hodd p (e p) h1 h2)
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
