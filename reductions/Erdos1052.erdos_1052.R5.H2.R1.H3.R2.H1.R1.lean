import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1

open Polynomial

/-- The cyclotomic value at two eventually exceeds its index. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → n < ((cyclotomic n ℤ).eval 2).natAbs

/-- If all prime factors of the cyclotomic value are at most the index,
the whole value divides the index. This bounds exceptional prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ p : ℕ, p.Prime → p ∣ ((cyclotomic n ℤ).eval 2).natAbs → p ≤ n) →
    ((cyclotomic n ℤ).eval 2).natAbs ∣ n

/-- The cyclotomic factor with doubled index occurs in the plus factor. -/
def H3 : Prop :=
  ∀ a : ℕ, 0 < a → ((cyclotomic (2 * a) ℤ).eval 2).natAbs ∣ 2 ^ a + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2.H1 := by
  rintro ⟨N, hgrowth⟩ hsmall hplus
  refine ⟨max N 2, fun a ha => ?_⟩
  have hn : N < 2 * a := by omega
  have hlarge := hgrowth _ hn
  by_contra! h
  apply (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega : 0 < 2 * a)
    (hsmall _ (by omega) ?_))) hlarge
  intro p hp hd
  exact h p hp (dvd_trans hd (hplus a (by omega)))

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1
