import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2
import Mathlib

namespace E1052W48120H2

lemma pow_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) : (p ^ e) % 4 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

end E1052W48120H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n z hf3 hz137 hz24 hdvd
  have hz4 : z % 4 = 1 := by omega
  have hmod1 : (z ^ n.factorization z) % 4 = 1 :=
    E1052W48120H2.pow_mod_four_of_one hz4 (n.factorization z)
  have hne0 : 1 + z ^ n.factorization z ≠ 0 := by omega
  have hdvd2 : 2 ∣ 1 + z ^ n.factorization z := by omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + z ^ n.factorization z := by omega
  have hz_ge1 : 1 ≤ (1 + z ^ n.factorization z).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp hdvd2
  have hz_lt2 : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 :=
    fun h2 => hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h2)
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    have hge2 : 2 ≤ (4 : ℕ).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
    have hlt3 : ¬ 3 ≤ (4 : ℕ).factorization 2 :=
      fun h3 => (by omega : ¬ 2 ^ 3 ∣ 4)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h3)
    omega
  have hle : 2 * padicValNat 2 n ≤ z - 1 := Nat.le_of_dvd (by omega) hdvd
  refine ⟨by omega, ?_, by omega⟩
  rw [hf3, pow_one]
  exact hf4
