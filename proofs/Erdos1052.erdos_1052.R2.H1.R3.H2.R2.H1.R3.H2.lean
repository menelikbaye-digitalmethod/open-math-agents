import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R3.H2`: hypothesis `H2` of the reduction
`Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R3`.

With `a = n.factorization 2 ≥ 3`, `2 ^ a + 1` is odd. It divides `n / 2 ^ a`, which divides `n`,
so its prime factors are prime factors of `n`, and none of them is `2`.
The last part is `Nat.factorization_def`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3.H2 := by
  intro n hn ha3 hdvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  refine ⟨?_, hodd, Nat.factorization_def n Nat.prime_two⟩
  intro p hp
  have hdn : 2 ^ n.factorization 2 + 1 ∣ n :=
    hdvd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  rw [Finset.mem_erase]
  refine ⟨?_, Nat.primeFactors_mono hdn hn0 hp⟩
  rintro rfl
  have h2 : 2 ∣ 2 ^ n.factorization 2 + 1 := Nat.dvd_of_mem_primeFactors hp
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
