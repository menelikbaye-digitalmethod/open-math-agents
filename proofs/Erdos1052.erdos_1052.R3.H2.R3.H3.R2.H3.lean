import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H3 :=
  fun n _ hp ha q hq => by
    have h2 : 2 ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
    have hd : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
    rw [← hp, ← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ hq,
      mul_left_comm] at hd
    exact (by simpa [add_comm] using
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q)) :
        Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q)).dvd_of_dvd_mul_left hd
