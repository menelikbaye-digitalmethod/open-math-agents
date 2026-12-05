import OMAReductions.R_Erdos396_erdos_396_R8_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R2.H3 := by
  intro k B hB2 h2kB
  let P := ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q
  let M := (k + 1).factorial * P
  have h2mem : 2 ∈ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hPpos : 0 < P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem _ h2mem)
  have hMlt : k + 1 < M := by
    have h1 := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hP2
    dsimp [M]
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hprim
    · have hle : p ≤ k + 1 := hp.dvd_factorial.mp hfac
      have := hp.two_le
      omega
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq_info := Finset.mem_filter.mp hq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_info.2).mp hpq
      have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_info.1)
      omega
  · intro t p hp hpB
    let n := M * (t + 1) - 1
    have hMpos : 0 < M * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by
      have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      dsimp [n]
      omega
    have hMdiv : M ∣ n + 1 := by rw [hn1]; exact dvd_mul_right M (t + 1)
    set F := (k + 1).factorial.factorization p
    have hpowFact : p ^ F ∣ (k + 1).factorial :=
      (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 le_rfl
    have hp_prim : p ∣ P :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    have hstable : p ^ (F + 1) ∣ n + 1 := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul hpowFact hp_prim).trans hMdiv
    have hwin : (Nat.descFactorial n (k + 1)).factorization p = F := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
          have := Finset.mem_range.mp hi; omega)]
      have hfac_prod : (k + 1).factorial = ∏ i ∈ Finset.range (k + 1), (i + 1) :=
        Nat.factorial_eq_prod_range_add_one (k + 1)
      change ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = (k + 1).factorial.factorization p
      rw [hfac_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni_ne : n - i ≠ 0 := by omega
      have hi_ne : i + 1 ≠ 0 := by omega
      set v := (i + 1).factorization p
      have hv_le : v ≤ F :=
        Nat.factorization_le_factorization_of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
          hi_ne (Nat.factorial_ne_zero _)
      have hps : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hstable
      have hpi : p ^ v ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi_ne).2 le_rfl
      have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
        rw [hp.pow_dvd_iff_le_factorization hi_ne]; omega
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hpni : p ^ v ∣ n - i := by
        have hsum : p ^ v ∣ (n - i) + (i + 1) := by
          rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
        exact (Nat.dvd_add_iff_left hpi).2 hsum
      have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
        intro h
        apply hpi_not
        rw [← hsplit] at hps
        exact (Nat.dvd_add_iff_right h).2 hps
      have hlow := (hp.pow_dvd_iff_le_factorization hni_ne).1 hpni
      have hup : ¬ v + 1 ≤ (n - i).factorization p := fun h =>
        hpni_not ((hp.pow_dvd_iff_le_factorization hni_ne).2 h)
      omega
    change (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p
    rw [hwin]
    have hsup : p ^ F ∣ Nat.centralBinom n :=
      ((Nat.pow_dvd_pow p (Nat.le_succ F)).trans hstable).trans (Nat.succ_dvd_centralBinom n)
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hsup
