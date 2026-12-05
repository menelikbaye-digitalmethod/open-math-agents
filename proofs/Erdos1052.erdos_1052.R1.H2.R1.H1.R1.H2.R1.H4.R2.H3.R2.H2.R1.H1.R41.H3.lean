import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hP).2.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hPdvd 2
  obtain ⟨r, hrPF, hrDvd⟩ :=
    (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hPprime) _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm (1 : ℕ) _] at hrDvd
    exact hrDvd
  · right
    refine ⟨r, hrPF, hr2, ?_, hrDvd⟩
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrPF
    have hpos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrPF)
    by_contra hlt
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hrDvd
    have hrle : r ≤ P := hmax r hrPF
    have hle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hrDvd
    have hoddR : Odd r := hrprime.odd_of_ne_two hr2
    by_cases hrP : r = P
    · subst hrP
      rw [add_comm (1 : ℕ) r] at hrDvd
      have h1 : r ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hrDvd
      exact hrprime.not_dvd_one h1
    · have hrlt : r < P := lt_of_le_of_ne hrle hrP
      have heq : 1 + r = P := by omega
      have hEvenP : Even P := by
        rw [← heq, add_comm (1 : ℕ) r]
        exact hoddR.add_one
      have hP2 : P = 2 := (Nat.Prime.even_iff hPprime).mp hEvenP
      have hr2le : 2 ≤ r := hrprime.two_le
      omega
