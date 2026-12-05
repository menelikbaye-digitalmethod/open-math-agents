import OMAReductions.R_oeis_a229110_R1_H1_R1
import Mathlib

-- READY step oeis-a229110.R1.H1.R1.H1 | PR 95191 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3sq

theorem L1 : ∀ n : ℕ, Odd n → IsSquare n → Odd (∑ d ∈ n.divisors, d) := by
  intro n hn hsq
  obtain ⟨m, rfl⟩ := hsq
  have hn0 : m * m ≠ 0 := by
    rintro h
    rw [h] at hn
    exact absurd hn (by decide)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn0 (by simp)
  have hcard : Odd (m * m).divisors.card := by
    rw [Nat.card_divisors hn0, Nat.odd_iff, Finset.prod_nat_mod]
    have h1 : ∀ p ∈ (m * m).primeFactors, ((m * m).factorization p + 1) % 2 = 1 := by
      intro p _
      rw [Nat.factorization_mul hm0 hm0]
      simp only [Finsupp.add_apply]
      omega
    rw [Finset.prod_congr rfl h1]
    simp
  have hodd : ∀ d ∈ (m * m).divisors, d % 2 = 1 := by
    intro d hd
    have hdd : d ∣ m * m := (Nat.mem_divisors.mp hd).1
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hn hdd)
  rw [Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hodd]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  exact Nat.odd_iff.mp hcard

theorem L2 : ∀ n : ℕ, Odd n → IsSquare n →
    ((Finset.Icc 1 n).filter (fun d => n % d = 0)).sum (fun k => k) ≠ 2 * n := by
  intro n hn hsq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hn (by decide)
  have hset : (Finset.Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨Nat.dvd_of_mod_eq_zero h, hn0⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn0), Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h⟩,
        Nat.mod_eq_zero_of_dvd h⟩
  rw [hset]
  intro h
  have := L1 n hn hsq
  rw [h] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two_mul n)

theorem L3 : ∀ n : ℕ, (1 < n ∧ n.properDivisors.sum (fun d => d) = n) → IsSquare n → Even n := by
  intro n ⟨h1, h2⟩ hsq
  by_contra hne
  have hn : Odd n := Nat.not_even_iff_odd.mp hne
  have h3 := L1 n hn hsq
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, h2] at h3
  exact (Nat.not_even_iff_odd.mpr h3) (by rw [← two_mul]; exact even_two_mul n)

end LB3sq

theorem OMA.solution : OMA.R_oeis_a229110_R1_H1_R1.H1 := fun n h1 h2 => LB3sq.L2 n h1 h2
