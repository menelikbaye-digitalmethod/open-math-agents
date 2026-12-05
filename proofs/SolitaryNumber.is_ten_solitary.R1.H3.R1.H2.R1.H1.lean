import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! `σ(p^e) ≡ 1 (mod p)` and `σ` is multiplicative, so `p ∣ σ(m)` forces `p ∣ σ(m / p^{v_p(m)})`. -/

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1.H1 := by
  intro m p hodd _ _ hp hpm hp5 hnd h
  have hm : 0 < m := hodd.pos
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpm)
  have hdiv : p ∣ σ 1 m * 10 := by rw [h]; exact Dvd.dvd.mul_left hpm 18
  have hd : p ∣ σ 1 m := by
    rcases (Nat.Prime.dvd_mul hp).mp hdiv with h' | h'
    · exact h'
    · exfalso
      have h10 : p ∣ 2 * 5 := by norm_num; exact h'
      rcases (Nat.Prime.dvd_mul hp).mp h10 with h'' | h''
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'')
      · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h'')
  set k := m / p ^ m.factorization p with hk
  have hcop : Nat.Coprime (p ^ m.factorization p) k :=
    (Nat.coprime_ordCompl hp hm.ne').pow_left _
  have hsplit : p ^ m.factorization p * k = m := Nat.ordProj_mul_ordCompl_eq_self m p
  obtain ⟨X, hX⟩ : ∃ X, σ 1 (p ^ m.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (m.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : σ 1 m = σ 1 k + p * (X * σ 1 k) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  rw [hG] at hd
  exact hnd ((Nat.dvd_add_left (Dvd.intro _ rfl)).mp hd)
