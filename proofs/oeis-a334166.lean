import OMAStatements.S_oeis_a334166
import Mathlib

open Finset Pointwise Nat

def Half (n : ℕ) := ∃ s ⊆ n.divisors, 2 * ∑ i ∈ s, i = ∑ i ∈ n.divisors, i

theorem Half.mul {n m : ℕ} : Half n → n.Coprime m → Half (n * m) := fun ⟨s, hs, h⟩ hc =>
  ⟨_, divisors_mul n m ▸ mul_subset_mul hs subset_rfl, by
    rw [Finset.mul_def, sum_image (hc.mul_injOn_divisors.mono (by gcongr)),
      sum_product, ← sum_mul_sum, hc.sum_divisors_mul, ← h, mul_assoc]⟩

theorem half_base (a j : ℕ) : Half (2 ^ (a + 1) * 3 ^ (2 * j + 1)) := by
  refine ⟨(range (a + 1) ×ˢ range (j + 1)).image fun p =>
    2 ^ (if p.1 = 0 then a + 1 else p.1) * 3 ^ (2 * p.2 + if p.1 = 0 then 1 else 0), ?_, ?_⟩
  · simp [subset_iff]
    rintro _ i t hi ht rfl
    split_ifs <;> exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have hG : ∑ i ∈ range a, 2^(i+1) + 2 = 2^(a+1) := by
    induction a <;> simp_all [sum_range_succ, pow_succ]; omega
  have h3 : ∑ e ∈ range (2*j+1+1), 3^e = 4 * ∑ t ∈ range (j+1), 3^(2*t) := by
    induction j <;> simp_all [sum_range_succ, pow_succ, pow_mul, mul_add]; omega
  rw [sum_image, sum_product, sum_range_succ', Coprime.sum_divisors_mul (by norm_num), sum_divisors_prime_pow prime_two, sum_divisors_prime_pow prime_three, sum_range_succ' (2 ^ ·)]
  · simp [← mul_sum, pow_succ 3, ← sum_mul, h3, sum_range_succ _ a, ← hG]
    ring
  · rintro ⟨i, t⟩ hp ⟨i', t'⟩ hq h
    simp at hp hq h ⊢
    split_ifs at h <;> have := congrArg (fun x => (x.factorization 2, x.factorization 3)) h <;> simp [factorization_mul, prime_two.factorization, prime_three.factorization] at this <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a334166.main := by
  intro x y _ _ _ hz
  by_contra
  obtain ⟨a, n, h2, e⟩ := exists_eq_pow_mul_and_not_dvd (by omega : x / 6 + 1 ≠ 0) 2 (by simp)
  obtain ⟨b, m, h3, rfl⟩ := exists_eq_pow_mul_and_not_dvd (n := n) (by rintro rfl; simp at e) 3 (by simp)
  refine hz (6 * (x / 6 + 1)) (by omega) (by omega) ?_
  rw [e]
  have hm : m ≠ 0 := by rintro rfl; simp at h3
  obtain ⟨s, hs, h⟩ := (half_base a ((b + 1) / 2)).mul (m := m) (by simp_all [coprime_mul_iff_left, prime_two.dvd_mul, odd_iff, prime_three.coprime_iff_not_dvd])
  have := sum_sdiff (f := fun i : ℕ => i) hs
  refine ⟨3 ^ (b % 2), mem_divisors.2 ⟨(pow_dvd_pow 3 (by omega : b % 2 ≤ 1)).trans (by omega), by positivity⟩, ?_⟩
  have : OMA.S_oeis_a334166.Zumkeller _ := ⟨by positivity, s, hs, by omega⟩
  convert this using 1
  rw [show 2 * ((b + 1) / 2) + 1 = b % 2 + b + 1 by omega]; ring

