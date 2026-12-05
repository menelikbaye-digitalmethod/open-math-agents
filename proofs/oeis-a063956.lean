import OMAStatements.S_oeis_a063956

-- Proof of oeis-a063956
-- This revision shortens the proof by @lettucrisp.

open OMA.S_oeis_a063956

lemma unitary_sum_over {d k : ℕ} (hd : d ∣ k) (hk : k ≠ 0) :
    a d = ∑ p ∈ k.primeFactors, if d.factorization p = 1 then p else 0 := by
  refine Finset.sum_subset (Nat.primeFactors_mono hd hk) ?_
  intro p _ hp
  have hzero : d.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hzero]

theorem OMA.solution : type_of% @OMA.S_oeis_a063956.main := by
  intro m n hm hn
  have hprod := mul_ne_zero hm.ne' hn.ne'
  have hmD := dvd_mul_right m n
  have hnD := dvd_mul_left n m
  rw [unitary_sum_over dvd_rfl hprod,
      unitary_sum_over ((Nat.gcd_dvd_right _ _).trans hmD) hprod,
      unitary_sum_over ((Nat.gcd_dvd_left _ _).trans hnD) hprod,
      unitary_sum_over hnD hprod, unitary_sum_over hmD hprod]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.factorization_mul hm.ne' hn.ne',
    Nat.factorization_gcd (pow_ne_zero 2 hn.ne') hm.ne',
    Nat.factorization_gcd hn.ne' (pow_ne_zero 2 hm.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs <;> omega
