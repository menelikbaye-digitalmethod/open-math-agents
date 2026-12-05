import OMAStatements.S_mo_398113
import Mathlib

open Polynomial

theorem OMA.rev_coeff (r : ℚ) (n k : ℕ) (hk : k ≤ n) :
    (((X + C r) ^ n : ℚ[X]).reverse).coeff k = r ^ k * (n.choose k : ℚ) := by
  have hdeg : ((X + C r) ^ n : ℚ[X]).natDegree = n := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  rw [coeff_reverse, hdeg, revAt_le hk, coeff_X_add_C_pow, Nat.sub_sub_self hk, Nat.choose_symm hk]

noncomputable def OMA.P1 : ℚ[X] := (X + C (-14)) ^ 20
noncomputable def OMA.P2 : ℚ[X] := (X + C 13) ^ 25
noncomputable def OMA.P3 : ℚ[X] := (X + C (-1)) ^ 45
noncomputable def OMA.f : ℚ[X] := X * (OMA.P1 * (OMA.P2 * OMA.P3))

theorem OMA.P1_monic : OMA.P1.Monic := (monic_X_add_C _).pow _
theorem OMA.P2_monic : OMA.P2.Monic := (monic_X_add_C _).pow _
theorem OMA.P3_monic : OMA.P3.Monic := (monic_X_add_C _).pow _

theorem OMA.Q_monic : (OMA.P1 * (OMA.P2 * OMA.P3)).Monic :=
  OMA.P1_monic.mul (OMA.P2_monic.mul OMA.P3_monic)

theorem OMA.Q_natDegree : (OMA.P1 * (OMA.P2 * OMA.P3)).natDegree = 90 := by
  rw [OMA.P1_monic.natDegree_mul (OMA.P2_monic.mul OMA.P3_monic),
    OMA.P2_monic.natDegree_mul OMA.P3_monic]
  unfold OMA.P1 OMA.P2 OMA.P3
  rw [natDegree_pow, natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_add_C,
    natDegree_X_add_C]

theorem OMA.f_natDegree : OMA.f.natDegree = 91 := by
  unfold OMA.f
  rw [natDegree_X_mul OMA.Q_monic.ne_zero, OMA.Q_natDegree]

theorem OMA.f_ne_zero : OMA.f ≠ 0 := by
  intro h
  have := OMA.f_natDegree
  rw [h] at this
  simp at this

theorem OMA.f_coeff (k : ℕ) (hk : k ≤ 91) :
    OMA.f.coeff (91 - k) = (OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse)).coeff k := by
  have h1 : OMA.f.reverse = OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse) := by
    unfold OMA.f
    rw [reverse_X_mul, reverse_mul_of_domain, reverse_mul_of_domain]
  rw [← h1, coeff_reverse, OMA.f_natDegree, revAt_le hk]

theorem OMA.a : OMA.P1.reverse.coeff 0 = 1 ∧ OMA.P1.reverse.coeff 1 = -280 ∧
    OMA.P1.reverse.coeff 2 = 37240 ∧ OMA.P1.reverse.coeff 3 = -3128160 := by
  unfold OMA.P1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [OMA.rev_coeff _ _ _ (by norm_num)] <;> norm_num [Nat.choose]

theorem OMA.b : OMA.P2.reverse.coeff 0 = 1 ∧ OMA.P2.reverse.coeff 1 = 325 ∧
    OMA.P2.reverse.coeff 2 = 50700 ∧ OMA.P2.reverse.coeff 3 = 5053100 := by
  unfold OMA.P2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [OMA.rev_coeff _ _ _ (by norm_num)] <;> norm_num [Nat.choose]

theorem OMA.c : OMA.P3.reverse.coeff 0 = 1 ∧ OMA.P3.reverse.coeff 1 = -45 ∧
    OMA.P3.reverse.coeff 2 = 990 ∧ OMA.P3.reverse.coeff 3 = -14190 := by
  unfold OMA.P3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [OMA.rev_coeff _ _ _ (by norm_num)] <;> norm_num [Nat.choose]

theorem OMA.bc : (OMA.P2.reverse * OMA.P3.reverse).coeff 0 = 1 ∧
    (OMA.P2.reverse * OMA.P3.reverse).coeff 1 = 280 ∧
    (OMA.P2.reverse * OMA.P3.reverse).coeff 2 = 37065 ∧
    (OMA.P2.reverse * OMA.P3.reverse).coeff 3 = 3079160 := by
  obtain ⟨b0, b1, b2, b3⟩ := OMA.b
  obtain ⟨c0, c1, c2, c3⟩ := OMA.c
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.reduceSub, Nat.sub_zero, zero_add, b0, b1, b2, b3, c0, c1, c2, c3]
    norm_num

theorem OMA.abc : (OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse)).coeff 0 = 1 ∧
    (OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse)).coeff 1 = 0 ∧
    (OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse)).coeff 2 = -4095 ∧
    (OMA.P1.reverse * (OMA.P2.reverse * OMA.P3.reverse)).coeff 3 = 0 := by
  obtain ⟨b0, b1, b2, b3⟩ := OMA.a
  obtain ⟨c0, c1, c2, c3⟩ := OMA.bc
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.reduceSub, Nat.sub_zero, zero_add, b0, b1, b2, b3, c0, c1, c2, c3]
    norm_num

theorem OMA.top : OMA.f.coeff 91 = 1 ∧ OMA.f.coeff 90 = 0 ∧ OMA.f.coeff 89 = -4095 ∧
    OMA.f.coeff 88 = 0 := by
  obtain ⟨c0, c1, c2, c3⟩ := OMA.abc
  exact ⟨by simpa [c0] using OMA.f_coeff 0 (by norm_num),
    by simpa [c1] using OMA.f_coeff 1 (by norm_num),
    by simpa [c2] using OMA.f_coeff 2 (by norm_num),
    by simpa [c3] using OMA.f_coeff 3 (by norm_num)⟩

theorem OMA.not_coprime (p q : ℚ[X]) (r : ℚ) (hp : p.eval r = 0) (hq : q.eval r = 0) :
    ¬ IsCoprime p q := by
  rintro ⟨u, v, huv⟩
  have h := congrArg (eval r) huv
  simp [hp, hq] at h

theorem OMA.e0 : OMA.f.eval 0 = 0 := by
  unfold OMA.f
  simp

theorem OMA.e1 : OMA.f.eval 1 = 0 := by
  unfold OMA.f OMA.P3
  simp

theorem OMA.E90 : (derivative^[90] OMA.f).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [OMA.top.2.1]

theorem OMA.E88 : (derivative^[88] OMA.f).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [OMA.top.2.2.2]

theorem OMA.dF : Nat.descFactorial 91 89 = 4095 * Nat.descFactorial 89 89 := by
  decide +kernel

theorem OMA.E89 : (derivative^[89] OMA.f).eval 1 = 0 := by
  have hd : (derivative^[89] OMA.f).natDegree < 3 := by
    have := natDegree_iterate_derivative OMA.f 89
    rw [OMA.f_natDegree] at this
    omega
  obtain ⟨t91, t90, t89, -⟩ := OMA.top
  have key : (Nat.descFactorial 91 89 : ℚ) = 4095 * (Nat.descFactorial 89 89 : ℚ) := by
    exact_mod_cast OMA.dF
  rw [eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_iterate_derivative, zero_add,
    Nat.reduceAdd, t91, t90, t89, one_pow, mul_one, nsmul_eq_mul]
  linarith [key]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398113.main) := by
  intro h
  refine h ℚ OMA.f 4 (by norm_num) (by rw [OMA.f_natDegree]; norm_num) ?_ ?_
  · intro j hj1 hj4
    rw [OMA.f_natDegree]
    interval_cases j
    · exact OMA.not_coprime _ _ 0 OMA.e0 OMA.E90
    · exact OMA.not_coprime _ _ 1 OMA.e1 OMA.E89
    · exact OMA.not_coprime _ _ 0 OMA.e0 OMA.E88
  · have hcard : ({0, 14, -13, 1} : Set (AlgebraicClosure ℚ)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
      · norm_num
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num
    convert hcard using 2
    ext x
    rw [mem_rootSet_of_ne OMA.f_ne_zero]
    unfold OMA.f OMA.P1 OMA.P2 OMA.P3
    simp [add_eq_zero_iff_eq_neg]
