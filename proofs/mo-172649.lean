import OMAStatements.S_mo_172649
import Mathlib

open AdicCompletion

theorem OMA.solution : type_of% @OMA.S_mo_172649.main := by
  refine ⟨⟨inferInstance, fun hdom => ?_⟩, fun K _ => ?_⟩
  · set I : Ideal ℤ := Ideal.span {6}
    let a (n : ℕ) : ℤ := 3 ^ 2 ^ n
    have h2 (n : ℕ) : (2 : ℤ) ^ n ∣ a n - 1 := by
      induction n with
      | zero => exact one_dvd _
      | succ n ih =>
        have hsq : a (n + 1) - 1 = (a n - 1) * (a n + 1) := by dsimp [a]; rw [pow_succ, pow_mul, sq]; ring
        have hev : (2 : ℤ) ∣ a n + 1 := by
          obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ 2 ^ n) := Odd.pow ⟨1, by ring⟩
          exact ⟨k + 1, by dsimp [a]; linarith⟩
        rw [hsq, pow_succ]; exact mul_dvd_mul ih hev
    have hdvd (n : ℕ) : a n * (1 - a n) ∈ I ^ n := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, show (6 : ℤ) ^ n = 3 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
        show a n * (1 - a n) = -(a n * (a n - 1)) by ring, dvd_neg]
      exact mul_dvd_mul (pow_dvd_pow 3 n.lt_two_pow_self.le) (h2 n)
    let x : AdicCompletion I ℤ := mkₐ I (AdicCauchySequence.mk I ℤ a fun n => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, show a n - a (n + 1) = a n * (1 - a n) by
        dsimp [a]; rw [pow_succ, pow_mul, sq]; ring]
      exact hdvd n)
    have hx (n : ℕ) : evalₐ I n x = Ideal.Quotient.mk (I ^ n) (a n) := by simp [x]
    have hx0 : x ≠ 0 := fun h => (by decide : ¬ (6 : ℤ) ^ 1 ∣ 3 ^ 2 ^ 1) <| by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [hx, a] using congrArg (evalₐ I 1) h)
    have hx1 : 1 - x ≠ 0 := fun h => (by decide : ¬ (6 : ℤ) ^ 1 ∣ 1 - 3 ^ 2 ^ 1) <| by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      have h1 := congrArg (evalₐ I 1) h
      rw [map_sub, map_one, _root_.map_zero, hx, ← map_one (Ideal.Quotient.mk _), ← map_sub] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.1 h1
    exact mul_ne_zero hx0 hx1 (ext_evalₐ fun n => by
      rw [map_mul, map_sub, map_one, _root_.map_zero, hx, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hdvd n)
  · let e := MvPowerSeries.toAdicCompletionAlgEquiv Unit K
    exact ⟨e.symm.injective.isDomain e.symm.toRingHom, .of_surjective e.toRingHom e.surjective⟩
