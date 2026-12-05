import OMAReductions.R_Bugeaud01_waldschmidt_R1
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

/-! Lindemann's approximation gives an integer of absolute value less than one. -/

open Polynomial Filter in
theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1.H2 := by
  intro k hk
  refine abs_pos.2 (sub_ne_zero.2 fun hN => ?_)
  set N := round (Real.exp k)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx (X - C (k : ℤ)) (by simp; omega)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop 1 c 1).eventually (gt_mem_nhds one_pos))
  simp at hK
  obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (K + k + N.natAbs + 1)
  obtain ⟨n, hn, g, -, hg⟩ := hc p (by simp; omega) hp
  have he := congrArg Complex.ofReal hN
  simp at he
  specialize hg (r := algebraMap ℤ ℂ (k : ℤ)) (by rw [aroots_X_sub_C]; simp)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hg
  simp only [eq_intCast, Int.cast_natCast, he, zsmul_eq_mul, nsmul_eq_mul] at hg
  simp only [← Int.cast_natCast (R := ℂ), ← Int.cast_mul, ← Int.cast_sub,
    Complex.norm_intCast] at hg
  have hz := Int.abs_lt_one_iff.1 (by
    exact_mod_cast hg.trans_lt (hK p (by omega)))
  refine ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd ⟨_, sub_eq_zero.1 hz⟩).elim hn fun hd => ?_
  have := Int.le_of_dvd (by exact_mod_cast hN ▸ Real.exp_pos _) hd
  omega
