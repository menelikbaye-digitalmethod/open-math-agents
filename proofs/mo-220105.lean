import OMAStatements.S_mo_220105
import Mathlib
theorem OMA.S_mo_220105.aux_key (n : ℕ) (hn : n ≠ 0) :
    OMA.S_mo_220105.meanPrimeFactor n =
      ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊ := by
  unfold OMA.S_mo_220105.meanPrimeFactor
  rw [Nat.prod_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]

theorem OMA.S_mo_220105.aux_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    OMA.S_mo_220105.meanPrimeFactor (p ^ k) = p := by
  rw [OMA.S_mo_220105.aux_key _ (pow_ne_zero _ hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp, one_div, Nat.cast_pow,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega), Nat.floor_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  refine ⟨?_, ?_, OMA.S_mo_220105.aux_pow, ?_⟩
  · unfold OMA.S_mo_220105.meanPrimeFactor
    simp only [Nat.primeFactorsList_ofNat]
    norm_num
    rw [Nat.floor_eq_iff (by positivity)]
    set x : ℝ := (6500 : ℝ) ^ ((1 : ℝ) / 6) with hx
    have hx0 : 0 ≤ x := by positivity
    have h6 : x ^ (6 : ℕ) = 6500 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    constructor
    · by_contra h
      push Not at h
      have := pow_lt_pow_left₀ h hx0 (by norm_num : (6 : ℕ) ≠ 0)
      norm_num at this
      linarith
    · by_contra h
      push Not at h
      have := pow_le_pow_left₀ (by norm_num) h 6
      norm_num at this
      linarith
  · intro p hp
    simpa using OMA.S_mo_220105.aux_pow p 1 hp le_rfl
  · intro n hn
    exact OMA.S_mo_220105.aux_key n (by omega)

