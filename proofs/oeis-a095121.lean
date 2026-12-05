import OMAStatements.S_oeis_a095121

/-!
# Shorter proof of A095121
The generating function decomposes into two geometric series, avoiding a
coefficient recurrence. The digit-sum argument below is from @ivillar's
merged proof, whose first-solve credit is unchanged.
-/

namespace OMAA095121Helpers
open PowerSeries OMA.S_oeis_a095121

private noncomputable def geom (r : ℤ) : PowerSeries ℤ := mk fun n => r ^ n

private theorem geom_mul (r : ℤ) : (1 - C r * X) * geom r = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, mul_comm X]
  cases n with
  | zero => simp [geom]
  | succ n => simp [geom, pow_succ, mul_comm r]

private theorem series :
    ((1 - X + 2 * X ^ 2) * invOfUnit ((1 - X) * (1 - 2 * X)) 1 : PowerSeries ℤ) =
    1 + C 2 * (geom 2 - geom 1) := by
  let D : PowerSeries ℤ := (1 - X) * (1 - 2 * X)
  let T : PowerSeries ℤ := 1 + C 2 * (geom 2 - geom 1)
  have g1 : (1 - X) * geom 1 = 1 := by simpa using geom_mul 1
  have g2 : (1 - 2 * X) * geom 2 = 1 := by simpa using geom_mul 2
  have hT : T * D = (1 - X + 2 * X ^ 2) := by
    dsimp [T, D]
    rw [map_ofNat C 2]
    linear_combination 2 * (1 - X) * g2 - 2 * (1 - 2 * X) * g1
  change (1 - X + 2 * X ^ 2) * invOfUnit D 1 = T
  rw [← hT, mul_assoc, mul_invOfUnit _ _ (by simp [D]), mul_one]

theorem a0 : a 0 = 1 := by
  unfold a
  rw [series]
  simp [geom]

theorem closed (n : ℕ) : a (n + 1) = 2 ^ (n + 2) - 2 := by
  unfold a
  rw [series]
  simp only [map_add, coeff_C_mul, map_sub, coeff_one, Nat.succ_ne_zero, if_false, zero_add, geom, coeff_mk, one_pow, pow_succ]
  ring

theorem s_double (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m),
      show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
    simp

theorem s_succ_double (m : ℕ) : (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m + 1),
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  simp only [List.sum_cons]
  omega

theorem pow_s_le (x : ℕ) : 2 ^ (Nat.digits 2 x).sum ≤ x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · obtain ⟨q, rfl | rfl⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
      · rw [s_double]
        have := ih q (by omega)
        omega
      · rw [s_succ_double, pow_succ]
        have := ih q (by omega)
        omega

theorem s_mersenne (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega, s_succ_double, ih]

theorem vcat (m : ℕ) : padicValNat 2 (catalan m) + 1 = (Nat.digits 2 (m + 1)).sum := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have L : ∀ n : ℕ, padicValNat 2 (Nat.factorial n) + (Nat.digits 2 n).sum = n := by
    intro n
    have h := sub_one_mul_padicValNat_factorial (p := 2) n
    have h2 := Nat.digit_sum_le 2 n
    simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h
    omega
  have hc : (m + 1) * catalan m = Nat.centralBinom m := succ_mul_catalan_eq_centralBinom m
  have hcat : catalan m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact Nat.centralBinom_ne_zero m hc.symm
  have hv := congrArg (padicValNat 2) hc
  rw [padicValNat.mul (by omega : m + 1 ≠ 0) hcat] at hv
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := m) (k := m)
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose, s_double] at hk
  norm_num at hk
  have v2 : padicValNat 2 (Nat.factorial (m + 1)) =
      padicValNat 2 (m + 1) + padicValNat 2 (Nat.factorial m) := by
    rw [Nat.factorial_succ, padicValNat.mul]
    all_goals simp [Nat.factorial_ne_zero]
  have l2 := L m
  have l3 := L (m + 1)
  omega

end OMAA095121Helpers

open OMAA095121Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a095121.main := by
  intro n
  rcases n with _ | k
  · refine ⟨1, by simp [a0], ⟨by norm_num, ?_⟩, ?_⟩
    · simp
    · rintro x ⟨hx, -⟩
      exact hx
  · have hp : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨2 ^ (k + 2) - 2, ?_, ⟨by omega, ?_⟩, ?_⟩
    · rw [closed, Nat.cast_sub (show 2 ≤ 2 ^ (k + 2) by omega)]
      simp
    · have h1 := vcat (2 ^ (k + 2) - 2)
      rw [show 2 ^ (k + 2) - 2 + 1 = 2 ^ (k + 2) - 1 by omega, s_mersenne] at h1
      omega
    · rintro x ⟨-, hv⟩
      have h1 := vcat x
      have h2 := pow_s_le (x + 1)
      rw [← h1, hv, show k + 1 + 1 = k + 2 by ring] at h2
      omega
