import OMAStatements.S_oeis_a369831

/-! The two corrections in the exponential generating function come from orders two
and four. In all higher orders its coefficient is one if and only if the first row
is determined by the permanent. Credit: @dvelkow. -/

namespace OMA.R_oeis_a369831_R1

open OMA.S_oeis_a369831 PowerSeries

/-- Among the 24 possible first rows of order four there are 23 permanent values. -/
def H1 : Prop := a 4 = 23

/-- A symmetric Toeplitz permanent distinguishes the possible first rows in every order
at least five. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n →
  Function.Injective (fun σ : Equiv.Perm (Fin n) => (toeplitz σ).permanent)

/-- The unique collision is realized by the rows (1,3,4,2) and (4,2,3,1). -/
theorem four_witnesses :
    (toeplitz ((Equiv.swap (1 : Fin 4) 2) * (Equiv.swap 2 3))).permanent = 1265 ∧
    (toeplitz (Equiv.swap (0 : Fin 4) 3)).permanent = 1265 := by
  decide +kernel

/- The size-four correction is completely certified in the kernel. The only repeated
permanent is 1265, attained at first rows (1,3,4,2) and (4,2,3,1). -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exceptional_four : H1 := by
  change a 4 = 23
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369831.main := by
  intro four large
  have h0 : a 0 = 1 := by decide +kernel
  have h1 : a 1 = 1 := by decide +kernel
  have h2 : a 2 = 1 := by decide +kernel
  have h3 : a 3 = 6 := by decide +kernel
  have h4 : a 4 = 23 := four
  have full (n : ℕ) (hn : 5 ≤ n) : a n = n.factorial := by
    unfold a
    rw [Finset.card_image_of_injective _ (large n hn), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  have series : (24 : PowerSeries ℚ) * (mk fun n => (a n : ℚ) / (n.factorial : ℚ)) =
      24 * (mk 1 : PowerSeries ℚ) - (12 * X ^ 2 + X ^ 4) := by
    ext n
    have c24 : (24 : PowerSeries ℚ) = C (24 : ℚ) := (map_ofNat C 24).symm
    have c12 : (12 : PowerSeries ℚ) = C (12 : ℚ) := (map_ofNat C 12).symm
    rw [c24, c12]
    simp only [coeff_C_mul, coeff_mk, map_sub, map_add, coeff_X_pow, Pi.one_apply]
    by_cases hn : 5 ≤ n
    · have hn2 : n ≠ 2 := by omega
      have hn4 : n ≠ 4 := by omega
      simp [full n hn, hn2, hn4, Nat.factorial_ne_zero]
    · have hn4 : n ≤ 4 := by omega
      interval_cases n <;> norm_num [h0, h1, h2, h3, h4, Nat.factorial]
  rw [series, sub_mul, mul_assoc, mk_one_mul_one_sub_eq_one]
  ring

end OMA.R_oeis_a369831_R1
