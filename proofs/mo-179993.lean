import OMAStatements.S_mo_179993

open Polynomial OMA.S_mo_179993

theorem OMA.solution : type_of% @OMA.S_mo_179993.main := by
  intro n f
  have hcoeff (a b c d : ℤ) :
      (transformed n f a b c d).coeff 0 = form n f a c := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [transformed, form, Polynomial.eval_finset_sum]
  constructor
  · rintro ⟨x, y, hxy⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨1, 0, 0, 1, by norm_num, by simpa [hcoeff, form] using hxy⟩
    have hg : (Int.gcd x y : ℤ) ∣ 1 := by
      rw [← hxy]
      apply Finset.dvd_sum
      intro i hi
      by_cases h : i.val = 0
      · have hpow := dvd_pow_self x (show n - i.val ≠ 0 by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          ((Int.gcd_dvd_left x y).trans hpow) _) _
      · exact dvd_mul_of_dvd_right ((Int.gcd_dvd_right x y).trans (dvd_pow_self y h)) _
    have hg1 : Int.gcd x y = 1 := Nat.dvd_one.mp (by exact_mod_cast hg)
    refine ⟨x, -Int.gcdB x y, y, Int.gcdA x y, ?_, (hcoeff ..).trans hxy⟩
    have := Int.gcd_eq_gcd_ab x y
    rw [hg1] at this
    push_cast at this
    linarith only [this]
  · rintro ⟨a, b, c, d, _, h⟩
    exact ⟨a, c, (hcoeff ..).symm.trans h⟩
