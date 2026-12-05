import OMAStatements.S_oeis_a080978
import Mathlib

namespace OMA.S_oeis_a080978

lemma den_formula (i : ℕ) : a131136 (i + 1) = 2 ^ (1 + (Nat.digits 2 i).sum) := by
  unfold a131136
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  obtain ⟨e, m, hm, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero i) 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (i.factorial) = e := by
    rw [hfac, padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have hL := sub_one_mul_padicValNat_factorial (p := 2) i
  rw [hv] at hL
  have hs := Nat.digit_sum_le 2 i
  set s := (Nat.digits 2 i).sum with hsdef
  have he : e + s = i := by norm_num at hL; omega
  have hN : ¬ 2 ∣ m * (2 ^ (i + 1) - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h1 | h1
    · exact hm h1
    · have := Nat.one_le_two_pow (n := i)
      rw [pow_succ] at h1
      omega
  have hcop : Nat.Coprime (m * (2 ^ (i + 1) - 1)) (2 ^ (1 + s)) :=
    Nat.Coprime.pow_right _
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hN))
  have hx : ((i.factorial : ℕ) : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (i + 1))
      = (((m * (2 ^ (i + 1) - 1) : ℕ) : ℤ) : ℚ) / (((2 ^ (1 + s) : ℕ) : ℤ) : ℚ) := by
    have h1 : ((i.factorial : ℕ) : ℚ) = 2 ^ e * m := by rw [hfac]; push_cast; ring
    have h2 : (2 : ℚ) ^ (i + 1) = 2 ^ e * 2 ^ (1 + s) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (1 : ℚ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    have h4 : (((2 ^ (i + 1) - 1 : ℕ)) : ℚ) = 2 ^ (i + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
    rw [h1]
    push_cast
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast
    rw [inv_pow, h2]
    field_simp
  rw [hx]
  have := Rat.den_div_eq_of_coprime (a := ((m * (2 ^ (i + 1) - 1) : ℕ) : ℤ))
    (b := ((2 ^ (1 + s) : ℕ) : ℤ)) (by positivity) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  have h5 : (((((m * (2 ^ (i + 1) - 1) : ℕ) : ℤ) : ℚ) / (((2 ^ (1 + s) : ℕ) : ℤ) : ℚ)).den : ℤ)
      = ((2 ^ (1 + s) : ℕ) : ℤ) := by
    have := this
    push_cast at this ⊢
    exact this
  exact_mod_cast h5

end OMA.S_oeis_a080978

theorem OMA.solution : type_of% @OMA.S_oeis_a080978.main := by
  intro n
  unfold OMA.S_oeis_a080978.a080978 OMA.S_oeis_a080978.a006046
  rw [Finset.sum_range_succ']
  have h0 : OMA.S_oeis_a080978.a131136 0 = 1 := by simp [OMA.S_oeis_a080978.a131136]
  rw [h0, Finset.mul_sum]
  simp only [OMA.S_oeis_a080978.den_formula]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by rw [pow_add]; ring)
