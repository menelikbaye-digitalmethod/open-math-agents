import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-! Samir Siksek, *Explicit Chabauty over number fields*, section 6, cases I.1
and I.2. With the sum of cubes convention here, the two factors are
`(u + v) / 2` and `u ^ 2 - u * v + v ^ 2`. Ramification at three gives
the second curve. The case `z = 0` is handled before dividing.

https://doi.org/10.2140/ant.2013.7.765 -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1

/-- The two possible distributions of the factor three in the fifth power. -/
def H1 : Prop :=
  ∀ u v z : ℤ, u.natAbs.Coprime v.natAbs → u % 2 = 1 → v % 2 = 1 →
    u ^ 3 + v ^ 3 = 2 * z ^ 5 → z ≠ 0 → ∃ a b : ℤ, a ≠ 0 ∧
      ((u + v = 2 * a ^ 5 ∧ u ^ 2 - u * v + v ^ 2 = b ^ 5) ∨
        (u + v = 2 * 81 * a ^ 5 ∧ u ^ 2 - u * v + v ^ 2 = 3 * b ^ 5))

/-- Siksek's first genus-two curve has only the affine point (1, 0). -/
def H2 : Prop := ∀ x y : ℚ, y ^ 2 = 3 * (x ^ 5 - 1) → y = 0

/-- Siksek's second genus-two curve has no affine rational point. -/
def H3 : Prop := ∀ x y : ℚ, y ^ 2 ≠ x ^ 5 - 3 ^ 7

/-- The odd-cube branch gives the sharp bound two, attained at (1, -1, 0). -/
theorem cube_gap_le_two (hFactor : H1) (hOne : H2) (hThree : H3)
    (u v z : ℤ) (hcop : u.natAbs.Coprime v.natAbs) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (he : u ^ 3 + v ^ 3 = 2 * z ^ 5) : (v ^ 3 - u ^ 3).natAbs ≤ 2 := by
  by_cases hz : z = 0
  · have hu0 : u ≠ 0 := by omega
    have hcof : u ^ 2 - u * v + v ^ 2 ≠ 0 := by
      have hident : 2 * (u ^ 2 - u * v + v ^ 2) = u ^ 2 + v ^ 2 + (u - v) ^ 2 := by ring
      intro h
      rw [h, mul_zero] at hident
      linarith only [hident, sq_pos_of_ne_zero hu0, sq_nonneg v, sq_nonneg (u - v)]
    have hf : (u + v) * (u ^ 2 - u * v + v ^ 2) = 0 := by
      calc
        _ = u ^ 3 + v ^ 3 := by ring
        _ = 0 := by simp [he, hz]
    have hsum := (mul_eq_zero.mp hf).resolve_right hcof
    have hv' : v = -u := by omega
    have hnat : u.natAbs = 1 := by simpa [hv', Nat.coprime_self] using hcop
    have hlo : -1 ≤ u := by omega
    have hhi : u ≤ 1 := by omega
    rw [hv']
    interval_cases u <;> decide
  let c := (u - v) / 2
  have hc : u - v = 2 * c := by dsimp [c]; omega
  have ident : (u + v) ^ 2 + 3 * (u - v) ^ 2 = 4 * (u ^ 2 - u * v + v ^ 2) := by ring
  obtain ⟨a, b, ha0, hcase⟩ := hFactor u v z hcop hu hv he hz
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h : (a : ℚ)^10 + 3 * (c : ℚ)^2 = (b : ℚ)^5 := by
      have hi : a ^ 10 + 3 * c ^ 2 = b ^ 5 := by
        rw [ha, hc, hb] at ident
        ring_nf at ident ⊢
        linarith only [ident]
      exact_mod_cast hi
    have hpoint : (3 * (c : ℚ) / (a : ℚ)^5)^2 = 3 * (((b : ℚ) / (a : ℚ)^2)^5 - 1) := by
      field_simp [haq]
      linear_combination h
    have hy := hOne _ _ hpoint
    have hc0q : (c : ℚ) = 0 := by
      have hh := (div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero _ haq)
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hc0 : c = 0 := by exact_mod_cast hc0q
    have huv : u = v := by omega
    simp [huv]
  · have h : (3 : ℚ)^7 * (a : ℚ)^10 + (c : ℚ)^2 = (b : ℚ)^5 := by
      have hi : (3 : ℤ)^7 * a ^ 10 + c ^ 2 = b ^ 5 := by
        rw [ha, hc, hb] at ident
        ring_nf at ident ⊢
        linarith only [ident]
      exact_mod_cast hi
    have hpoint : ((c : ℚ) / (a : ℚ)^5)^2 = ((b : ℚ) / (a : ℚ)^2)^5 - 3 ^ 7 := by
      field_simp [haq]
      linear_combination h
    exact (hThree _ _ hpoint).elim

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro hFactor hOne hThree u v z hcop hu hv he
  exact (cube_gap_le_two hFactor hOne hThree u v z hcop hu hv he).trans (by decide)

namespace BealSiksek

theorem factor_odd_cubes {u v z : ℤ} (hc : u.natAbs.Coprime v.natAbs)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hz : z ≠ 0)
    (he : u ^ 3 + v ^ 3 = 2 * z ^ 5) :
    ∃ A D : ℤ, u + v = 2 * A ∧ u ^ 2 - u * v + v ^ 2 = A ^ 2 + 3 * D ^ 2 ∧
      A.natAbs.Coprime D.natAbs ∧ A ≠ 0 ∧ A * (A ^ 2 + 3 * D ^ 2) = z ^ 5 := by
  let A := (u + v) / 2
  let D := (u - v) / 2
  have hu' : u = A + D := by dsimp [A, D]; omega
  have hv' : v = A - D := by dsimp [A, D]; omega
  have hq : u ^ 2 - u * v + v ^ 2 = A ^ 2 + 3 * D ^ 2 := by
    rw [hu', hv']; ring
  have hprod : A * (A ^ 2 + 3 * D ^ 2) = z ^ 5 := by
    rw [hu', hv'] at he
    ring_nf at he ⊢
    linarith only [he]
  refine ⟨A, D, by omega, hq, ?_, ?_, hprod⟩
  · apply Nat.coprime_of_dvd
    intro p hp hA hD
    have hA' := Int.natCast_dvd.mpr hA
    have hD' := Int.natCast_dvd.mpr hD
    have hpu : p ∣ u.natAbs := Int.natCast_dvd.mp (hu' ▸ dvd_add hA' hD')
    have hpv : p ∣ v.natAbs := Int.natCast_dvd.mp (hv' ▸ dvd_sub hA' hD')
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
  · intro h
    rw [h, zero_mul] at hprod
    exact pow_ne_zero 5 hz hprod.symm

theorem coprime_unscaled_cofactor {A D : ℤ}
    (hAD : A.natAbs.Coprime D.natAbs) (hA : ¬ (3 : ℤ) ∣ A) :
    A.natAbs.Coprime (A ^ 2 + 3 * D ^ 2).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpQ
  have hpa' : (p : ℤ) ∣ A := Int.natCast_dvd.mpr hpa
  have hpQ' : (p : ℤ) ∣ A ^ 2 + 3 * D ^ 2 := Int.natCast_dvd.mpr hpQ
  have hprod : (p : ℤ) ∣ 3 * D ^ 2 := by
    have h := dvd_sub hpQ' (dvd_pow hpa' (by decide : (2 : ℕ) ≠ 0))
    rwa [add_sub_cancel_left] at h
  have hprod' : p ∣ 3 * D.natAbs ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide]
      using Int.natCast_dvd.mp hprod
  rcases hp.dvd_mul.mp hprod' with hp3 | hpD
  · have he : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst p
    exact hA hpa'
  · exact hp.not_dvd_one (hAD.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpD))

theorem coprime_scaled_cofactor {A D : ℤ}
    (hAD : A.natAbs.Coprime D.natAbs) (hA : (3 : ℤ) ∣ A) :
    ∃ B : ℤ, A ^ 2 + 3 * D ^ 2 = 3 * B ∧ A.natAbs.Coprime B.natAbs ∧ ¬ (3 : ℤ) ∣ B := by
  obtain ⟨a, ha⟩ := hA
  let B := 3 * a ^ 2 + D ^ 2
  have h3D : ¬ (3 : ℤ) ∣ D := by
    intro hd
    exact Nat.prime_three.not_dvd_one
      (hAD.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp (show ((3 : ℕ) : ℤ) ∣ A from ⟨a, ha⟩))
        (Int.natCast_dvd.mp hd))
  have h3B : ¬ (3 : ℤ) ∣ B := by
    intro hb
    have hd : (3 : ℤ) ∣ D ^ 2 := by
      have h := dvd_sub hb (dvd_mul_right (3 : ℤ) (a ^ 2))
      change (3 : ℤ) ∣ 3 * a ^ 2 + D ^ 2 - 3 * a ^ 2 at h
      rwa [add_sub_cancel_left] at h
    exact h3D (Int.natCast_dvd.mpr (Nat.prime_three.dvd_of_dvd_pow
      (by simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hd)))
  refine ⟨B, by rw [ha]; dsimp [B]; ring, ?_, h3B⟩
  apply Nat.coprime_of_dvd
  intro p hp hpA hpB
  have hpAa : p ∣ 3 * a.natAbs := by
    simpa only [ha, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] using hpA
  rcases hp.dvd_mul.mp hpAa with hp3 | hpa
  · have he : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst p
    exact h3B (Int.natCast_dvd.mpr hpB)
  · have hpa' : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
    have hpB' : (p : ℤ) ∣ B := Int.natCast_dvd.mpr hpB
    have hD : (p : ℤ) ∣ D ^ 2 := by
      have h := dvd_sub hpB' (dvd_mul_of_dvd_right (dvd_pow hpa' (by decide : (2 : ℕ) ≠ 0)) 3)
      change (p : ℤ) ∣ 3 * a ^ 2 + D ^ 2 - 3 * a ^ 2 at h
      rwa [add_sub_cancel_left] at h
    have hD' : p ∣ D.natAbs ^ 2 := by
      simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hD
    exact hp.not_dvd_one (hAD.gcd_eq_one ▸ Nat.dvd_gcd hpA (hp.dvd_of_dvd_pow hD'))

/-- Two coprime integer factors of a fifth power are both fifth powers. -/
theorem fifth_roots_of_coprime_product {A B W : ℤ}
    (hcop : IsCoprime A B) (he : A * B = W ^ 5) :
    ∃ a b : ℤ, A = a ^ 5 ∧ B = b ^ 5 := by
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide) he
  obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop.symm (by decide)
    ((mul_comm B A).trans he)
  exact ⟨a, b, ha, hb⟩

/-- In the ramified case, move one factor of three to the first factor
before extracting the two coprime fifth powers. -/
theorem ramified_fifth_roots {A Q W B : ℤ} (he : A * Q = W ^ 5)
    (hQ : Q = 3 * B) (hA : A ≠ 0) (hnat : A.natAbs.Coprime B.natAbs)
    (hB3 : ¬ (3 : ℤ) ∣ B) :
    ∃ a b : ℤ, a ≠ 0 ∧ A = 81 * a ^ 5 ∧ Q = 3 * b ^ 5 := by
  have hab : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    exact hnat.gcd_eq_one
  have h3b : IsCoprime (3 : ℤ) B := Int.prime_three.coprime_iff_not_dvd.mpr hB3
  have hprod : (3 * A) * B = W ^ 5 := by
    rw [← he, hQ]
    ring
  obtain ⟨c, b, hc, hb⟩ := fifth_roots_of_coprime_product (h3b.mul_left hab) hprod
  have h3c : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow (hc ▸ dvd_mul_right 3 A)
  obtain ⟨a, ha⟩ := h3c
  have hA5 : A = 81 * a ^ 5 := by
    have h := hc.trans (congrArg (fun z : ℤ => z ^ 5) ha)
    rw [mul_pow] at h
    norm_num at h
    omega
  refine ⟨a, b, ?_, hA5, hQ.trans (congrArg (fun z : ℤ => 3 * z) hb)⟩
  rintro rfl
  exact hA (by simpa using hA5)

end BealSiksek

/-- The arithmetic input of the descent holds unconditionally. -/
theorem fifth_power_factorization : H1 := by
  intro u v z huv hu hv he hz
  obtain ⟨A, D, hs, hq, hAD, hA, hprod⟩ := BealSiksek.factor_odd_cubes huv hu hv hz he
  by_cases hthree : (3 : ℤ) ∣ A
  · obtain ⟨B, hB, hAB, h3B⟩ := BealSiksek.coprime_scaled_cofactor hAD hthree
    obtain ⟨a, b, ha, hA5, hQ5⟩ := BealSiksek.ramified_fifth_roots hprod hB hA hAB h3B
    refine ⟨a, b, ha, Or.inr ⟨?_, hq.trans hQ5⟩⟩
    rw [hs, hA5]
    ring
  · have hAQ := BealSiksek.coprime_unscaled_cofactor hAD hthree
    have hcop : IsCoprime A (A ^ 2 + 3 * D ^ 2) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact hAQ.gcd_eq_one
    obtain ⟨a, b, hA5, hQ5⟩ := BealSiksek.fifth_roots_of_coprime_product hcop hprod
    refine ⟨a, b, ?_, Or.inl ⟨by rw [hs, hA5], hq.trans hQ5⟩⟩
    rintro rfl
    exact hA (by simpa using hA5)

/-- Only the two rational-point classifications remain. -/
theorem from_curve_classifications : H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1.H1 :=
  main fifth_power_factorization

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1
