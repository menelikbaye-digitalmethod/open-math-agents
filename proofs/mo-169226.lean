import OMAStatements.S_mo_169226
import Mathlib.Tactic

-- Credit: @pmcao
open OMA.S_mo_169226

private theorem primitive_direction (t y z w : ℤ) (ht : 0 < t) :
    ∃ m n r s q : ℤ, 0 < m ∧ 0 < q ∧ content m n r s = 1 ∧
      t = q * m ∧ y = q * n ∧ z = q * r ∧ w = q * s := by
  let d := content t y z w
  have hl : (d : ℤ) ∣ (Int.gcd t y : ℤ) := Int.gcd_dvd_left _ _
  have hr : (d : ℤ) ∣ (Int.gcd z w : ℤ) := Int.gcd_dvd_right _ _
  obtain ⟨m, hm⟩ := hl.trans (Int.gcd_dvd_left t y)
  obtain ⟨n, hn⟩ := hl.trans (Int.gcd_dvd_right t y)
  obtain ⟨r, hr'⟩ := hr.trans (Int.gcd_dvd_left z w)
  obtain ⟨s, hs⟩ := hr.trans (Int.gcd_dvd_right z w)
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    simp [hz] at hm
    omega
  have hmpos : 0 < m := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) h
    omega
  refine ⟨m, n, r, s, d, hmpos, by exact_mod_cast hd, ?_, hm, hn, hr', hs⟩
  have hscale : d = d * content m n r s := by
    change content t y z w = _
    rw [hm, hn, hr', hs]
    simp only [content, Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul]
  exact Nat.eq_of_mul_eq_mul_left hd (show d * content m n r s = d * 1 by simpa using hscale.symm)

theorem OMA.solution : type_of% @OMA.S_mo_169226.main := by
  intro b x y z w
  constructor
  · intro h
    obtain ⟨m, n, r, s, q, hm, hq, hprim, ht, hy, hz, hw⟩ :=
      primitive_direction (|x| + 1) y z w (by have := abs_nonneg x; omega)
    have hx : |x| = q * m - 1 := by omega
    refine ⟨m, n, r, s, q, hm, hq, hprim, ?_, hx, hy, hz, hw⟩
    have h1 : (q * m - 1)^2 + (q*n)^2 - (b : ℤ) * ((q*r)^2 + (q*s)^2) = 1 := by
      rw [← hx, sq_abs, ← hy, ← hz, ← hw]
      exact h
    apply mul_left_cancel₀ (ne_of_gt hq)
    unfold quad
    linear_combination h1
  · rintro ⟨m, n, r, s, q, _, _, _, h, hx, rfl, rfl, rfl⟩
    unfold quad at h ⊢
    rw [← sq_abs x, hx]
    linear_combination q * h
