import OMAReductions.R_mo_280123_R1
-- Step mo-280123.R1.H1: hypothesis H1 of reduction mo-280123.R1
-- Credit: @muhuuh

/-- `2a ≤ a² + 1`, from `(a - 1)² ≥ 0`. -/
lemma two_mul_le_sq_add_one (a : ℕ) : 2 * a ≤ a ^ 2 + 1 := by
  have h : (2 : ℤ) * a ≤ (a : ℤ) ^ 2 + 1 := by nlinarith [sq_nonneg ((a : ℤ) - 1)]
  exact_mod_cast h

theorem OMA.solution : OMA.R_mo_280123_R1.H1 := by
  rintro m n k hm hn ⟨a, b, ha, hb, hk, hP, h2⟩
  subst hk
  have hdk := Nat.gcd_dvd_left (a + b) (m + n)
  have hdmn := Nat.gcd_dvd_right (a + b) (m + n)
  -- `m a² + n b² = (m + n) a² + n (b - a)(a + b)`
  have hdP : Nat.gcd (a + b) (m + n) ∣ m * a ^ 2 + n * b ^ 2 := by
    have hz : ((Nat.gcd (a + b) (m + n) : ℕ) : ℤ) ∣ ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ) := by
      have e : ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ) =
          ((m + n : ℕ) : ℤ) * (a : ℤ) ^ 2 + (n : ℤ) * ((b : ℤ) - a) * ((a + b : ℕ) : ℤ) := by
        push_cast; ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdmn) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdk) _)
    exact Int.natCast_dvd_natCast.mp hz
  rcases hP.eq_one_or_self_of_dvd _ hdP with h | h
  · exact h
  · exfalso
    have hPk : m * a ^ 2 + n * b ^ 2 ≤ a + b := by
      rw [← h]
      exact Nat.le_of_dvd (by omega) hdk
    have h1 : a ^ 2 ≤ m * a ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h1' : b ^ 2 ≤ n * b ^ 2 := Nat.le_mul_of_pos_left _ hn
    have hsa := two_mul_le_sq_add_one a
    have hsb := two_mul_le_sq_add_one b
    linarith
