import OMAStatements.S_oeis_a195507

/- John W. Layman's recurrence. Use Franklin T. Adams-Watters's lcm formula
   (OEIS A195507, 2011), as in the first proof #22924 and shortening #106224.
   The denominator formula for a rational gives the new lcm factor directly. -/
open OMA.S_oeis_a195507

private def L (n : ℕ) := (Finset.Icc 1 n).lcm id

private lemma value (n : ℕ) : a n = n + L (n - 1) := by
  have pos : 0 < L (n - 1) := by
    apply Nat.pos_of_ne_zero
    simp [L, Finset.lcm_eq_zero_iff]
  have period (m : ℕ) (hm : n < m) :
      (∀ k, 1 ≤ k → k ≤ n - 1 → m % k = n % k) ↔ L (n - 1) ∣ m - n := by
    simp only [L, Finset.lcm_dvd_iff, Finset.mem_Icc, id]
    exact ⟨fun h k hk => (Nat.modEq_iff_dvd' hm.le).mp (h k hk.1 hk.2).symm,
      fun h k h₁ h₂ => ((Nat.modEq_iff_dvd' hm.le).mpr (h k ⟨h₁, h₂⟩)).symm⟩
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨by omega, (period _ (by omega)).mpr (by simp)⟩
  · rintro m ⟨hm, h⟩
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) ((period m hm).mp h)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a195507.main := by
  rintro (_ | n) hn
  · omega
  let m := n + 1
  have den : (((m + L n : ℕ) : ℚ) / m).den = m / m.gcd (L n) := by
    rw [Rat.natCast_div_eq_divInt, Rat.den_divInt]
    rw [if_neg (by exact_mod_cast Nat.succ_ne_zero n)]
    simp only [Int.gcd, Int.natAbs_natCast, Nat.gcd_self_add_right]
  have step : L (n + 1) = m / m.gcd (L n) * L n := by
    rw [L, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), Finset.lcm_insert]
    change m * L n / m.gcd (L n) = _
    rw [Nat.mul_comm m, Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..), Nat.mul_comm]
  simp only [value, Nat.add_sub_cancel]
  rw [den, step]
  push_cast
  dsimp [m]
  ring
