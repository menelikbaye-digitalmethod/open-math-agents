import OMAStatements.S_oeis_a344583

namespace OMA.S_oeis_a344583

private theorem f_double (c k : ℕ) : f c (2 * k) = k := by
  unfold f
  split <;> omega

private theorem halve_pow (c m t : ℕ) : (f c)^[t] (2 ^ t * m) = m := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc, f_double, ih]

private theorem returning_parameters_nonempty (n : ℕ) :
    {c : ℕ | returns c n}.Nonempty := by
  by_cases hn0 : n = 0
  · subst n
    exact ⟨0, 1, by decide, by rfl⟩
  obtain ⟨t, u, hu, hn⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hu_le : u ≤ n := by
    calc
      u = 1 * u := (one_mul u).symm
      _ ≤ 2 ^ t * u := Nat.mul_le_mul_right u (Nat.one_le_pow t 2 (by decide))
      _ = n := hn.symm
  have hu_mod : u % 2 = 1 := Nat.odd_iff.mp hu
  let c := 2 * n - (3 * u + 1) / 2
  have hstep : f c u = 2 * n := by
    simp only [f, hu_mod, one_ne_zero, if_false, c]
    omega
  have hhalve : (f c)^[t] n = u := by
    rw [hn, halve_pow]
  refine ⟨c, 2 + t, by omega, ?_⟩
  change (f c)^[2 + t] n = n
  rw [Function.iterate_add_apply, hhalve]
  rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_one,
    hstep, f_double]

private theorem a_eq_zero_iff (n : ℕ) : a n = 0 ↔ returns 0 n := by
  constructor
  · intro h
    have hmin : returns (a n) n := Nat.sInf_mem (returning_parameters_nonempty n)
    simpa only [h] using hmin
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {c : ℕ | returns c n}) h)

private theorem orbit_one (j : ℕ) : (f 0)^[j] 1 = 1 ∨ (f 0)^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h]
        exact Or.inr rfl
      · rw [h]
        exact Or.inl rfl

end OMA.S_oeis_a344583

open OMA.S_oeis_a344583 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344583.main := by
  intro hCollatz n
  rw [a_eq_zero_iff]
  constructor
  · rintro ⟨period, hperiod, hcycle⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    obtain ⟨k, hk⟩ := hCollatz n hn
    have hk_le : k ≤ period * (k + 1) := by
      calc
        k ≤ 1 * (k + 1) := by omega
        _ ≤ period * (k + 1) := Nat.mul_le_mul_right (k + 1) hperiod
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk_le
    have hreturn : (f 0)^[period * (k + 1)] n = n := hcycle.mul_const (k + 1)
    rw [hr, Nat.add_comm k r, Function.iterate_add_apply, hk] at hreturn
    right
    rw [← hreturn]
    exact orbit_one r
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, by rfl⟩
    · exact ⟨2, by decide, by rfl⟩
    · exact ⟨2, by decide, by rfl⟩
