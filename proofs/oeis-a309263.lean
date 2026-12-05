import OMAStatements.S_oeis_a309263

namespace A309263Aux

open OMA.S_oeis_a309263

private theorem dvd_shape {n d : ℕ} (hd : d ∣ 4 * 5 ^ n) :
    ∃ i ≤ 2, ∃ j ≤ n, d = 2 ^ i * 5 ^ j := by
  have h : d ∣ 2 ^ 2 * 5 ^ n := hd
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hy
  exact ⟨i, hi, j, hj, rfl⟩

private theorem gap {j k : ℕ} (h : j < k) : 5 ^ j * 5 ≤ 5 ^ k :=
  pow_succ (5 : ℕ) j ▸ Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)

private theorem consecutive (n : ℕ) : ConsecutiveRatios (4 * 5 ^ n) := by
  intro a b ha hb hab hbetween
  obtain ⟨i, hi, j, hj, rfl⟩ := dvd_shape ha
  let c := if i = 2 then 5 ^ (j + 1) else 2 ^ (i + 1) * 5 ^ j
  have hp : 0 < 5 ^ j := by positivity
  have hbounds : 2 ^ i * 5 ^ j < c ∧ c ≤ b := by
    obtain ⟨u, hu, v, _, rfl⟩ := dvd_shape hb
    have hq : 0 < 5 ^ v := by positivity
    have hgap : (5 ^ j * 5 ≤ 5 ^ v) ∨ (5 ^ j = 5 ^ v) ∨ (5 ^ v * 5 ≤ 5 ^ j) := by
      rcases lt_trichotomy j v with h | rfl | h
      · exact Or.inl (gap h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (gap h))
    dsimp only [c]
    interval_cases i <;> interval_cases u <;> norm_num [pow_succ] at hab ⊢ <;> omega
  have hd : c ∣ 4 * 5 ^ n := by
    by_cases h : i = 2
    · have hjn : j + 1 ≤ n := by
        by_contra! hh
        have he : j = n := by omega
        have hle : 5 ^ (j + 1) ≤ b := by simpa [c, h] using hbounds.2
        rw [he, pow_succ] at hle
        have hm := Nat.le_of_dvd (by positivity) hb
        rw [he] at hp
        omega
      simpa [c, h] using dvd_mul_of_dvd_right (pow_dvd_pow 5 hjn) 4
    · have h4 : (4 : ℕ) = 2 ^ 2 := rfl
      simpa only [c, if_neg h, h4] using
        Nat.mul_dvd_mul (pow_dvd_pow 2 (show i + 1 ≤ 2 by omega)) (pow_dvd_pow 5 hj)
  have he : b = c := le_antisymm (le_of_not_gt (hbetween c hd hbounds.1)) hbounds.2
  rw [he]
  by_cases h : i = 2
  · exact ⟨5 ^ j, 4, by simp [h, mul_comm], by simp [c, h, pow_succ]⟩
  · exact ⟨2 ^ i * 5 ^ j, 1, by simp, by simp [c, h, pow_succ]; ring⟩

end A309263Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a309263.main := by
  intro n
  refine ⟨?_, A309263Aux.consecutive n⟩
  intro h
  have hp : Nat.Prime 3 := by decide
  rcases hp.dvd_mul.mp (dvd_trans (by decide : 3 ∣ 6) h) with h | h
  · norm_num at h
  · have := hp.dvd_of_dvd_pow h
    omega
