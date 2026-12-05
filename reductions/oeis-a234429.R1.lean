import OMAStatements.S_oeis_a234429

-- Reduction oeis-a234429.R1 of A234429: Numbers which are the digital sum of the square of some prime.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- For a prime p ≠ 3, p² ≡ 1 (mod 3), so its digital sum is ≡ 1 (mod 3); p = 3 gives 9, and a digital
-- sum of 1 would force p² to be a power of 10. Hence the terms are 4, 7, 9 and the numbers m ≥ 10 with
-- m ≡ 1 (mod 3) that occur. Both conjectures follow once every such m occurs. Since p² mod 9 is 1, 4 or 7
-- for p ≠ 3, the three steps below split that existence statement by the residue of m mod 9.

namespace OMA.R_oeis_a234429_R1

open OMA.S_oeis_a234429

/-- Every `m ≥ 10` with `m ≡ 1 (mod 9)` is the digital sum of the square of a prime. -/
def H1 : Prop := ∀ m : ℕ, 10 ≤ m → m % 9 = 1 → ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

/-- Every `m ≥ 10` with `m ≡ 4 (mod 9)` is the digital sum of the square of a prime. -/
def H2 : Prop := ∀ m : ℕ, 10 ≤ m → m % 9 = 4 → ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

/-- Every `m ≥ 10` with `m ≡ 7 (mod 9)` is the digital sum of the square of a prime. -/
def H3 : Prop := ∀ m : ℕ, 10 ≤ m → m % 9 = 7 → ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

lemma digitSum_mod_three (n : ℕ) : digitSum n % 3 = n % 3 :=
  (Nat.modEq_three_digits_sum n).symm

lemma digitSum_eq (n : ℕ) (hn : 0 < n) : digitSum n = n % 10 + digitSum (n / 10) := by
  simp [digitSum, Nat.digits_def' (by norm_num : 1 < 10) hn]

lemma eq_zero_of_digitSum_eq_zero : ∀ n : ℕ, digitSum n = 0 → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · exact h0
    · rw [digitSum_eq n hn] at h
      have := ih (n / 10) (Nat.div_lt_self hn (by norm_num)) (by omega)
      omega

lemma eq_pow_ten_of_digitSum_eq_one : ∀ n : ℕ, digitSum n = 1 → ∃ k, n = 10 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitSum] at h
    rw [digitSum_eq n hn] at h
    by_cases hm : n % 10 = 1
    · have := eq_zero_of_digitSum_eq_zero (n / 10) (by omega)
      exact ⟨0, by omega⟩
    · obtain ⟨k, hk⟩ := ih (n / 10) (Nat.div_lt_self hn (by norm_num)) (by omega)
      exact ⟨k + 1, by rw [pow_succ]; omega⟩

lemma digitSum_ne_one {p : ℕ} (hp : p.Prime) : digitSum (p ^ 2) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := eq_pow_ten_of_digitSum_eq_one _ h
  rcases k with _ | k
  · simp at hk
    exact hp.one_lt.ne' hk
  · have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ 2 by rw [hk, pow_succ]; exact Dvd.dvd.mul_left (by norm_num) _)
    have h5 : 5 ∣ p := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (show 5 ∣ p ^ 2 by
      rw [hk, pow_succ]; exact Dvd.dvd.mul_left (by norm_num) _)
    have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    have e5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h5
    omega


lemma isTerm_iff (h1 : H1) (h2 : H2) (h3 : H3) (s : ℕ) : IsTerm s ↔ (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) s := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases h3p : p = 3
    · subst h3p; right; right; left; decide
    · have hmod : p ^ 2 % 3 = 1 := by
        have : p % 3 ≠ 0 := by
          intro h0
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)
          omega
        have : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases this with h | h <;> rw [Nat.pow_mod, h]
      have hs := digitSum_mod_three (p ^ 2)
      have hne := digitSum_ne_one hp
      set s := digitSum (p ^ 2)
      show s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)
      omega
  · intro hT
    rcases hT with rfl | rfl | rfl | ⟨h10, hm⟩
    · exact ⟨2, Nat.prime_two, by decide⟩
    · exact ⟨5, by norm_num, by decide⟩
    · exact ⟨3, Nat.prime_three, by decide⟩
    · have : s % 9 = 1 ∨ s % 9 = 4 ∨ s % 9 = 7 := by omega
      rcases this with h | h | h
      · exact h1 s h10 h
      · exact h2 s h10 h
      · exact h3 s h10 h

lemma count_T (n : ℕ) (hn : 10 ≤ n) : Nat.count (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) n = 3 + (n - 8) / 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.count_succ, ih]
    by_cases h : (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) n
    · rw [if_pos h]; simp only at h; omega
    · rw [if_neg h]; simp only at h; omega

lemma nth_T (k : ℕ) : Nat.nth (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) k = if k = 0 then 4 else if k = 1 then 7 else if k = 2 then 9
    else 3 * k + 1 := by
  rcases k with _ | _ | _ | k
  · have h := Nat.nth_count (p := (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1))) (n := 4) (by decide)
    rw [show Nat.count (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) 4 = 0 by decide] at h; simpa using h
  · have h := Nat.nth_count (p := (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1))) (n := 7) (by decide)
    rw [show Nat.count (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) 7 = 1 by decide] at h; simpa using h
  · have h := Nat.nth_count (p := (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1))) (n := 9) (by decide)
    rw [show Nat.count (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) 9 = 2 by decide] at h; simpa using h
  · have hT : (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) (3 * (k + 3) + 1) := by simp only; omega
    have hc : Nat.count (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) (3 * (k + 3) + 1) = k + 3 := by
      rw [count_T _ (by omega)]; omega
    have := Nat.nth_count (p := (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1))) hT
    rw [hc] at this
    rw [this]; simp

lemma a_eq (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) :
    a n = if n ≤ 1 then 4 else if n = 2 then 7 else if n = 3 then 9 else 3 * n - 2 := by
  have hfun : IsTerm = (fun s : ℕ => s = 4 ∨ s = 7 ∨ s = 9 ∨ (10 ≤ s ∧ s % 3 = 1)) := funext fun s => propext (isTerm_iff h1 h2 h3 s)
  unfold a
  rw [hfun, nth_T]
  rcases n with _ | _ | _ | _ | n <;> simp <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a234429.main := by
  intro h1 h2 h3
  have ha := a_eq h1 h2 h3
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [ha n, ha (n - 1), ha (n - 2)]
    have e1 : ¬ n ≤ 1 := by omega
    have e2 : ¬ n - 1 ≤ 1 := by omega
    have e3 : ¬ n - 2 ≤ 1 := by omega
    simp only [e1, e2, e3, if_false]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    push_cast [show 2 ≤ 3 * n by omega, show 2 ≤ 3 * (n - 1) by omega,
      show 2 ≤ 3 * (n - 2) by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]
    ring
  · ext n
    have hsq : ((PowerSeries.X : PowerSeries ℤ) - 1) ^ 2 = 1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
      ring
    have hl : (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
        PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) -
        PowerSeries.X ^ 1 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) -
        PowerSeries.X ^ 1 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) +
        PowerSeries.X ^ 2 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) := by
      ring
    have hr : (PowerSeries.X : PowerSeries ℤ) *
        (2 * PowerSeries.X ^ 4 - PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - PowerSeries.X + 4) =
        PowerSeries.X ^ 5 + PowerSeries.X ^ 5 - PowerSeries.X ^ 4 - PowerSeries.X ^ 3 -
        PowerSeries.X ^ 2 + PowerSeries.X ^ 1 + PowerSeries.X ^ 1 + PowerSeries.X ^ 1 +
        PowerSeries.X ^ 1 := by
      ring
    rw [hsq, hl, hr]
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · simp
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · have hz : ∀ m : ℕ, 4 ≤ m → (a m : ℤ) = 3 * m - 2 := by
        intro m hm
        rw [ha m, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        push_cast [show 2 ≤ 3 * m by omega]
        ring
      rw [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by ring]
      simp only [show n + 6 - 1 = n + 5 by omega, show n + 6 - 2 = n + 4 by omega]
      split_ifs <;> first | omega | (rw [hz _ (by omega), hz _ (by omega), hz _ (by omega)]; push_cast; ring)

end OMA.R_oeis_a234429_R1
