import OMAStatements.S_oeis_a204503
import Mathlib

open PowerSeries OMA.S_oeis_a204503

private noncomputable instance : DecidablePred IsTerm := Classical.decPred _

private lemma char (m : ℕ) : IsTerm m ↔ m = 1 ∨ m = 4 ∨ m = 16 ∨ ∃ t, m = 9 * t ^ 2 := by
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨j, hj⟩⟩
    have hdm := Nat.div_add_mod (k * k) 9
    have hml := Nat.mod_lt (k * k) (show 0 < 9 by omega)
    rw [hj] at hdm
    have h1 : 9 * (j * j) ≤ k * k := by omega
    have h3 : 3 * j ≤ k := by by_contra hc; have := Nat.mul_self_le_mul_self (show k + 1 ≤ 3 * j by omega); nlinarith
    have h4 : k < 3 * j + 3 := by by_contra hc; have := Nat.mul_self_le_mul_self (show 3 * j + 3 ≤ k by omega); nlinarith
    rcases (show k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 by omega) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨j, by ring⟩))
    · have : j ≤ 1 := by nlinarith
      interval_cases j <;> norm_num
    · have : j = 0 := by nlinarith
      subst this; norm_num
  · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨⟨4, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨⟨3 * t, by ring⟩, ⟨t, by rw [Nat.mul_div_cancel_left _ (by omega)]; ring⟩⟩

private lemma small {m : ℕ} (hm : m < 36) : IsTerm m ↔ m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 9 ∨ m = 16 := by
  rw [char]; constructor
  · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
    · omega
    · omega
    · omega
    · have : t ≤ 1 := by nlinarith
      interval_cases t <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl rfl))

private lemma count_small {N : ℕ} (hN : N ≤ 36) :
    Nat.count IsTerm N = ((Finset.range N).filter (fun m => m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 9 ∨ m = 16)).card := by
  rw [Nat.count_eq_card_filter_range, Finset.filter_congr fun m hm => small (by simp only [Finset.mem_range] at hm; omega)]

private lemma count_eq (t : ℕ) (ht : 2 ≤ t) : Nat.count IsTerm (9 * t ^ 2) = t + 3 := by
  induction t, ht using Nat.le_induction with
  | base => show Nat.count IsTerm 36 = 5; rw [count_small le_rfl]; decide
  | succ k hk ih =>
    rw [show 9 * (k + 1) ^ 2 = 9 * k ^ 2 + (18 * k + 9) by ring, Nat.count_add, ih]
    suffices Nat.count (fun x => IsTerm (9 * k ^ 2 + x)) (18 * k + 9) = 1 by omega
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
    refine ⟨0, ?_⟩; ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; constructor
    · rintro ⟨hx, hp⟩
      rcases (char _).1 hp with h | h | h | ⟨s, hs⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · have h1 : s ≤ k := by by_contra hc; have := Nat.mul_self_le_mul_self (show k + 1 ≤ s by omega); nlinarith
        have h2 : k ≤ s := by by_contra hc; have := Nat.mul_self_le_mul_self (show s + 1 ≤ k by omega); nlinarith
        obtain rfl : s = k := le_antisymm h1 h2; omega
    · rintro rfl; exact ⟨by omega, (char _).2 (Or.inr (Or.inr (Or.inr ⟨k, by ring⟩)))⟩

private lemma a_large (n : ℕ) (hn : 5 < n) : a n = 9 * (n - 4) ^ 2 := by
  unfold a; rw [show n - 1 = (n - 4) + 3 by omega]
  have h := Nat.nth_count ((char _).2 (Or.inr (Or.inr (Or.inr ⟨n - 4, rfl⟩))))
  rwa [count_eq (n - 4) (by omega)] at h

theorem OMA.solution : type_of% @OMA.S_oeis_a204503.main := by
  refine ⟨a_large, ?_⟩
  let c : ℕ → ℤ := fun n => if n = 0 then 0 else (a n : ℤ)
  change PowerSeries.mk c * _ = _
  ext n
  have hD : ((X - 1) ^ 3 : PowerSeries ℤ) = X ^ 3 - C 3 * X ^ 2 + C 3 * X ^ 1 - X ^ 0 := by rw [map_ofNat]; ring
  have hN : (X ^ 2 * (7 * X ^ 6 - 12 * X ^ 5 - 11 * X ^ 4 - X - 1) : PowerSeries ℤ) =
      C 7 * X ^ 8 - C 12 * X ^ 7 - C 11 * X ^ 6 - X ^ 3 - X ^ 2 := by rw [map_ofNat, map_ofNat, map_ofNat]; ring
  have nth_sm (k m : ℕ) (hm : m < 36) (h1 : m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 9 ∨ m = 16)
      (h2 : ((Finset.range m).filter (fun x => x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9 ∨ x = 16)).card = k) :
      Nat.nth IsTerm k = m := by
    have h := Nat.nth_count ((small hm).2 h1)
    rwa [count_small (by omega), h2] at h
  have cl (k : ℕ) (hk : 6 ≤ k) : c k = 9 * ((k : ℤ) - 4) ^ 2 := by
    simp only [c, if_neg (show k ≠ 0 by omega), a_large k (by omega)]
    have h4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
    rw [Nat.cast_mul, Nat.cast_pow, h4]; norm_num
  have v0 : c 0 = 0 := rfl
  have v1 : c 1 = 0 := by simp [c, a, nth_sm 0 0 (by omega) (by omega) (by decide)]
  have v2 : c 2 = 1 := by simp [c, a, nth_sm 1 1 (by omega) (by omega) (by decide)]
  have v3 : c 3 = 4 := by simp [c, a, nth_sm 2 4 (by omega) (by omega) (by decide)]
  have v4 : c 4 = 9 := by simp [c, a, nth_sm 3 9 (by omega) (by omega) (by decide)]
  have v5 : c 5 = 16 := by simp [c, a, nth_sm 4 16 (by omega) (by omega) (by decide)]
  have v6 : c 6 = 36 := by rw [cl 6 le_rfl]; norm_num
  have v7 : c 7 = 81 := by rw [cl 7 (by omega)]; norm_num
  have v8 : c 8 = 144 := by rw [cl 8 (by omega)]; norm_num
  rw [hD, hN]
  simp only [mul_add, mul_sub, map_add, map_sub, mul_left_comm (PowerSeries.mk c) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · simp only [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega, show 0 ≤ n by omega,
      show 8 ≤ n by omega, show 7 ≤ n by omega, show 6 ≤ n by omega, coeff_C,
      show n - 8 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
      show ¬(n = 3) by omega, show ¬(n = 2) by omega, ↓reduceIte,
      cl (n - 3) (by omega), cl (n - 2) (by omega), cl (n - 1) (by omega), cl (n - 0) (by omega)]
    have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [e3, e2, e1, Nat.sub_zero]; ring
