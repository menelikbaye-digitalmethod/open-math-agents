import OMAStatements.S_oeis_a299290
import Mathlib

/-!
OEIS A299290. The inner sum is `interiorLayers r m = 4 r m - m (m + 1)`, so
`shell (2 t + 1) = 26 t ^ 2 + 26 t + 8` and `shell (2 t + 2) = 26 (t + 1) ^ 2 + 2`. Induction on `n`
with `a (n + 1) = a n + shell (n + 1)` gives the two closed forms for even and odd `n`; the
recurrence follows from them by parity, and the generating function by comparing coefficients.
-/

namespace OMA.A299290

open OMA.S_oeis_a299290 PowerSeries

lemma interiorLayers_eq (r m : ℕ) :
    interiorLayers r m = 4 * (r : ℚ) * m - (m : ℚ) * ((m : ℚ) + 1) := by
  unfold interiorLayers
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma shell_odd (t : ℕ) : shell (2 * t + 1) = 26 * (t : ℚ) ^ 2 + 26 * t + 8 := by
  have e1 : (2 * t + 1) / 2 = t := by omega
  have e2 : (2 * t + 2) / 2 = t + 1 := by omega
  rw [shell, interiorLayers_eq, e1, e2]
  push_cast
  ring

lemma shell_even (t : ℕ) : shell (2 * t + 1 + 1) = 26 * ((t : ℚ) + 1) ^ 2 + 2 := by
  have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have e2 : (2 * t + 1 + 2) / 2 = t + 1 := by omega
  rw [shell, interiorLayers_eq, e1, e2]
  push_cast
  ring

lemma a_succ (n : ℕ) : a (n + 1) = a n + shell (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a_closed (n : ℕ) :
    (Even n → a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (Odd n → a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp [a, shell]
  | succ n ih =>
    constructor
    · intro he
      have ho : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
      obtain ⟨t, rfl⟩ := ho
      rw [a_succ, ih.2 ⟨t, rfl⟩, shell_even]
      push_cast
      ring
    · intro ho
      have he : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
      obtain ⟨t, ht⟩ := he
      have hn : n = 2 * t := by omega
      subst hn
      rw [a_succ, ih.1 ⟨t, by ring⟩, shell_odd]
      push_cast
      ring

lemma hE (n : ℕ) (h : Even n) :
    a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 := (a_closed n).1 h

lemma hO (n : ℕ) (h : Odd n) :
    a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 := (a_closed n).2 h

lemma rec5 (m : ℕ) :
    a (m + 5) = 3 * a (m + 4) - 2 * a (m + 3) - 2 * a (m + 2) + 3 * a (m + 1) - a m := by
  rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [hO (s + s + 5) ⟨s + 2, by ring⟩, hE (s + s + 4) ⟨s + 2, by ring⟩,
      hO (s + s + 3) ⟨s + 1, by ring⟩, hE (s + s + 2) ⟨s + 1, by ring⟩,
      hO (s + s + 1) ⟨s, by ring⟩, hE (s + s) ⟨s, rfl⟩]
    push_cast
    ring
  · rw [hE (2 * s + 1 + 5) ⟨s + 3, by ring⟩, hO (2 * s + 1 + 4) ⟨s + 2, by ring⟩,
      hE (2 * s + 1 + 3) ⟨s + 2, by ring⟩, hO (2 * s + 1 + 2) ⟨s + 1, by ring⟩,
      hE (2 * s + 1 + 1) ⟨s + 1, by ring⟩, hO (2 * s + 1) ⟨s, rfl⟩]
    push_cast
    ring

lemma a0 : a 0 = 1 := by rw [hE 0 ⟨0, rfl⟩]; norm_num
lemma a1 : a 1 = 9 := by rw [hO 1 ⟨0, rfl⟩]; norm_num
lemma a2 : a 2 = 37 := by rw [hE 2 ⟨1, rfl⟩]; norm_num
lemma a3 : a 3 = 97 := by rw [hO 3 ⟨1, rfl⟩]; norm_num
lemma a4 : a 4 = 203 := by rw [hE 4 ⟨2, rfl⟩]; norm_num

lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_C_mul_X_pow' (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℚ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A299290

open OMA.S_oeis_a299290 OMA.A299290 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299290.main := by
  refine ⟨?_, fun n hn => hE n hn, fun n hn => hO n hn, ?_⟩
  · show PowerSeries.mk a * ((1 - (X : PowerSeries ℚ)) ^ 4 * (1 + X)) =
      1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4
    have hP : ((1 - X) ^ 4 * (1 + X) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-3) * X ^ 1 + C 2 * X ^ 2 + C 2 * X ^ 3 + C (-3) * X ^ 4 +
          C 1 * X ^ 5 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) =
        C 1 * X ^ 0 + C 6 * X ^ 1 + C 12 * X ^ 2 + C 6 * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_ofNat, map_one]
      ring
    rw [hP, hQ]
    ext n
    simp only [mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h0 : 0 ≤ m + 5 := by omega
      have h1 : 1 ≤ m + 5 := by omega
      have h2 : 2 ≤ m + 5 := by omega
      have h3 : 3 ≤ m + 5 := by omega
      have h4 : 4 ≤ m + 5 := by omega
      have h5 : 5 ≤ m + 5 := by omega
      have n0 : ¬ m + 5 = 0 := by omega
      have n1 : ¬ m + 5 = 1 := by omega
      have n2 : ¬ m + 5 = 2 := by omega
      have n3 : ¬ m + 5 = 3 := by omega
      have n4 : ¬ m + 5 = 4 := by omega
      have e0 : m + 5 - 0 = m + 5 := by omega
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e2 : m + 5 - 2 = m + 3 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      have e5 : m + 5 - 5 = m := by omega
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_neg n0, if_neg n1,
        if_neg n2, if_neg n3, if_neg n4, e0, e1, e2, e3, e4, e5, rec5 m]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    have e5 : m + 5 - 5 = m := by omega
    rw [e1, e2, e3, e4, e5]
    exact rec5 m
