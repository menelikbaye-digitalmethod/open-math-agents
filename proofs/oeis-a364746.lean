import OMAStatements.S_oeis_a364746
import Mathlib

open OMA.S_oeis_a364746

private lemma c_eq (N k : ℕ) (hk : 0 < k) :
    c N k = ⌈(((N : ℤ) + 1 - (k * (k + 1) / 2 : ℕ) : ℤ) : ℚ) / k⌉ := by
  have h2q : (2 : ℚ) * (k * (k + 1) / 2 : ℕ) = k * (k + 1) := by
    exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  unfold c; congr 1; field_simp; simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast]; linarith

private lemma ceil_step (x : ℤ) (k : ℕ) (hk : 0 < k) :
    ⌈((x + 1 : ℤ) : ℚ) / k⌉ - ⌈(x : ℚ) / k⌉ = if (k : ℤ) ∣ x then 1 else 0 := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have ce (y q : ℤ) (h1 : q * k < y) (h2 : y ≤ (q + 1) * k) : ⌈(y : ℚ) / k⌉ = q + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hk', div_le_iff₀ hk']
    have h1' : (q : ℚ) * k < y := by exact_mod_cast h1
    have h2' : (y : ℚ) ≤ (q + 1) * k := by exact_mod_cast h2
    push_cast; constructor <;> linarith
  by_cases hd : (k : ℤ) ∣ x
  · obtain ⟨q, rfl⟩ := hd
    rw [if_pos ⟨q, rfl⟩]
    have h1 : ⌈(((k : ℤ) * q : ℤ) : ℚ) / k⌉ = q := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hk', div_le_iff₀ hk']; push_cast; constructor <;> nlinarith
    rw [h1, ce ((k : ℤ) * q + 1) q (by nlinarith) (by nlinarith)]; ring
  · rw [if_neg hd]
    have hdiv := Int.mul_ediv_add_emod x k
    have h0 : 1 ≤ x % k := by
      have := Int.emod_nonneg x hkz.ne'
      have : x % k ≠ 0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
      omega
    have h1 := Int.emod_lt_of_pos x hkz
    rw [ce x (x / k) (by nlinarith) (by nlinarith),
        ce (x + 1) (x / k) (by nlinarith) (by nlinarith)]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a364746.main := by
  intro n hn
  set H := n * (n + 1) / 2
  have hH : 2 * H = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hHpos : 1 ≤ H := by nlinarith
  have hH1 : (n + 1) * (n + 2) / 2 = H + n + 1 := by
    have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (n + 1))
    change 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) at h; nlinarith
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, fun i => ?_⟩
  · unfold T A
    rw [if_pos ⟨hn, by omega⟩, if_neg (by omega), c_eq H n (by omega), c_eq H (n + 1) (by omega), hH1]
    have e1 : ⌈(((H : ℤ) + 1 - (H : ℕ) : ℤ) : ℚ) / n⌉ = 1 := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]; push_cast; constructor <;> linarith
    have e2 : ⌈(((H : ℤ) + 1 - (H + n + 1 : ℕ) : ℤ) : ℚ) / (n + 1 : ℕ)⌉ = 0 := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; push_cast; constructor <;> linarith
    rw [e1, e2]; ring
  · unfold T A
    rw [if_pos ⟨hn, by omega⟩, if_pos ⟨hn, by omega⟩, show H + 1 + i - 1 = H + i by omega]
    rw [show c (H + 1 + i) n - c (H + 1 + i) (n + 1) - (c (H + i) n - c (H + i) (n + 1)) =
        (c (H + 1 + i) n - c (H + i) n) - (c (H + 1 + i) (n + 1) - c (H + i) (n + 1)) by ring]
    rw [c_eq (H + 1 + i) n (by omega), c_eq (H + i) n (by omega),
        c_eq (H + 1 + i) (n + 1) (by omega), c_eq (H + i) (n + 1) (by omega), hH1]
    have a1 : ((H + 1 + i : ℕ) : ℤ) + 1 - (H : ℕ) = ((i : ℤ) + 1) + 1 := by push_cast; ring
    have a2 : ((H + i : ℕ) : ℤ) + 1 - (H : ℕ) = (i : ℤ) + 1 := by push_cast; ring
    have b1 : ((H + 1 + i : ℕ) : ℤ) + 1 - (H + n + 1 : ℕ) = ((i : ℤ) - n) + 1 := by push_cast; ring
    have b2 : ((H + i : ℕ) : ℤ) + 1 - (H + n + 1 : ℕ) = (i : ℤ) - n := by push_cast; ring
    rw [a1, a2, b1, b2, ceil_step _ n (by omega), ceil_step _ (n + 1) (by omega)]
    set t := i / (n * (n + 1))
    set j := i % (n * (n + 1))
    unfold S
    set q := j / (n + 1)
    set r := j % (n + 1)
    have hj : j < n * (n + 1) := Nat.mod_lt _ (by positivity)
    have hq : q < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hr : r ≤ n := by have := Nat.mod_lt j (show 0 < n + 1 by omega); omega
    have hjeq : j = q * (n + 1) + r := by rw [mul_comm]; exact (Nat.div_add_mod j _).symm
    have hieq : i = t * (n * (n + 1)) + j := by rw [mul_comm]; exact (Nat.div_add_mod i _).symm
    have hdn : (n : ℤ) ∣ (i : ℤ) + 1 ↔ r + q + 1 = n ∨ (r = n ∧ q + 1 = n) := by
      have hi1 : (i : ℤ) + 1 = ((t * (n + 1) + q : ℕ) : ℤ) * n + (r + q + 1 : ℕ) := by
        rw [hieq, hjeq]; push_cast; ring
      rw [hi1, Int.dvd_add_right (dvd_mul_left _ _), Int.ofNat_dvd]
      constructor
      · rintro ⟨k, hk⟩
        have h1 : 1 ≤ k := by nlinarith
        have h2 : k ≤ 2 := by nlinarith
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl <;> omega
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨1, by omega⟩
        · exact ⟨2, by omega⟩
    have hdn1 : ((n + 1 : ℕ) : ℤ) ∣ (i : ℤ) - n ↔ r = n := by
      have hi1 : (i : ℤ) - n = (((t * n + q : ℕ) : ℤ) - 1) * (n + 1 : ℕ) + (r + 1 : ℕ) := by
        rw [hieq, hjeq]; push_cast; ring
      rw [hi1, Int.dvd_add_right (dvd_mul_left _ _), Int.ofNat_dvd]
      constructor
      · rintro ⟨k, hk⟩
        have h1 : 1 ≤ k := by nlinarith
        have h2 : k ≤ 1 := by nlinarith
        obtain rfl : k = 1 := by omega
        omega
      · intro h; exact ⟨1, by omega⟩
    simp only [hdn, hdn1]
    by_cases h1 : r + q + 1 = n
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (show r ≠ n by intro; linarith)]; norm_num
    · by_cases h2 : r = n
      · by_cases h3 : q + 1 < n
        · rw [if_neg (show ¬(r + q + 1 = n ∨ r = n ∧ q + 1 = n) by rintro (h | ⟨-, h⟩) <;> linarith), if_pos h2, if_neg h1, if_pos ⟨h2, h3⟩]; norm_num
        · rw [if_pos (Or.inr ⟨h2, by omega⟩), if_pos h2, if_neg h1, if_neg (show ¬(r = n ∧ q + 1 < n) by rintro ⟨-, h⟩; linarith)]; norm_num
      · rw [if_neg (show ¬(r + q + 1 = n ∨ r = n ∧ q + 1 = n) by tauto), if_neg h2, if_neg h1, if_neg (show ¬(r = n ∧ q + 1 < n) by tauto)]; norm_num
