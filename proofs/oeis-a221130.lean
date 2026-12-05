import OMAStatements.S_oeis_a221130

open OMA.S_oeis_a221130

abbrev F (N m : ℕ) := ∃ h, 0 < h ∧ h < 2 ^ m ∧ N = h * 2 ^ m + m

theorem L {N m} : F N m → IsForm (N + 1) → F (N + 1) (m + 1) := fun ⟨h, a, b, c⟩ ⟨k, g, _, d, e, f⟩ => by
  have := And.intro (@Nat.lt_two_pow_self m) (@Nat.lt_two_pow_self k)
  have := And.intro (Nat.le_mul_of_pos_left (2 ^ m) a) (Nat.le_mul_of_pos_left (2 ^ k) d)
  have : N < 2 ^ (m + m) := by rw [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ m) b]
  have : N < 2 ^ (k + k) := by rw [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ k) e]
  rcases lt_trichotomy k (m + 1) with p | rfl | p
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_mul_left _ g) ((pow_dvd_pow 2 (by omega : k ≤ m)).mul_left h))
    have := (pow_lt_pow_iff_right₀ one_lt_two).1 (show 2 ^ m < 2 ^ (k + k) by omega)
    omega
  · exact ⟨g, d, e, f⟩
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_mul_left _ h) ((pow_dvd_pow 2 (by omega : m ≤ k)).mul_left g))
    have := (pow_le_pow_iff_right₀ one_lt_two).1 (show 2 ^ k ≤ 2 ^ (m + m) by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a221130.main := fun n hn => by
  refine ⟨fun i hi => ⟨n + i, 2 ^ (n - 1 - i), by omega, Nat.one_le_two_pow,
      Nat.pow_lt_pow_right one_lt_two (by omega), ?_⟩, fun w hw => ?_⟩
  · rw [a, ← pow_add, show n - 1 - i + (n + i) = 2 * n - 1 by omega]; omega
  obtain ⟨m, h, -, H⟩ := hw 0 hn
  obtain ⟨g, b, -, c⟩ := (fun i => Nat.rec (fun _ => ⟨h, H⟩)
    (fun i ih hi => L (ih (by omega)) (hw _ hi)) i : ∀ i < n, F (w + i) (m + i)) (n - 1) (by omega)
  have := Nat.le_mul_of_pos_left (2 ^ (m + (n - 1))) b
  have := Nat.mul_lt_mul_of_pos_right H.2.1 (Nat.two_pow_pos m)
  rw [← pow_add] at this
  have := (pow_lt_pow_iff_right₀ one_lt_two).1 (show 2 ^ (m + (n - 1)) < 2 ^ (m + m) by omega)
  have := Nat.pow_le_pow_right two_pos (show 2 * n - 1 ≤ m + (n - 1) by omega)
  rw [a]; omega
