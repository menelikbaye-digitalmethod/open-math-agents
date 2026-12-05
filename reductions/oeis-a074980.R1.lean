import OMAStatements.S_oeis_a074980

-- Reduction oeis-a074980.R1 of A074980: Numbers which are not of the form m^p - n^q where p = 2 or 3, q = 2 or 3.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * Every x in 1..378 that is NOT listed is of the form: odd x and multiples of 4 as a difference
--   of two squares, and the 40 remaining x = 2 (mod 4) by explicit witnesses (for example
--   2 = 3^3 - 5^2, 74 = 99^3 - 985^2, 146 = 195^3 - 2723^2), checked by the kernel.
-- * All 55 listed x are 2 (mod 4), so none is m^2 - n^2 (squares are 0 or 1 mod 4).
-- * None of them is m^3 - n^3: writing m = n + j, x = 3 n^2 j + 3 n j^2 + j^3 forces n < 12 and
--   j < 8, and the remaining finitely many values are checked.
-- * Mod 4: m^2 = n^3 + x forces m odd and n = 3 (mod 4); m^3 = n^2 + x forces m = 3 (mod 4) and
--   n odd.
-- Left open: the two mixed cases, i.e. integral points with nonnegative X on the 110 Mordell
-- curves y^2 = X^3 + x and y^2 = X^3 - x (x listed). These are classical finite problems
-- (Mordell curves with small |k| have been solved completely in the literature).

namespace OMA.R_oeis_a074980_R1

/-- For each listed x, m^2 = n^3 + x has no solution with m odd and n = 3 (mod 4). -/
def H1 : Prop :=
  ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110, 114, 122, 130, 134,
        158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234, 238, 246, 250, 254,
        258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} :
        Finset ℕ),
    ∀ m n : ℕ, m % 2 = 1 → n % 4 = 3 → m ^ 2 ≠ n ^ 3 + x

/-- For each listed x, m^3 = n^2 + x has no solution with m = 3 (mod 4) and n odd. -/
def H2 : Prop :=
  ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110, 114, 122, 130, 134,
        158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234, 238, 246, 250, 254,
        258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} :
        Finset ℕ),
    ∀ m n : ℕ, m % 4 = 3 → n % 2 = 1 → m ^ 3 ≠ n ^ 2 + x

lemma listed_props : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234, 238, 246,
    250, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374,
    378} : Finset ℕ), x % 4 = 2 ∧ 1 ≤ x ∧ x ≤ 378 := by
  decide +kernel

lemma cube_values : ∀ n < 12, ∀ j < 8, 1 ≤ j →
    3 * (n ^ 2 * j) + 3 * (n * j ^ 2) + j ^ 3 ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78,
    82, 86, 90, 102, 110, 114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226,
    230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338,
    354, 358, 374, 378} : Finset ℕ) := by
  decide +kernel

/-- Witnesses (x, m, n, p, q) with m^p = n^q + x for the unlisted x = 2 (mod 4) up to 378. -/
lemma witnesses : ∀ w ∈ [(2, 3, 5, 3, 2), (18, 3, 3, 3, 2), (22, 7, 3, 2, 3), (26, 3, 1, 3, 2),
    (30, 83, 19, 2, 3), (38, 37, 11, 2, 3), (54, 9, 3, 2, 3), (74, 99, 985, 3, 2),
    (94, 11, 3, 2, 3), (98, 5, 3, 3, 3), (106, 11, 35, 3, 2), (118, 7, 15, 3, 2),
    (126, 15, 57, 3, 2), (138, 173, 31, 2, 3), (142, 13, 3, 2, 3), (146, 195, 2723, 3, 2),
    (150, 175, 2315, 3, 2), (154, 111, 23, 2, 3), (170, 59, 453, 3, 2), (174, 7, 13, 3, 2),
    (186, 23, 7, 2, 3), (190, 39, 11, 2, 3), (198, 15, 3, 2, 3), (218, 7, 5, 3, 3),
    (222, 7, 11, 3, 2), (242, 11, 33, 3, 2), (262, 7, 9, 3, 2), (270, 39, 243, 3, 2),
    (282, 25, 7, 2, 3), (286, 23, 109, 3, 2), (294, 7, 7, 3, 2), (298, 19, 81, 3, 2),
    (318, 7, 5, 3, 2), (334, 7, 3, 3, 2), (342, 7, 1, 3, 2), (346, 61, 15, 2, 3),
    (350, 41, 11, 2, 3), (362, 27, 139, 3, 2), (366, 85, 19, 2, 3), (370, 11, 31, 3, 2)],
    (w.2.2.2.1 = 2 ∨ w.2.2.2.1 = 3) ∧ (w.2.2.2.2 = 2 ∨ w.2.2.2.2 = 3) ∧
      w.2.1 ^ w.2.2.2.1 = w.2.2.1 ^ w.2.2.2.2 + w.1 := by
  decide +kernel

lemma witness_cover : ∀ x < 379, x % 4 = 2 →
    x ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110, 114, 122, 130, 134,
        158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234, 238, 246, 250, 254,
        258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} :
        Finset ℕ) →
    ∃ w ∈ [(2, 3, 5, 3, 2), (18, 3, 3, 3, 2), (22, 7, 3, 2, 3), (26, 3, 1, 3, 2),
    (30, 83, 19, 2, 3), (38, 37, 11, 2, 3), (54, 9, 3, 2, 3), (74, 99, 985, 3, 2),
    (94, 11, 3, 2, 3), (98, 5, 3, 3, 3), (106, 11, 35, 3, 2), (118, 7, 15, 3, 2),
    (126, 15, 57, 3, 2), (138, 173, 31, 2, 3), (142, 13, 3, 2, 3), (146, 195, 2723, 3, 2),
    (150, 175, 2315, 3, 2), (154, 111, 23, 2, 3), (170, 59, 453, 3, 2), (174, 7, 13, 3, 2),
    (186, 23, 7, 2, 3), (190, 39, 11, 2, 3), (198, 15, 3, 2, 3), (218, 7, 5, 3, 3),
    (222, 7, 11, 3, 2), (242, 11, 33, 3, 2), (262, 7, 9, 3, 2), (270, 39, 243, 3, 2),
    (282, 25, 7, 2, 3), (286, 23, 109, 3, 2), (294, 7, 7, 3, 2), (298, 19, 81, 3, 2),
    (318, 7, 5, 3, 2), (334, 7, 3, 3, 2), (342, 7, 1, 3, 2), (346, 61, 15, 2, 3),
    (350, 41, 11, 2, 3), (362, 27, 139, 3, 2), (366, 85, 19, 2, 3), (370, 11, 31, 3, 2)],
    w.1 = x := by
  decide +kernel

lemma natify {m n x p q : ℕ} (h : (m : ℤ) ^ p - (n : ℤ) ^ q = x) : m ^ p = n ^ q + x := by
  have h' : (m : ℤ) ^ p = (n : ℤ) ^ q + x := by linarith
  exact_mod_cast h'

lemma intify {m n x p q : ℕ} (h : m ^ p = n ^ q + x) : (m : ℤ) ^ p - (n : ℤ) ^ q = x := by
  have h' : ((m ^ p : ℕ) : ℤ) = ((n ^ q + x : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith

lemma sq_sq {m n x : ℕ} (hx : x % 4 = 2) (h : m ^ 2 = n ^ 2 + x) : False := by
  have h4 : (m % 4) ^ 2 % 4 = ((n % 4) ^ 2 % 4 + x % 4) % 4 := by
    rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h]
  rw [hx] at h4
  have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> simp at h4

lemma sq_cube {m n x : ℕ} (hx : x % 4 = 2) (h : m ^ 2 = n ^ 3 + x) : m % 2 = 1 ∧ n % 4 = 3 := by
  have h4 : (m % 4) ^ 2 % 4 = ((n % 4) ^ 3 % 4 + x % 4) % 4 := by
    rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h]
  rw [hx] at h4
  have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  have hm2 : m % 2 = m % 4 % 2 := (Nat.mod_mod_of_dvd m (by norm_num)).symm
  interval_cases hm4 : (m % 4) <;> interval_cases hn4 : (n % 4) <;> simp at h4 <;> omega

lemma cube_sq {m n x : ℕ} (hx : x % 4 = 2) (h : m ^ 3 = n ^ 2 + x) : m % 4 = 3 ∧ n % 2 = 1 := by
  have h4 : (m % 4) ^ 3 % 4 = ((n % 4) ^ 2 % 4 + x % 4) % 4 := by
    rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h]
  rw [hx] at h4
  have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  have hn2 : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  interval_cases hm4 : (m % 4) <;> interval_cases hn4 : (n % 4) <;> simp at h4 <;> omega

lemma cube_cube {m n x : ℕ} (hL : x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90,
    102, 110, 114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234,
    238, 246, 250, 254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358,
    374, 378} : Finset ℕ)) (h : m ^ 3 = n ^ 3 + x) : False := by
  obtain ⟨_, h1x, h378⟩ := listed_props x hL
  have hnm : n < m := by
    by_contra hc
    have : m ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
  have hj : 1 ≤ j := by omega
  have e : (n + j) ^ 3 = n ^ 3 + (3 * (n ^ 2 * j) + 3 * (n * j ^ 2) + j ^ 3) := by ring
  rw [e] at h
  have hx : x = 3 * (n ^ 2 * j) + 3 * (n * j ^ 2) + j ^ 3 := (Nat.add_left_cancel h).symm
  have hn : n < 12 := by
    by_contra hc
    have h1 : 12 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h1
    have h2 : n ^ 2 ≤ n ^ 2 * j := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hj8 : j < 8 := by
    by_contra hc
    have h1 : 8 ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1
    omega
  exact cube_values n hn j hj8 hj (by rw [← hx]; exact hL)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074980.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨h1x, h378, hrep⟩
    by_contra hL
    apply hrep
    unfold OMA.S_oeis_a074980.Rep
    rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
    · rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
      · -- x = 4 s with s ≥ 1: (s + 1)^2 - (s - 1)^2
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        refine ⟨u + 2, u, 2, 2, Or.inl rfl, Or.inl rfl, ?_⟩
        rw [ht, hs]
        push_cast
        ring
      · -- x = 2 (mod 4) and unlisted: explicit witness
        obtain ⟨w, hw, hwx⟩ := witness_cover x (by omega) (by omega) hL
        obtain ⟨hp, hq, he⟩ := witnesses w hw
        rw [hwx] at he
        exact ⟨w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2, hp, hq, intify he⟩
    · refine ⟨t + 1, t, 2, 2, Or.inl rfl, Or.inl rfl, ?_⟩
      rw [ht]
      push_cast
      ring
  · intro hL
    obtain ⟨h4, h1x, h378⟩ := listed_props x hL
    refine ⟨h1x, h378, ?_⟩
    unfold OMA.S_oeis_a074980.Rep
    rintro ⟨m, n, p, q, hp, hq, h⟩
    have h' := natify h
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact sq_sq h4 h'
    · obtain ⟨hm, hn⟩ := sq_cube h4 h'
      exact h1 x hL m n hm hn h'
    · obtain ⟨hm, hn⟩ := cube_sq h4 h'
      exact h2 x hL m n hm hn h'
    · exact cube_cube hL h'

end OMA.R_oeis_a074980_R1
