import OMAStatements.S_oeis_a156655
import Mathlib

namespace OMA.Helpers

/-- Thue's lemma: a short nonzero solution of `a ≡ s b (mod p)`. -/
theorem thue (p : ℕ) (hp : p.Prime) (s : ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a - s * b := by
  have hr1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hr2 : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hr3 : Nat.sqrt p * Nat.sqrt p ≠ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp ⟨Nat.sqrt p, h.symm⟩ with h1 | h1
    · rw [h1] at h
      have := hp.one_lt
      omega
    · rw [h1] at h
      have := hp.two_le
      nlinarith
  generalize Nat.sqrt p = r at hr1 hr2 hr3
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  let f : Fin (r + 1) × Fin (r + 1) → ZMod p :=
    fun uv => (((uv.1.val : ℤ) - s * (uv.2.val : ℤ) : ℤ) : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (r + 1) × Fin (r + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hr2
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx1 := x.1.isLt
  have hx2 := x.2.isLt
  have hy1 := y.1.isLt
  have hy2 := y.2.isLt
  have hrp : (r : ℤ) ^ 2 < p := by
    have h1 : r * r < p := lt_of_le_of_ne hr1 hr3
    have h2 : ((r * r : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  refine ⟨(x.1.val : ℤ) - y.1.val, (x.2.val : ℤ) - y.2.val, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hxy
    have h1 : x.1 = y.1 := Fin.ext (by have := h.1; omega)
    have h2 : x.2 = y.2 := Fin.ext (by have := h.2; omega)
    exact Prod.ext h1 h2
  · have h1 : ((x.1.val : ℤ) - y.1.val) ^ 2 ≤ (r : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    linarith
  · have h1 : ((x.2.val : ℤ) - y.2.val) ^ 2 ≤ (r : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    linarith
  · have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hf
    have e : ((x.1.val : ℤ) - y.1.val) - s * ((x.2.val : ℤ) - y.2.val)
        = -((((y.1.val : ℤ) - s * (y.2.val : ℤ))) - ((x.1.val : ℤ) - s * (x.2.val : ℤ))) := by
      ring
    rw [e]
    exact dvd_neg.mpr h

theorem nonsq (D : ℕ) (hD : ¬ IsSquare D) (a b : ℤ) (h : a ^ 2 = D * b ^ 2) : b = 0 := by
  by_contra hb
  apply hD
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h' : (a : ℚ) ^ 2 = D * (b : ℚ) ^ 2 := by exact_mod_cast h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(a : ℚ) / b, ?_⟩
  field_simp
  linarith

theorem thue_form (p : ℕ) (hp : p.Prime) (D : ℕ) (hD : ¬ IsSquare D) (s : ℤ)
    (hs : (p : ℤ) ∣ s ^ 2 - D) :
    ∃ a b c : ℤ, a ^ 2 - D * b ^ 2 = p * c ∧ c < 1 ∧ -(D : ℤ) < c ∧ c ≠ 0 := by
  obtain ⟨a, b, hne, ha, hb, hab⟩ := thue p hp s
  have hdvd : (p : ℤ) ∣ a ^ 2 - D * b ^ 2 := by
    have e : a ^ 2 - D * b ^ 2 = (a - s * b) * (a + s * b) + (s ^ 2 - D) * b ^ 2 := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hab _) (Dvd.dvd.mul_right hs _)
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hD0 : (0 : ℤ) < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · exact absurd (by rw [h]; exact ⟨0, rfl⟩ : IsSquare D) hD
    · exact_mod_cast h
  refine ⟨a, b, c, hc, ?_, ?_, ?_⟩
  · have h1 : (0 : ℤ) ≤ D * b ^ 2 := by positivity
    have h2 : (p : ℤ) * c < p * 1 := by linarith
    exact lt_of_mul_lt_mul_left h2 hp0.le
  · have h1 : (D : ℤ) * b ^ 2 < D * p := mul_lt_mul_of_pos_left hb hD0
    have h2 : (p : ℤ) * (-(D : ℤ)) < p * c := by nlinarith [sq_nonneg a]
    exact lt_of_mul_lt_mul_left h2 hp0.le
  · rintro rfl
    have h0 : a ^ 2 = D * b ^ 2 := by linarith
    have hb0 := nonsq D hD a b h0
    rw [hb0] at h0
    have ha0 : a = 0 := by simpa using h0
    rcases hne with h | h
    · exact h ha0
    · exact h hb0

theorem castp (p m : ℕ) (h : p % m = 1) : ((p : ℕ) : ZMod m) = 1 := by
  rw [← ZMod.natCast_mod, h, Nat.cast_one]

theorem sqrt_mod (p : ℕ) [Fact p.Prime] (D : ℕ) (h : IsSquare ((D : ℕ) : ZMod p)) :
    ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 - D := by
  have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, ht⟩ := h
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_zmod_val, ht]
  ring

theorem sq2 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 1) : IsSquare ((2 : ℕ) : ZMod p) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have h := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h8)
  simpa using h

theorem sq5 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h5 : p % 5 = 1) :
    IsSquare ((5 : ℕ) : ZMod p) := by
  have h5fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num), castp p 5 h5]
  exact ⟨1, by simp⟩

theorem sq10 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 1) (h5 : p % 5 = 1) :
    IsSquare ((10 : ℕ) : ZMod p) := by
  have h := (sq2 p h8).mul (sq5 p (by omega) h5)
  have e : ((10 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((5 : ℕ) : ZMod p) := by
    push_cast
    norm_num
  rw [e]
  exact h

theorem m4_5a : ∀ a b : ZMod 4, a ^ 2 - 5 * b ^ 2 ≠ -2 := by decide
theorem m3_5 : ∀ a b : ZMod 3, a ^ 2 - 5 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
theorem m4_5b : ∀ a b : ZMod 4, a ^ 2 - 5 * b ^ 2 = 0 →
    (2 * a = 0 ∧ 2 * b = 0) ∨ a - b = 0 ∨ a + b = 0 := by decide
theorem m4_5c : ∀ x z : ZMod 4, x ^ 2 - 5 * z ^ 2 = 1 → 2 * z = 0 := by decide
theorem m5_10 : ∀ a b : ZMod 5, a ^ 2 - 10 * b ^ 2 ≠ -2 ∧ a ^ 2 - 10 * b ^ 2 ≠ -3 ∧
    a ^ 2 - 10 * b ^ 2 ≠ -7 ∧ a ^ 2 - 10 * b ^ 2 ≠ -8 := by decide
theorem m4_10 : ∀ a b : ZMod 4, a ^ 2 - 10 * b ^ 2 = 0 → 2 * a = 0 ∧ 2 * b = 0 := by decide
theorem m5_10b : ∀ a b : ZMod 5, a ^ 2 - 10 * b ^ 2 = 0 → a = 0 := by decide
theorem m8_10 : ∀ a b : ZMod 8, 5 * a ^ 2 - 2 * b ^ 2 ≠ -1 := by decide
theorem m6_10 : ∀ a b : ZMod 6, a ^ 2 - 10 * b ^ 2 = 0 → a + 2 * b = 0 ∨ a - 2 * b = 0 := by
  decide
theorem m9_10 : ∀ a b : ZMod 9, a ^ 2 - 10 * b ^ 2 = 0 →
    a - b = 0 ∨ a + b = 0 ∨ (3 * a = 0 ∧ 3 * b = 0) := by decide
theorem m8_10c : ∀ x z : ZMod 8, x ^ 2 - 10 * z ^ 2 = 1 → 4 * z = 0 := by decide
theorem m8_2 : ∀ x z : ZMod 8, x ^ 2 - 2 * z ^ 2 = 1 → 4 * z = 0 := by decide
theorem m5_2 : ∀ x z : ZMod 5, x ^ 2 - 2 * z ^ 2 = 1 →
    z = 0 ∨ 2 * x + 3 * z = 0 ∨ 12 * x + 17 * z = 0 := by decide

theorem rep2 (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1) :
    ∃ x z : ℤ, (p : ℤ) = x ^ 2 - 2 * z ^ 2 := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨s, hs⟩ := sqrt_mod p 2 (sq2 p h8)
  obtain ⟨a, b, c, hc, h1, h2, h3⟩ := thue_form p hp 2 (by norm_num) s hs
  push_cast at hc h2
  have hc1 : c = -1 := by omega
  subst hc1
  exact ⟨a + 2 * b, a + b, by linear_combination hc⟩

theorem rep2' (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1) (h5 : p % 5 = 1) :
    ∃ x w : ℤ, (p : ℤ) = x ^ 2 - 2 * (10 * w) ^ 2 := by
  obtain ⟨x, z, h⟩ := rep2 p hp h8
  have key : ∃ X Z : ℤ, (p : ℤ) = X ^ 2 - 2 * Z ^ 2 ∧ (5 : ℤ) ∣ Z := by
    have hz := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at hz
    rw [castp p 5 h5] at hz
    rcases m5_2 (x : ZMod 5) (z : ZMod 5) hz.symm with h0 | h0 | h0
    · exact ⟨x, z, h, (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp h0⟩
    · refine ⟨3 * x + 4 * z, 2 * x + 3 * z, by linear_combination h, ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h0
    · refine ⟨17 * x + 24 * z, 12 * x + 17 * z, by linear_combination h, ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h0
  obtain ⟨X, Z, hXZ, h5Z⟩ := key
  have h2Z : (2 : ℤ) ∣ Z := by
    have hz := congrArg (Int.cast : ℤ → ZMod 8) hXZ
    push_cast at hz
    rw [castp p 8 h8] at hz
    have h4 := m8_2 (X : ZMod 8) (Z : ZMod 8) hz.symm
    have h4' : ((4 * Z : ℤ) : ZMod 8) = 0 := by
      push_cast
      exact h4
    have h8Z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h4'
    omega
  obtain ⟨w, hw⟩ : (10 : ℤ) ∣ Z := by omega
  exact ⟨X, w, by rw [hXZ, hw]⟩

theorem rep5 (p : ℕ) (hp : p.Prime) (h1000 : p % 1000 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 - 5 * (2 * y) ^ 2 := by
  have hfact : Fact p.Prime := Fact.mk hp
  have h4 : p % 4 = 1 := by omega
  have h5 : p % 5 = 1 := by omega
  obtain ⟨s, hs⟩ := sqrt_mod p 5 (sq5 p h4 h5)
  obtain ⟨a, b, c, hc, h1, h2, h3⟩ := thue_form p hp 5 (by norm_num) s hs
  push_cast at hc h2
  have key : ∃ X Z : ℤ, (p : ℤ) = X ^ 2 - 5 * Z ^ 2 := by
    have hcases : c = -4 ∨ c = -3 ∨ c = -2 ∨ c = -1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hz := congrArg (Int.cast : ℤ → ZMod 4) hc
      push_cast at hz
      have e4 : (4 : ZMod 4) = 0 := by decide
      have h0 : (a : ZMod 4) ^ 2 - 5 * (b : ZMod 4) ^ 2 = 0 := by
        rw [hz]
        linear_combination (-(p : ZMod 4)) * e4
      rcases m4_5b _ _ h0 with ⟨ha, hb⟩ | hab | hab
      · have ha' : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact ha
        have hb' : ((2 * b : ℤ) : ZMod 4) = 0 := by push_cast; exact hb
        have ha4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ha'
        have hb4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hb'
        obtain ⟨a', rfl⟩ : (2 : ℤ) ∣ a := by omega
        obtain ⟨b', rfl⟩ : (2 : ℤ) ∣ b := by omega
        exact ⟨2 * a' + 5 * b', a' + 2 * b', by linarith⟩
      · have hab' : ((a - b : ℤ) : ZMod 4) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hab'
        have ha : a = b + 4 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨t - b, -t, by linarith⟩
      · have hab' : ((a + b : ℤ) : ZMod 4) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hab'
        have ha : a = -b + 4 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨t + b, t, by linarith⟩
    · exfalso
      have hz := congrArg (Int.cast : ℤ → ZMod 3) hc
      push_cast at hz
      have e3 : (3 : ZMod 3) = 0 := by decide
      have h0 : (a : ZMod 3) ^ 2 - 5 * (b : ZMod 3) ^ 2 = 0 := by
        rw [hz]
        linear_combination (-(p : ZMod 3)) * e3
      obtain ⟨ha, hb⟩ := m3_5 _ _ h0
      obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
      obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb
      push_cast at hc
      have h3p : (3 : ℤ) ∣ (p : ℤ) := ⟨5 * b' ^ 2 - a' ^ 2, by linarith⟩
      have h3p' : 3 ∣ p := by exact_mod_cast h3p
      have h3e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p'
      omega
    · exfalso
      have hz := congrArg (Int.cast : ℤ → ZMod 4) hc
      push_cast at hz
      rw [castp p 4 h4] at hz
      exact m4_5a (a : ZMod 4) (b : ZMod 4) (by linear_combination hz)
    · exact ⟨2 * a + 5 * b, a + 2 * b, by linear_combination hc⟩
  obtain ⟨X, Z, hXZ⟩ := key
  have hz := congrArg (Int.cast : ℤ → ZMod 4) hXZ
  push_cast at hz
  rw [castp p 4 h4] at hz
  have h2 := m4_5c (X : ZMod 4) (Z : ZMod 4) hz.symm
  have h2' : ((2 * Z : ℤ) : ZMod 4) = 0 := by push_cast; exact h2
  have h4Z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h2'
  obtain ⟨y, rfl⟩ : (2 : ℤ) ∣ Z := by omega
  exact ⟨X, y, hXZ⟩

theorem rep10 (p : ℕ) (hp : p.Prime) (h1000 : p % 1000 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 - 10 * (2 * y) ^ 2 := by
  have hfact : Fact p.Prime := Fact.mk hp
  have h8 : p % 8 = 1 := by omega
  have h5 : p % 5 = 1 := by omega
  obtain ⟨s, hs⟩ := sqrt_mod p 10 (sq10 p h8 h5)
  obtain ⟨a, b, c, hc, h1, h2, h3⟩ := thue_form p hp 10 (by norm_num) s hs
  push_cast at hc h2
  have hz5 := congrArg (Int.cast : ℤ → ZMod 5) hc
  push_cast at hz5
  rw [castp p 5 h5] at hz5
  obtain ⟨n2, n3, n7, n8⟩ := m5_10 (a : ZMod 5) (b : ZMod 5)
  have key : ∃ X Z : ℤ, (p : ℤ) = X ^ 2 - 10 * Z ^ 2 := by
    have hcases : c = -9 ∨ c = -8 ∨ c = -7 ∨ c = -6 ∨ c = -5 ∨ c = -4 ∨ c = -3 ∨ c = -2 ∨
        c = -1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hz := congrArg (Int.cast : ℤ → ZMod 9) hc
      push_cast at hz
      have e9 : (9 : ZMod 9) = 0 := by decide
      have h0 : (a : ZMod 9) ^ 2 - 10 * (b : ZMod 9) ^ 2 = 0 := by
        rw [hz]
        linear_combination (-(p : ZMod 9)) * e9
      rcases m9_10 _ _ h0 with hab | hab | ⟨ha, hb⟩
      · have hab' : ((a - b : ℤ) : ZMod 9) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hab'
        have ha : a = b + 9 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨t - b, -t, by linarith⟩
      · have hab' : ((a + b : ℤ) : ZMod 9) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hab'
        have ha : a = -b + 9 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨t + b, t, by linarith⟩
      · have ha' : ((3 * a : ℤ) : ZMod 9) = 0 := by push_cast; exact ha
        have hb' : ((3 * b : ℤ) : ZMod 9) = 0 := by push_cast; exact hb
        have ha9 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp ha'
        have hb9 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hb'
        obtain ⟨a', rfl⟩ : (3 : ℤ) ∣ a := by omega
        obtain ⟨b', rfl⟩ : (3 : ℤ) ∣ b := by omega
        exact ⟨3 * a' + 10 * b', a' + 3 * b', by linarith⟩
    · exact absurd (by linear_combination hz5) n8
    · exact absurd (by linear_combination hz5) n7
    · have hz := congrArg (Int.cast : ℤ → ZMod 6) hc
      push_cast at hz
      have e6 : (6 : ZMod 6) = 0 := by decide
      have h0 : (a : ZMod 6) ^ 2 - 10 * (b : ZMod 6) ^ 2 = 0 := by
        rw [hz]
        linear_combination (-(p : ZMod 6)) * e6
      rcases m6_10 _ _ h0 with hab | hab
      · have hab' : ((a + 2 * b : ℤ) : ZMod 6) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hab'
        have ha : a = -(2 * b) + 6 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨b + 2 * t, t, by linarith⟩
      · have hab' : ((a - 2 * b : ℤ) : ZMod 6) = 0 := by push_cast; exact hab
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hab'
        have ha : a = 2 * b + 6 * t := by push_cast at ht; linarith
        subst ha
        exact ⟨2 * t - b, -t, by linarith⟩
    · exfalso
      have e5 : (5 : ZMod 5) = 0 := by decide
      have h0 : (a : ZMod 5) ^ 2 - 10 * (b : ZMod 5) ^ 2 = 0 := by
        linear_combination hz5 - e5
      have ha := m5_10b _ _ h0
      obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha
      push_cast at hc
      have h' : 5 * a' ^ 2 - 2 * b ^ 2 = -(p : ℤ) := by linarith
      have hz := congrArg (Int.cast : ℤ → ZMod 8) h'
      push_cast at hz
      rw [castp p 8 h8] at hz
      exact m8_10 (a' : ZMod 8) (b : ZMod 8) hz
    · have hz := congrArg (Int.cast : ℤ → ZMod 4) hc
      push_cast at hz
      have e4 : (4 : ZMod 4) = 0 := by decide
      have h0 : (a : ZMod 4) ^ 2 - 10 * (b : ZMod 4) ^ 2 = 0 := by
        rw [hz]
        linear_combination (-(p : ZMod 4)) * e4
      obtain ⟨ha, hb⟩ := m4_10 _ _ h0
      have ha' : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact ha
      have hb' : ((2 * b : ℤ) : ZMod 4) = 0 := by push_cast; exact hb
      have ha4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ha'
      have hb4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hb'
      obtain ⟨a', rfl⟩ : (2 : ℤ) ∣ a := by omega
      obtain ⟨b', rfl⟩ : (2 : ℤ) ∣ b := by omega
      exact ⟨3 * a' + 10 * b', a' + 3 * b', by linarith⟩
    · exact absurd (by linear_combination hz5) n3
    · exact absurd (by linear_combination hz5) n2
    · exact ⟨3 * a + 10 * b, a + 3 * b, by linear_combination hc⟩
  obtain ⟨X, Z, hXZ⟩ := key
  have hz := congrArg (Int.cast : ℤ → ZMod 8) hXZ
  push_cast at hz
  rw [castp p 8 h8] at hz
  have h4 := m8_10c (X : ZMod 8) (Z : ZMod 8) hz.symm
  have h4' : ((4 * Z : ℤ) : ZMod 8) = 0 := by push_cast; exact h4
  have h8Z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h4'
  obtain ⟨y, rfl⟩ : (2 : ℤ) ∣ Z := by omega
  exact ⟨X, y, hXZ⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a156655.main := by
  intro p hp h1000 d hd
  have h8 : p % 8 = 1 := by omega
  have h5 : p % 5 = 1 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨x, y, h⟩ := rep5 p hp h1000
    exact ⟨x, y, by rw [h]; ring⟩
  · obtain ⟨x, y, h⟩ := rep10 p hp h1000
    exact ⟨x, y, by rw [h]; ring⟩
  · obtain ⟨x, w, h⟩ := rep2' p hp h8 h5
    exact ⟨x, 2 * w, by rw [h]; ring⟩
  · obtain ⟨x, w, h⟩ := rep2' p hp h8 h5
    exact ⟨x, w, by rw [h]; ring⟩
