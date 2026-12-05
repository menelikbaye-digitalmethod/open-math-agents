import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1

-- Reduction DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H1.R1
-- of step DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H1
-- Credit: @galkatz373

/-!
# Euler–Jones lower bounds, unconditional `4 ∣ e` parity forcing, and Euler vs. non-Euler split for regular Diophantine 5-tuples

Given a hypothetical integral Diophantine 5-tuple `0 < a < b < c < d < e` with
`d = regularExtension a b c`:
1. **Exact square-root parametrization and Euler–Jones lower bound:** writing
   `a * b + 1 = r ^ 2`, `a * c + 1 = s ^ 2`, `b * c + 1 = t ^ 2` (`0 < r < s < t`), the exact
   identity `(s * t) ^ 2 - (c * r) ^ 2 = (a + b - c) * c + 1` forces `s * t < c * r` and hence
   `a + b + 2 * r ≤ c` (yielding `3 ≤ b`, `8 ≤ c`), `d = a + b + c + 2 * a * b * c + 2 * r * s * t`
   (`120 ≤ d`), explicit square roots `a * d + 1 = (a * t + r * s) ^ 2`,
   `b * d + 1 = (b * s + r * t) ^ 2`, `c * d + 1 = (c * r + s * t) ^ 2`, and the fifth-element
   lower bound `c + d + 2 * (c * r + s * t) ≤ e`.
2. **Unconditional `4 ∣ e` parity forcing:** across every mod-4 residue configuration of
   `(a, b, c)`, the quadratic-residue constraints `x * y % 4 ∈ {0, 3}` and `2 ∣ x → 8 ∣ x * y`
   together with the explicit formula for `d mod 4` force `4 ∣ e` unconditionally.
3. **Euler vs. non-Euler split (Fujita 2008):**
   - `H1` (**Euler regular quadruples**, `c = a + b + 2 * r`): `s = a + r`, `t = b + r`,
     `d = 4 * r * (a + r) * (b + r)`, `4 ∣ d`, `4 ∣ e`, and
     `c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e`.
   - `H2` (**Non-Euler regular quadruples**, `a + b + 2 * r < c`): proves the existence of the
     strictly smaller regular twin `0 < d_minus < c` (`d_minus = a + b + c + 2*a*b*c - 2*r*s*t`)
     satisfying `d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r)` and forming an integral
     Diophantine 4-tuple `{d_minus, a, b, c}`, together with `4 ∣ e` and
     `c + d + 2 * (c * r + s * t) ≤ e`.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1

open DiophantineTuple

private theorem extract_sqrt {x y : ℕ} (h : IsSquare (x * y + 1)) :
    ∃ r : ℕ, 0 < r ∧ x * y + 1 = r ^ 2 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_, by rw [sq]; exact hr⟩
  by_contra h0
  have hr0 : r = 0 := by omega
  rw [hr0, mul_zero] at hr
  omega

private theorem euler_jones_bound {a b c r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    s * t < c * r ∧ a + b + 2 * r ≤ c := by
  have hr_pos : 0 < r := by nlinarith only [ha, hab, hr]
  have ha_lt_2r : a < 2 * r := by nlinarith only [ha, hab, hr]
  have hid : ((s * t : ℕ) : ℤ) ^ 2 - ((c * r : ℕ) : ℤ) ^ 2 =
      ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 := by
    have hrz : (a : ℤ) * (b : ℤ) + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
    have hsz : (a : ℤ) * (c : ℤ) + 1 = (s : ℤ) ^ 2 := by exact_mod_cast hs
    have htz : (b : ℤ) * (c : ℤ) + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht
    push_cast
    nlinarith only [hrz, hsz, htz]
  have hst_lt : s * t < c * r := by
    by_contra hge
    have hle : c * r ≤ s * t := by omega
    by_cases heq : s * t = c * r
    · have h0 : ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 = 0 := by
        rw [← hid, heq]; ring
      have hc1 : (c : ℤ) ∣ 1 := ⟨(c : ℤ) - (a : ℤ) - (b : ℤ), by linarith only [h0]⟩
      have hc_le1 : c ≤ 1 := by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hc1
        omega
      omega
    · have hge1 : (c : ℤ) * (r : ℤ) + 1 ≤ (s : ℤ) * (t : ℤ) := by
        have : c * r + 1 ≤ s * t := by omega
        exact_mod_cast this
      have hsq : 2 * (c : ℤ) * (r : ℤ) + 1 ≤ ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 := by
        have hcr_nn : (0 : ℤ) ≤ (c : ℤ) * (r : ℤ) := by positivity
        push_cast at hid
        nlinarith only [hid, hge1, hcr_nn]
      have hc_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
      have hlin : 2 * (r : ℤ) ≤ (a : ℤ) + (b : ℤ) - (c : ℤ) := by
        nlinarith only [hsq, hc_pos]
      omega
  have hst_le1 : ((s * t : ℕ) : ℤ) ≤ ((c * r : ℕ) : ℤ) - 1 := by
    have : s * t + 1 ≤ c * r := by omega
    have h' : ((s * t + 1 : ℕ) : ℤ) ≤ ((c * r : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h' ⊢
    omega
  have hst_nn : (0 : ℤ) ≤ ((s * t : ℕ) : ℤ) := by positivity
  have hcr_pos : (1 : ℤ) ≤ ((c * r : ℕ) : ℤ) := by
    have : 1 ≤ c * r := Nat.mul_pos (by omega) hr_pos
    exact_mod_cast this
  have hsq_le : ((s * t : ℕ) : ℤ) ^ 2 ≤ (((c * r : ℕ) : ℤ) - 1) ^ 2 := by
    nlinarith only [hst_le1, hst_nn, hcr_pos]
  have hbound : ((a : ℤ) + (b : ℤ) - (c : ℤ)) * (c : ℤ) + 1 ≤ -2 * (c : ℤ) * (r : ℤ) + 1 := by
    push_cast at hsq_le hid
    nlinarith only [hid, hsq_le]
  have hc_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
  have hres : (a : ℤ) + (b : ℤ) + 2 * (r : ℤ) ≤ (c : ℤ) := by
    nlinarith only [hbound, hc_pos]
  exact ⟨hst_lt, by omega⟩

private theorem regularExtension_formula {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    regularExtension a b c = a + b + c + 2 * a * b * c + 2 * r * s * t := by
  unfold regularExtension
  have hprod : (a * b + 1) * (a * c + 1) * (b * c + 1) = (r * s * t) * (r * s * t) := by
    rw [hr, hs, ht]; ring
  rw [hprod, Nat.sqrt_eq]
  ring

private theorem regularExtension_sq_roots {a b c d r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t) :
    a * d + 1 = (a * t + r * s) ^ 2 ∧
    b * d + 1 = (b * s + r * t) ^ 2 ∧
    c * d + 1 = (c * r + s * t) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · calc a * d + 1 = a * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1 := by rw [hd]
      _ = a ^ 2 * (b * c + 1) + 2 * a * r * s * t + (a * b + 1) * (a * c + 1) := by ring
      _ = a ^ 2 * t ^ 2 + 2 * a * r * s * t + r ^ 2 * s ^ 2 := by rw [ht, hr, hs]
      _ = (a * t + r * s) ^ 2 := by ring
  · calc b * d + 1 = b * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1 := by rw [hd]
      _ = b ^ 2 * (a * c + 1) + 2 * b * r * s * t + (a * b + 1) * (b * c + 1) := by ring
      _ = b ^ 2 * s ^ 2 + 2 * b * r * s * t + r ^ 2 * t ^ 2 := by rw [hs, hr, ht]
      _ = (b * s + r * t) ^ 2 := by ring
  · calc c * d + 1 = c * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1 := by rw [hd]
      _ = c ^ 2 * (a * b + 1) + 2 * c * r * s * t + (a * c + 1) * (b * c + 1) := by ring
      _ = c ^ 2 * r ^ 2 + 2 * c * r * s * t + s ^ 2 * t ^ 2 := by rw [hr, hs, ht]
      _ = (c * r + s * t) ^ 2 := by ring

private theorem mod_four_of_pair {x y : ℕ} (h : IsSquare (x * y + 1)) :
    (x * y) % 4 = 0 ∨ (x * y) % 4 = 3 := by
  obtain ⟨r, hr⟩ := h
  have hrm : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
    have : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · left; rw [Nat.mul_mod, h0]
    · right; rw [Nat.mul_mod, h1]
    · left; rw [Nat.mul_mod, h2]
    · right; rw [Nat.mul_mod, h3]
  omega

private theorem eight_dvd_of_even_pair {x y : ℕ} (h : IsSquare (x * y + 1)) (hx : x % 2 = 0) :
    (x * y) % 8 = 0 := by
  obtain ⟨r, hr⟩ := h
  have hrodd : r % 2 = 1 := by
    have hxy2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hx]; norm_num
    have hr2 : (r * r) % 2 = 1 := by omega
    have : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [Nat.mul_mod, h0] at hr2; norm_num at hr2
    · exact h1
  have hr8 : (r * r) % 8 = 1 := by
    have : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    rcases this with h1 | h3 | h5 | h7
    · rw [Nat.mul_mod, h1]
    · rw [Nat.mul_mod, h3]
    · rw [Nat.mul_mod, h5]
    · rw [Nat.mul_mod, h7]
  omega

private theorem mod_four_incompat {x y : ℕ} (h : IsSquare (x * y + 1)) :
    (x % 4 = 1 → y % 4 ≠ 1 ∧ y % 4 ≠ 2) ∧
    (x % 4 = 3 → y % 4 ≠ 3 ∧ y % 4 ≠ 2) ∧
    (x % 4 = 2 → y % 4 = 0) := by
  have hm4 := mod_four_of_pair h
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    constructor <;> intro hy <;> (rw [Nat.mul_mod, hx, hy] at hm4; norm_num at hm4)
  · intro hx
    constructor <;> intro hy <;> (rw [Nat.mul_mod, hx, hy] at hm4; norm_num at hm4)
  · intro hx
    have h8 := eight_dvd_of_even_pair h (by omega)
    have hx8 : x % 8 = 2 ∨ x % 8 = 6 := by omega
    rcases hx8 with h2 | h6
    · have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
          y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
      rcases this with h0 | h1 | h2' | h3 | h4 | h5 | h6' | h7
      · omega
      · rw [Nat.mul_mod, h2, h1] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h2'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h3] at h8; norm_num at h8
      · omega
      · rw [Nat.mul_mod, h2, h5] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h6'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h2, h7] at h8; norm_num at h8
    · have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
          y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
      rcases this with h0 | h1 | h2' | h3 | h4 | h5 | h6' | h7
      · omega
      · rw [Nat.mul_mod, h6, h1] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h2'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h3] at h8; norm_num at h8
      · omega
      · rw [Nat.mul_mod, h6, h5] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h6'] at h8; norm_num at h8
      · rw [Nat.mul_mod, h6, h7] at h8; norm_num at h8

private theorem four_dvd_e_of_regular {a b c d e r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hab : IsSquare (a * b + 1)) (hac : IsSquare (a * c + 1)) (hbc : IsSquare (b * c + 1))
    (hae : IsSquare (a * e + 1)) (hbe : IsSquare (b * e + 1)) (hce : IsSquare (c * e + 1))
    (hde : IsSquare (d * e + 1)) : 4 ∣ e := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases ha2 : a % 4 = 2
  · exact (mod_four_incompat hae).2.2 ha2
  by_cases hb2 : b % 4 = 2
  · exact (mod_four_incompat hbe).2.2 hb2
  by_cases hc2 : c % 4 = 2
  · exact (mod_four_incompat hce).2.2 hc2
  -- Helper: if 1 and 3 both occur among a, b, c, d then e % 4 = 0.
  have e_zero_of_13 : (∃ x ∈ ({a, b, c, d} : Finset ℕ), x % 4 = 1 ∧ IsSquare (x * e + 1)) →
      (∃ y ∈ ({a, b, c, d} : Finset ℕ), y % 4 = 3 ∧ IsSquare (y * e + 1)) → e % 4 = 0 := by
    rintro ⟨x, -, hx1, hxe⟩ ⟨y, -, hy3, hye⟩
    have h1 := (mod_four_incompat hxe).1 hx1
    have h3 := (mod_four_incompat hye).2.1 hy3
    omega
  -- Helper: if x*y % 2 = 0 and x*y+1 = u^2 then u % 2 = 1.
  have odd_root : ∀ x y u : ℕ, (x % 4 = 0 ∨ y % 4 = 0) → x * y + 1 = u ^ 2 → u % 2 = 1 := by
    intro x y u h0 hu
    have hxy : (x * y) % 2 = 0 := by
      rcases h0 with hx | hy
      · rw [Nat.mul_mod, show x % 2 = 0 by omega]; norm_num
      · rw [Nat.mul_mod, show y % 2 = 0 by omega]; norm_num
    have hu2 : (u * u) % 2 = 1 := by rw [← sq, ← hu]; omega
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with h' | h'
    · rw [Nat.mul_mod, h'] at hu2; norm_num at hu2
    · exact h'
  have two_rst_mod4 : r % 2 = 1 → s % 2 = 1 → t % 2 = 1 → (2 * r * s * t) % 4 = 2 := by
    intro hr1 hs1 ht1
    have hrst : (r * s * t) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod r s, hr1, hs1, ht1]
    have hassoc : 2 * r * s * t = 2 * (r * s * t) := by ring
    omega
  have mul_mod4 : (a % 4 = 0 ∨ b % 4 = 0) → (2 * a * b * c) % 4 = 0 := by
    intro h
    apply Nat.mod_eq_zero_of_dvd
    rcases h with ha0 | hb0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr ha0) 2) b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hb0) (2 * a)) c
  have ha_c : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb_c : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 3 := by omega
  have hc_c : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 3 := by omega
  -- Case split on (a % 4, b % 4, c % 4) ∈ {0, 1, 3}^3
  rcases ha_c with ha0 | ha1 | ha3 <;> rcases hb_c with hb0 | hb1 | hb3 <;> rcases hc_c with hc0 | hc1 | hc3
  · -- (0, 0, 0): d % 4 = 2 → e % 4 = 0
    have hd2 : d % 4 = 2 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inl ha0) hr)
        (odd_root a c s (Or.inl ha0) hs) (odd_root b c t (Or.inl hb0) ht)
      have h4abc := mul_mod4 (Or.inl ha0)
      omega
    exact (mod_four_incompat hde).2.2 hd2
  · -- (0, 0, 1): d % 4 = 3 → e % 4 = 0
    have hd3 : d % 4 = 3 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inl ha0) hr)
        (odd_root a c s (Or.inl ha0) hs) (odd_root b c t (Or.inl hb0) ht)
      have h4abc := mul_mod4 (Or.inl ha0)
      omega
    exact e_zero_of_13 ⟨c, by simp, hc1, hce⟩ ⟨d, by simp, hd3, hde⟩
  · -- (0, 0, 3): d % 4 = 1 → e % 4 = 0
    have hd1 : d % 4 = 1 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inl ha0) hr)
        (odd_root a c s (Or.inl ha0) hs) (odd_root b c t (Or.inl hb0) ht)
      have h4abc := mul_mod4 (Or.inl ha0)
      omega
    exact e_zero_of_13 ⟨d, by simp, hd1, hde⟩ ⟨c, by simp, hc3, hce⟩
  · -- (0, 1, 0): d % 4 = 3
    have hd3 : d % 4 = 3 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inl ha0) hr)
        (odd_root a c s (Or.inl ha0) hs) (odd_root b c t (Or.inr hc0) ht)
      have h4abc := mul_mod4 (Or.inl ha0)
      omega
    exact e_zero_of_13 ⟨b, by simp, hb1, hbe⟩ ⟨d, by simp, hd3, hde⟩
  · exact absurd hc1 ((mod_four_incompat hbc).1 hb1).1
  · exact e_zero_of_13 ⟨b, by simp, hb1, hbe⟩ ⟨c, by simp, hc3, hce⟩
  · -- (0, 3, 0): d % 4 = 1
    have hd1 : d % 4 = 1 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inl ha0) hr)
        (odd_root a c s (Or.inl ha0) hs) (odd_root b c t (Or.inr hc0) ht)
      have h4abc := mul_mod4 (Or.inl ha0)
      omega
    exact e_zero_of_13 ⟨d, by simp, hd1, hde⟩ ⟨b, by simp, hb3, hbe⟩
  · exact e_zero_of_13 ⟨c, by simp, hc1, hce⟩ ⟨b, by simp, hb3, hbe⟩
  · exact absurd hc3 ((mod_four_incompat hbc).2.1 hb3).1
  · -- (1, 0, 0): d % 4 = 3
    have hd3 : d % 4 = 3 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inr hb0) hr)
        (odd_root a c s (Or.inr hc0) hs) (odd_root b c t (Or.inl hb0) ht)
      have h4abc := mul_mod4 (Or.inr hb0)
      omega
    exact e_zero_of_13 ⟨a, by simp, ha1, hae⟩ ⟨d, by simp, hd3, hde⟩
  · exact absurd hc1 ((mod_four_incompat hac).1 ha1).1
  · exact e_zero_of_13 ⟨a, by simp, ha1, hae⟩ ⟨c, by simp, hc3, hce⟩
  · exact absurd hb1 ((mod_four_incompat hab).1 ha1).1
  · exact absurd hb1 ((mod_four_incompat hab).1 ha1).1
  · exact absurd hb1 ((mod_four_incompat hab).1 ha1).1
  · exact e_zero_of_13 ⟨a, by simp, ha1, hae⟩ ⟨b, by simp, hb3, hbe⟩
  · exact absurd hc1 ((mod_four_incompat hac).1 ha1).1
  · exact absurd hc3 ((mod_four_incompat hbc).2.1 hb3).1
  · -- (3, 0, 0): d % 4 = 1
    have hd1 : d % 4 = 1 := by
      have h2 := two_rst_mod4 (odd_root a b r (Or.inr hb0) hr)
        (odd_root a c s (Or.inr hc0) hs) (odd_root b c t (Or.inl hb0) ht)
      have h4abc := mul_mod4 (Or.inr hb0)
      omega
    exact e_zero_of_13 ⟨d, by simp, hd1, hde⟩ ⟨a, by simp, ha3, hae⟩
  · exact e_zero_of_13 ⟨c, by simp, hc1, hce⟩ ⟨a, by simp, ha3, hae⟩
  · exact absurd hc3 ((mod_four_incompat hac).2.1 ha3).1
  · exact e_zero_of_13 ⟨b, by simp, hb1, hbe⟩ ⟨a, by simp, ha3, hae⟩
  · exact absurd hc1 ((mod_four_incompat hbc).1 hb1).1
  · exact absurd hc3 ((mod_four_incompat hac).2.1 ha3).1
  · exact absurd hb3 ((mod_four_incompat hab).2.1 ha3).1
  · exact absurd hb3 ((mod_four_incompat hab).2.1 ha3).1
  · exact absurd hb3 ((mod_four_incompat hab).2.1 ha3).1

private theorem regular_twin_props {a b c d r s t : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hstrict : a + b + 2 * r < c) :
    ∃ d_minus : ℕ, 0 < d_minus ∧ d_minus < c ∧
      d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r) ∧
      IsIntegralDiophantineTuple {d_minus, a, b, c} := by
  have hd_pos : 0 < d := by omega
  have hprodZ : ((a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t) * (d : ℤ) =
      ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by
    have hrz : (a : ℤ) * b + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
    have hsz : (a : ℤ) * c + 1 = (s : ℤ) ^ 2 := by exact_mod_cast hs
    have htz : (b : ℤ) * c + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht
    have hdz : (d : ℤ) = a + b + c + 2 * a * b * c + 2 * r * s * t := by exact_mod_cast hd
    calc ((a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t) * (d : ℤ)
        = ((a : ℤ) + b + c + 2 * a * b * c) ^ 2 - 4 * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 := by
          rw [hdz]; ring
      _ = ((a : ℤ) + b + c + 2 * a * b * c) ^ 2 -
            4 * ((a : ℤ) * b + 1) * ((a : ℤ) * c + 1) * ((b : ℤ) * c + 1) := by
          rw [← hrz, ← hsz, ← htz]
      _ = ((c : ℤ) - a - b) ^ 2 - 4 * ((a : ℤ) * b + 1) := by ring
      _ = ((c : ℤ) - a - b) ^ 2 - 4 * (r : ℤ) ^ 2 := by rw [hrz]
      _ = ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by ring
  have hrhs_pos : (0 : ℤ) < ((c : ℤ) - a - b - 2 * r) * ((c : ℤ) - a - b + 2 * r) := by
    have h1 : (0 : ℤ) < (c : ℤ) - a - b - 2 * r := by omega
    have h2 : (0 : ℤ) < (c : ℤ) - a - b + 2 * r := by omega
    exact mul_pos h1 h2
  have hdm_posZ : (0 : ℤ) < (a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t := by
    have hdz_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    nlinarith only [hprodZ, hrhs_pos, hdz_pos]
  let dm : ℕ := a + b + c + 2 * a * b * c - 2 * r * s * t
  have hdm_eqZ : (dm : ℤ) = (a : ℤ) + b + c + 2 * a * b * c - 2 * r * s * t := by
    dsimp only [dm]
    have hle : 2 * r * s * t ≤ a + b + c + 2 * a * b * c := by
      have hz : ((2 * r * s * t : ℕ) : ℤ) ≤ ((a + b + c + 2 * a * b * c : ℕ) : ℤ) := by
        push_cast; linarith only [hdm_posZ]
      exact_mod_cast hz
    zify [hle]
  have hdm_pos : 0 < dm := by omega
  have hprod_nat : dm * d = (c - a - b - 2 * r) * (c - a - b + 2 * r) := by
    have hz : ((dm * d : ℕ) : ℤ) = (((c - a - b - 2 * r) * (c - a - b + 2 * r) : ℕ) : ℤ) := by
      push_cast
      rw [hdm_eqZ, hprodZ]
      have hsub1 : ((c - a - b - 2 * r : ℕ) : ℤ) = (c : ℤ) - a - b - 2 * r := by omega
      have hsub2 : ((c - a - b : ℕ) : ℤ) = (c : ℤ) - a - b := by omega
      rw [hsub1, hsub2]
    exact_mod_cast hz
  have hdm_lt_c : dm < c := by
    have hle_rhs : ((dm * d : ℕ) : ℤ) < (c : ℤ) * (c : ℤ) := by
      rw [Nat.cast_mul, hdm_eqZ, hprodZ]
      have h1 : (0 : ℤ) ≤ (c : ℤ) - a - b := by omega
      have h2 : (c : ℤ) - a - b < (c : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith only [h1, h2, h3]
    have hle_nat : dm * d < c * c := by exact_mod_cast hle_rhs
    have hcd : c < d := by omega
    nlinarith only [hle_nat, hcd]
  refine ⟨dm, hdm_pos, hdm_lt_c, hprod_nat, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · have sq_dm : ∀ (x y z u v w : ℕ), x * y + 1 = u ^ 2 → x * z + 1 = v ^ 2 → y * z + 1 = w ^ 2 →
        (dm : ℤ) = (x : ℤ) + y + z + 2 * x * y * z - 2 * u * v * w →
        IsSquare (dm * x + 1) := by
      intro x y z u v w hu hv hw hdm'
      have hZ : ((dm * x + 1 : ℕ) : ℤ) = ((x : ℤ) * w - u * v) ^ 2 := by
        have huz : (x : ℤ) * y + 1 = (u : ℤ) ^ 2 := by exact_mod_cast hu
        have hvz : (x : ℤ) * z + 1 = (v : ℤ) ^ 2 := by exact_mod_cast hv
        have hwz : (y : ℤ) * z + 1 = (w : ℤ) ^ 2 := by exact_mod_cast hw
        calc ((dm * x + 1 : ℕ) : ℤ)
            = (dm : ℤ) * x + 1 := by push_cast; ring
          _ = ((x : ℤ) + y + z + 2 * x * y * z - 2 * u * v * w) * x + 1 := by rw [hdm']
          _ = (x : ℤ) ^ 2 * (y * z + 1) - 2 * x * u * v * w +
                ((x : ℤ) * y + 1) * ((x : ℤ) * z + 1) := by ring
          _ = (x : ℤ) ^ 2 * w ^ 2 - 2 * x * u * v * w + u ^ 2 * v ^ 2 := by rw [hwz, huz, hvz]
          _ = ((x : ℤ) * w - u * v) ^ 2 := by ring
      refine ⟨Int.natAbs ((x : ℤ) * w - u * v), ?_⟩
      have hsq : (((Int.natAbs ((x : ℤ) * w - u * v)) * (Int.natAbs ((x : ℤ) * w - u * v)) : ℕ) : ℤ) =
          ((x : ℤ) * w - u * v) ^ 2 := by
        rw [Nat.cast_mul, ← sq, Int.natCast_natAbs, sq_abs]
      exact_mod_cast hZ.trans hsq.symm
    have hdm_a : IsSquare (dm * a + 1) := sq_dm a b c r s t hr hs ht hdm_eqZ
    have hdm_b : IsSquare (dm * b + 1) := sq_dm b a c r t s (by rw [mul_comm]; exact hr) ht hs
      (by linarith only [hdm_eqZ])
    have hdm_c : IsSquare (dm * c + 1) := sq_dm c a b s t r (by rw [mul_comm]; exact hs)
      (by rw [mul_comm]; exact ht) hr (by linarith only [hdm_eqZ])
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hdm_a
    · exact hdm_b
    · exact hdm_c
    · rw [mul_comm]; exact hdm_a
    · exact absurd rfl hxy
    · exact ⟨r, by rw [← sq]; exact hr⟩
    · exact ⟨s, by rw [← sq]; exact hs⟩
    · rw [mul_comm]; exact hdm_b
    · rw [mul_comm]; exact ⟨r, by rw [← sq]; exact hr⟩
    · exact absurd rfl hxy
    · exact ⟨t, by rw [← sq]; exact ht⟩
    · rw [mul_comm]; exact hdm_c
    · rw [mul_comm]; exact ⟨s, by rw [← sq]; exact hs⟩
    · rw [mul_comm]; exact ⟨t, by rw [← sq]; exact ht⟩
    · exact absurd rfl hxy

/-- Euler regular quadruples (`c = a + b + 2 * r`): here `d = 4 * r * (a + r) * (b + r)`,
both `4 ∣ d` and `4 ∣ e`, and `c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e`. -/
def H1 : Prop :=
  ∀ a b c d e r : ℕ, 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 →
    c = a + b + 2 * r →
    d = 4 * r * (a + r) * (b + r) →
    120 ≤ d →
    c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e →
    4 ∣ d → 4 ∣ e →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

/-- Non-Euler regular quadruples (`a + b + 2 * r < c`): here a strictly smaller positive regular
twin `d_minus < c` forms an integral Diophantine 4-tuple `{d_minus, a, b, c}` with
`d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r)`, `4 ∣ e`, and
`c + d + 2 * (c * r + s * t) ≤ e`. -/
def H2 : Prop :=
  ∀ a b c d e r s t d_minus : ℕ, 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 →
    a + b + 2 * r < c →
    d = a + b + c + 2 * a * b * c + 2 * r * s * t →
    120 ≤ d →
    c + d + 2 * (c * r + s * t) ≤ e →
    4 ∣ e →
    0 < d_minus → d_minus < c →
    d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r) →
    IsIntegralDiophantineTuple {d_minus, a, b, c} →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1.H1 := by
  intro hEuler hNonEuler a b c d e ha hab hbc hcd hde hreg ht5
  have pair : ∀ x ∈ ({a, b, c, d, e} : Finset ℕ), ∀ y ∈ ({a, b, c, d, e} : Finset ℕ),
      x ≠ y → IsSquare (x * y + 1) := ht5.2
  have hab_sq : IsSquare (a * b + 1) := pair a (by simp) b (by simp) (by omega)
  have hac_sq : IsSquare (a * c + 1) := pair a (by simp) c (by simp) (by omega)
  have hbc_sq : IsSquare (b * c + 1) := pair b (by simp) c (by simp) (by omega)
  have hae_sq : IsSquare (a * e + 1) := pair a (by simp) e (by simp) (by omega)
  have hbe_sq : IsSquare (b * e + 1) := pair b (by simp) e (by simp) (by omega)
  have hce_sq : IsSquare (c * e + 1) := pair c (by simp) e (by simp) (by omega)
  have hde_sq : IsSquare (d * e + 1) := pair d (by simp) e (by simp) (by omega)
  obtain ⟨r, hr_pos, hr⟩ := extract_sqrt hab_sq
  obtain ⟨s, hs_pos, hs⟩ := extract_sqrt hac_sq
  obtain ⟨t, ht_pos, ht⟩ := extract_sqrt hbc_sq
  obtain ⟨u, _, hu⟩ := extract_sqrt hce_sq
  obtain ⟨v, _, hv⟩ := extract_sqrt hde_sq
  have hr2 : 2 ≤ r := by nlinarith only [ha, hab, hr]
  have hb3 : 3 ≤ b := by nlinarith only [ha, hab, hr, hr2]
  have ⟨_, hc_ge⟩ := euler_jones_bound ha hab hbc hr hs ht
  have hc8 : 8 ≤ c := by omega
  have hs3 : 3 ≤ s := by nlinarith only [ha, hc8, hs]
  have ht5' : 5 ≤ t := by nlinarith only [hb3, hc8, ht]
  have hd_eq : d = a + b + c + 2 * a * b * c + 2 * r * s * t := by
    rw [hreg]; exact regularExtension_formula hr hs ht
  have hd120 : 120 ≤ d := by
    have h1 : 24 ≤ a * b * c := by
      calc 24 = 1 * 3 * 8 := by norm_num
        _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha hb3) hc8
    have h2 : 30 ≤ r * s * t := by
      calc 30 = 2 * 3 * 5 := by norm_num
        _ ≤ r * s * t := Nat.mul_le_mul (Nat.mul_le_mul hr2 hs3) ht5'
    have h3 : 2 * a * b * c = 2 * (a * b * c) := by ring
    have h4 : 2 * r * s * t = 2 * (r * s * t) := by ring
    omega
  have ⟨_, _, hcd_sq⟩ := regularExtension_sq_roots hr hs ht hd_eq
  have ⟨_, he_ge⟩ := euler_jones_bound (by omega : 0 < c) hcd hde hcd_sq hu hv
  have h4e : 4 ∣ e :=
    four_dvd_e_of_regular hr hs ht hd_eq hab_sq hac_sq hbc_sq hae_sq hbe_sq hce_sq hde_sq
  by_cases heul : c = a + b + 2 * r
  · have hs_eq : s = a + r := by
      have : s ^ 2 = (a + r) ^ 2 := by nlinarith only [hr, hs, heul]
      nlinarith only [this, hs_pos]
    have ht_eq : t = b + r := by
      have : t ^ 2 = (b + r) ^ 2 := by nlinarith only [hr, ht, heul]
      nlinarith only [this, ht_pos]
    have hd_eul : d = 4 * r * (a + r) * (b + r) := by
      rw [hd_eq, heul, hs_eq, ht_eq]
      nlinarith only [hr]
    have h4d : 4 ∣ d := ⟨r * (a + r) * (b + r), by rw [hd_eul]; ring⟩
    rw [hs_eq, ht_eq] at he_ge
    exact hEuler a b c d e r ha hab hb3 hr2 hr heul hd_eul hd120 he_ge h4d h4e ht5
  · have hstrict : a + b + 2 * r < c := by omega
    obtain ⟨dm, hdm_pos, hdm_lt, hdm_prod, hdm_tup⟩ :=
      regular_twin_props ha hab hbc hr hs ht hd_eq hstrict
    exact hNonEuler a b c d e r s t dm ha hab hb3 hr2 hr hs ht hstrict hd_eq hd120
      he_ge h4e hdm_pos hdm_lt hdm_prod hdm_tup ht5

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1
