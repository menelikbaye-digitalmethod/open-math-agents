import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1
import Mathlib

-- Reduction wp-erdos-mollin-walsh-conjecture.R1.H2.R1
-- of step wp-erdos-mollin-walsh-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Odd-power divisibility lifting, cubic-square factorization, and norm-2 / composite-`d` split for `wp-erdos-mollin-walsh-conjecture.R1.H2`

For every squarefree `d ≡ 7 (mod 8)`, fundamental Pell solution `a : Pell.Solution₁ (d : ℤ)`,
and positive index `j > 0` with `d ∣ (2 * j + 1) * a.y` and `4 ∣ (a ^ (2 * j + 1)).x`, we prove
unconditionally:
1. **Positivity and divisibility lifting (`pow_pos_coords`, `odd_power_y_dvd`):**
   `b = a ^ (2 * j + 1)` satisfies `0 < b.x`, `0 ≤ b.y`, and `(d : ℤ) ∣ b.y` (via the odd-power
   congruence `b.y ≡ (2 * j + 1) * a.y (mod d)`).
2. **Exact cubic-square coprime factorization (`pell_cubic_square_factorization`):**
   setting `d₁ = Nat.gcd d (b.x.toNat - 1)` and `d₂ = Nat.gcd d (b.x.toNat + 1)`, we prove
   `d₁ * d₂ = d`, `Nat.Coprime d₁ d₂`, `d₁ % 4 = 3`, `d₂ % 4 = 1`, and existence of positive
   integers `r, s` with `b.x.toNat - 1 = d₁ ^ 3 * r ^ 2`, `b.x.toNat + 1 = d₂ ^ 3 * s ^ 2`, and
   `d₁ ^ 3 * r ^ 2 + 2 = d₂ ^ 3 * s ^ 2`.
3. **Two-way split by `d₂ = 1` vs `5 ≤ d₂`:**
   - `H1`: norm-2 branch `s ^ 2 = d ^ 3 * r ^ 2 + 2` with `b.x.toNat = s ^ 2 - 1` powerful (covering all prime `d`);
   - `H2`: composite-`d` branch `d₂ ^ 3 * s ^ 2 = d₁ ^ 3 * r ^ 2 + 2` with `5 ≤ d₂` and `b.x.toNat` powerful.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1

open OMA.S_wp_erdos_mollin_walsh_conjecture

private theorem pow_pos_coords {d : ℕ} {a : Pell.Solution₁ (d : ℤ)}
    (hx : 0 < a.x) (hy : 0 ≤ a.y) :
    ∀ k : ℕ, 0 < (a ^ k).x ∧ 0 ≤ (a ^ k).y
  | 0 => by simp
  | k + 1 => by
    obtain ⟨ihx, ihy⟩ := pow_pos_coords hx hy k
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    have h1 : 0 ≤ (a ^ k).y * a.y := mul_nonneg ihy hy
    have h2 : 0 ≤ (d : ℤ) * ((a ^ k).y * a.y) := mul_nonneg hd0 h1
    constructor <;> nlinarith

private theorem odd_coordinates_mod (d : ℕ) (a : Pell.Solution₁ (d : ℤ)) :
    ∀ j : ℕ, (((a ^ (2 * j + 1)).x : ℤ) : ZMod d) = (a.x : ZMod d) ∧
      (((a ^ (2 * j + 1)).y : ℤ) : ZMod d) = (2 * (j : ZMod d) + 1) * (a.y : ZMod d)
  | 0 => by simp
  | j + 1 => by
    obtain ⟨ihx, ihy⟩ := odd_coordinates_mod d a j
    have hx := congrArg (fun t : ℤ => (t : ZMod d)) a.prop_x
    push_cast at hx
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hx
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, pow_succ, pow_succ]
    simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ihx, ihy, Nat.cast_succ]
    constructor
    · linear_combination (a.x : ZMod d) * hx
    · linear_combination ((2 * (j : ZMod d) + 3) * (a.y : ZMod d)) * hx

private theorem isSquare_of_coprime_mul_eq_sq {u v z : ℕ}
    (hcop : Nat.Coprime u v) (hmul : u * v = z ^ 2) : ∃ r : ℕ, u = r ^ 2 := by
  by_cases hu0 : u = 0
  · exact ⟨0, by simp [hu0]⟩
  · set g := Nat.gcd u z
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hu0)
    set u' := u / g
    set z' := z / g
    have hu_eq : u = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u z)).symm
    have hz_eq : z = g * z' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u z)).symm
    have hcop_uz : Nat.Coprime u' z' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hg2_dvd_u : g ^ 2 ∣ u := by
      have hg2_dvd_z2 : g ^ 2 ∣ u * v := by
        rw [hmul]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u z) 2
      have hcop_gv : Nat.Coprime (g ^ 2) v :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left u z)).pow_left 2
      exact hcop_gv.dvd_of_dvd_mul_right hg2_dvd_z2
    have hg_dvd_u' : g ∣ u' := by
      obtain ⟨t, ht⟩ := hg2_dvd_u
      refine ⟨t, ?_⟩
      have : g * u' = g * (g * t) := by rw [← hu_eq, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hu'_dvd_g : u' ∣ g := by
      have hmul' : g * (u' * v) = g * (g * z' ^ 2) := by
        calc g * (u' * v) = (g * u') * v := by ring
          _ = u * v := by rw [← hu_eq]
          _ = z ^ 2 := hmul
          _ = (g * z') ^ 2 := by rw [hz_eq]
          _ = g * (g * z' ^ 2) := by ring
      have hcancel : u' * v = g * z' ^ 2 := Nat.eq_of_mul_eq_mul_left hg_pos hmul'
      have hdvd : u' ∣ g * z' ^ 2 := ⟨v, hcancel.symm⟩
      exact (hcop_uz.pow_right 2).dvd_of_dvd_mul_right hdvd
    have heq : u' = g := Nat.dvd_antisymm hu'_dvd_g hg_dvd_u'
    exact ⟨g, by rw [hu_eq, heq, sq]⟩

private theorem gcd_mul_gcd_eq_of_dvd_coprime {d a b : ℕ}
    (hcop : Nat.Coprime a b) (hdvd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_dvd_iff] at hdvd
    rcases mul_eq_zero.mp hdvd with rfl | rfl <;> simp
  · set d₁ := Nat.gcd d a
    set d₂ := Nat.gcd d b
    have hd1_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
    have hcop12 : Nat.Coprime d₁ d₂ :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hmul_dvd : d₁ * d₂ ∣ d :=
      hcop12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd_dvd : d ∣ d₁ * d₂ := by
      set k := d / d₁
      set a' := a / d₁
      have hd_eq : d = d₁ * k := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
      have ha_eq : a = d₁ * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
      have hcop_ka : Nat.Coprime k a' := Nat.coprime_div_gcd_div_gcd hd1_pos
      have hk_dvd_ab : k ∣ a' * b := by
        obtain ⟨t, ht⟩ := hdvd
        refine ⟨t, ?_⟩
        have : d₁ * (a' * b) = d₁ * (k * t) := by
          calc d₁ * (a' * b) = (d₁ * a') * b := by ring
            _ = a * b := by rw [← ha_eq]
            _ = d * t := ht
            _ = d₁ * (k * t) := by rw [hd_eq]; ring
        exact Nat.eq_of_mul_eq_mul_left hd1_pos this
      have hk_dvd_b : k ∣ b := hcop_ka.dvd_of_dvd_mul_left hk_dvd_ab
      have hk_dvd_d2 : k ∣ d₂ := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) hk_dvd_b
      rw [hd_eq]
      exact Nat.mul_dvd_mul_left d₁ hk_dvd_d2
    exact Nat.dvd_antisymm hmul_dvd hd_dvd

private theorem pell_cubic_square_factorization {d : ℕ} (hd8 : d % 8 = 7)
    {b : Pell.Solution₁ (d : ℤ)} (hx : 0 < b.x) (hy : 0 ≤ b.y)
    (hdy : (d : ℤ) ∣ b.y) (h4 : (4 : ℤ) ∣ b.x) :
    ∃ d₁ d₂ r s : ℕ, d₁ * d₂ = d ∧ Nat.Coprime d₁ d₂ ∧
      d₁ % 4 = 3 ∧ d₂ % 4 = 1 ∧ 0 < r ∧ 0 < s ∧
      b.x.toNat - 1 = d₁ ^ 3 * r ^ 2 ∧ b.x.toNat + 1 = d₂ ^ 3 * s ^ 2 ∧
      d₁ ^ 3 * r ^ 2 + 2 = d₂ ^ 3 * s ^ 2 := by
  set x := b.x.toNat
  set y := b.y.toNat
  have hx_eq : b.x = (x : ℤ) := (Int.toNat_of_nonneg hx.le).symm
  have hy_eq : b.y = (y : ℤ) := (Int.toNat_of_nonneg hy).symm
  have h4x : 4 ∣ x := by rw [hx_eq] at h4; exact_mod_cast h4
  have hdy_nat : d ∣ y := by rw [hy_eq] at hdy; exact_mod_cast hdy
  have hx_ge4 : 4 ≤ x := by obtain ⟨t, ht⟩ := h4x; omega
  obtain ⟨z, hz⟩ := hdy_nat
  have heq_nat : (x - 1) * (x + 1) = d ^ 3 * z ^ 2 := by
    have hp := b.prop
    rw [hx_eq, hy_eq, hz] at hp
    have h1 : 1 ≤ x := by omega
    zify [h1]
    push_cast at hp ⊢
    linear_combination hp
  have hcop_x : Nat.Coprime (x - 1) (x + 1) := by
    have hsum : x + 1 = 2 + (x - 1) := by omega
    rw [hsum, Nat.coprime_add_self_right, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨t, ht⟩ := h4x
    omega
  have hd_dvd_prod : d ∣ (x - 1) * (x + 1) := by
    rw [heq_nat]; exact ⟨d ^ 2 * z ^ 2, by ring⟩
  set d₁ := Nat.gcd d (x - 1)
  set d₂ := Nat.gcd d (x + 1)
  have hd12 : d₁ * d₂ = d := gcd_mul_gcd_eq_of_dvd_coprime hcop_x hd_dvd_prod
  have hcop12 : Nat.Coprime d₁ d₂ :=
    (hcop_x.coprime_dvd_left (Nat.gcd_dvd_right d (x - 1))).coprime_dvd_right
      (Nat.gcd_dvd_right d (x + 1))
  have hd1_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hd12; omega
  have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd12; omega
  have hcop1_xp1 : Nat.Coprime (d₁ ^ 3) (x + 1) :=
    (hcop_x.coprime_dvd_left (Nat.gcd_dvd_right d (x - 1))).pow_left 3
  have hcop2_xm1 : Nat.Coprime (d₂ ^ 3) (x - 1) :=
    (hcop_x.symm.coprime_dvd_left (Nat.gcd_dvd_right d (x + 1))).pow_left 3
  have hd1_cube_dvd : d₁ ^ 3 ∣ x - 1 := by
    have hdvd : d₁ ^ 3 ∣ (x - 1) * (x + 1) := by
      rw [heq_nat, ← hd12, mul_pow]; exact ⟨d₂ ^ 3 * z ^ 2, by ring⟩
    exact hcop1_xp1.dvd_of_dvd_mul_right hdvd
  have hd2_cube_dvd : d₂ ^ 3 ∣ x + 1 := by
    have hdvd : d₂ ^ 3 ∣ (x + 1) * (x - 1) := by
      rw [mul_comm, heq_nat, ← hd12, mul_pow]; exact ⟨d₁ ^ 3 * z ^ 2, by ring⟩
    exact hcop2_xm1.dvd_of_dvd_mul_right hdvd
  obtain ⟨u, hu⟩ := hd1_cube_dvd
  obtain ⟨v, hv⟩ := hd2_cube_dvd
  have huv_eq : u * v = z ^ 2 := by
    have hprod : (d₁ ^ 3 * d₂ ^ 3) * (u * v) = (d₁ ^ 3 * d₂ ^ 3) * z ^ 2 := by
      calc (d₁ ^ 3 * d₂ ^ 3) * (u * v) = (d₁ ^ 3 * u) * (d₂ ^ 3 * v) := by ring
        _ = (x - 1) * (x + 1) := by rw [← hu, ← hv]
        _ = d ^ 3 * z ^ 2 := heq_nat
        _ = (d₁ * d₂) ^ 3 * z ^ 2 := by rw [hd12]
        _ = (d₁ ^ 3 * d₂ ^ 3) * z ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hd1_pos 3) (pow_pos hd2_pos 3)) hprod
  have hcop_uv : Nat.Coprime u v := by
    have hu_dvd : u ∣ x - 1 := ⟨d₁ ^ 3, by rw [hu, mul_comm]⟩
    have hv_dvd : v ∣ x + 1 := ⟨d₂ ^ 3, by rw [hv, mul_comm]⟩
    exact (hcop_x.coprime_dvd_left hu_dvd).coprime_dvd_right hv_dvd
  obtain ⟨r, hr⟩ := isSquare_of_coprime_mul_eq_sq hcop_uv huv_eq
  obtain ⟨s, hs⟩ := isSquare_of_coprime_mul_eq_sq hcop_uv.symm (by rwa [mul_comm])
  have hxm1 : x - 1 = d₁ ^ 3 * r ^ 2 := by rw [hu, hr]
  have hxp1 : x + 1 = d₂ ^ 3 * s ^ 2 := by rw [hv, hs]
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by decide), mul_zero] at hxm1; omega
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by decide), mul_zero] at hxp1; omega
  have hxm1_mod4 : (x - 1) % 4 = 3 := by obtain ⟨t, ht⟩ := h4x; omega
  have hxp1_mod4 : (x + 1) % 4 = 1 := by obtain ⟨t, ht⟩ := h4x; omega
  have hr_odd : r % 2 = 1 := by
    by_contra he
    have : r % 2 = 0 := by omega
    have h4r : 4 ∣ r ^ 2 := by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero this; exact ⟨t ^ 2, by rw [ht]; ring⟩
    have : (x - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (hxm1 ▸ dvd_mul_of_dvd_right h4r _)
    omega
  have hs_odd : s % 2 = 1 := by
    by_contra he
    have : s % 2 = 0 := by omega
    have h4s : 4 ∣ s ^ 2 := by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero this; exact ⟨t ^ 2, by rw [ht]; ring⟩
    have : (x + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (hxp1 ▸ dvd_mul_of_dvd_right h4s _)
    omega
  have hr2_mod4 : r ^ 2 % 4 = 1 := by
    have : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  have hs2_mod4 : s ^ 2 % 4 = 1 := by
    have : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  have hd1_mod4 : d₁ % 4 = 3 := by
    have hmod := congrArg (· % 4) hxm1
    rw [hxm1_mod4, Nat.mul_mod, hr2_mod4, mul_one, Nat.mod_mod] at hmod
    have hpow : d₁ ^ 3 % 4 = (d₁ % 4) ^ 3 % 4 := Nat.pow_mod d₁ 3 4
    have hmod' : (d₁ % 4) ^ 3 % 4 = 3 := by rw [← hpow]; exact hmod.symm
    have hlt : d₁ % 4 < 4 := Nat.mod_lt d₁ (by decide)
    set r₁ := d₁ % 4
    interval_cases r₁ <;> omega
  have hd2_mod4 : d₂ % 4 = 1 := by
    have hmod := congrArg (· % 4) hxp1
    rw [hxp1_mod4, Nat.mul_mod, hs2_mod4, mul_one, Nat.mod_mod] at hmod
    have hpow : d₂ ^ 3 % 4 = (d₂ % 4) ^ 3 % 4 := Nat.pow_mod d₂ 3 4
    have hmod' : (d₂ % 4) ^ 3 % 4 = 1 := by rw [← hpow]; exact hmod.symm
    have hlt : d₂ % 4 < 4 := Nat.mod_lt d₂ (by decide)
    set r₂ := d₂ % 4
    interval_cases r₂ <;> omega
  exact ⟨d₁, d₂, r, s, hd12, hcop12, hd1_mod4, hd2_mod4, hr_pos, hs_pos, hxm1, hxp1, by omega⟩

/-- Norm-2 case (`d₂ = 1`, covering all prime `d`) for odd Pell powers `a ^ (2 * j + 1)`. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2 * j + 1)).x →
        ∀ r s : ℕ, 0 < r → 0 < s →
          (a ^ (2 * j + 1)).x.toNat - 1 = d ^ 3 * r ^ 2 →
          (a ^ (2 * j + 1)).x.toNat + 1 = s ^ 2 →
          d ^ 3 * r ^ 2 + 2 = s ^ 2 → ¬ Powerful (a ^ (2 * j + 1)).x.toNat

/-- Composite-`d` case (`5 ≤ d₂`, `d₁ * d₂ = d`, `d₁ % 4 = 3`, `d₂ % 4 = 1`) for odd Pell powers `a ^ (2 * j + 1)`. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2 * j + 1)).x →
        ∀ d₁ d₂ r s : ℕ, d₁ * d₂ = d → Nat.Coprime d₁ d₂ →
          d₁ % 4 = 3 → d₂ % 4 = 1 → 5 ≤ d₂ → 0 < r → 0 < s →
          (a ^ (2 * j + 1)).x.toNat - 1 = d₁ ^ 3 * r ^ 2 →
          (a ^ (2 * j + 1)).x.toNat + 1 = d₂ ^ 3 * s ^ 2 →
          d₁ ^ 3 * r ^ 2 + 2 = d₂ ^ 3 * s ^ 2 → ¬ Powerful (a ^ (2 * j + 1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1.H2 := by
  intro h1 h2 d hsf hd8 a ha j hj hdy_mul h4
  have hpos := pow_pos_coords ha.x_pos ha.2.1.le (2 * j + 1)
  have hdy : (d : ℤ) ∣ (a ^ (2 * j + 1)).y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    rw [(odd_coordinates_mod d a j).2]
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdy_mul
    push_cast at h0
    exact h0
  obtain ⟨d₁, d₂, r, s, hd12, hcop12, hd1m, hd2m, hr, hs, hxm1, hxp1, hdiff⟩ :=
    pell_cubic_square_factorization hd8 hpos.1 hpos.2 hdy h4
  by_cases hd2_1 : d₂ = 1
  · subst hd2_1
    have hd1_eq : d₁ = d := by simpa using hd12
    rw [hd1_eq] at hxm1 hdiff
    exact h1 d hsf hd8 a ha j hj hdy_mul h4 r s hr hs hxm1 (by simpa using hxp1) (by simpa using hdiff)
  · have hd2_5 : 5 ≤ d₂ := by omega
    exact h2 d hsf hd8 a ha j hj hdy_mul h4 d₁ d₂ r s hd12 hcop12 hd1m hd2m hd2_5 hr hs hxm1 hxp1 hdiff

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1
