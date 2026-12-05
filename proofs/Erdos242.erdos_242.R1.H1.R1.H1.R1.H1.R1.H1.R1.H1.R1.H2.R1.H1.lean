import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`

1. Mod-840 collapse: `p % 5 = 1` implies `5 ∣ gcd(p + 4, 4 * p + 1)`, eliminating `121` and `361`,
   while `p % 7 ∈ {2, 4}` eliminates `1` and `169`, leaving only `p % 840 ∈ {289, 529}`.
2. Generalized Type I `p² + 4d` divisor theorem: given `q * t = p² + 4d` with `4d ∣ q + p` and
   `¬ p ∣ d`, the identity `t * (q + p) = p * (t + p) + 4d` forces `4d ∣ t + p`; writing
   `q + p = 4dc` and `t + p = 4db` yields `4bcd = (b + c)p + 1` with `b ≠ c`, producing the
   strict Egyptian fraction `4 / p = 1 / (ud) + 1 / (vd) + 1 / (uvdp)` for `{u, v} = {b, c}`.
-/

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  constructor
  · intro p h840 hcop h7
    have h5 : p % 5 ≠ 1 := by
      intro h51
      have hd1 : 5 ∣ p + 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have hd2 : 5 ∣ 4 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hg : 5 ∣ Nat.gcd (p + 4) (4 * p + 1) := Nat.dvd_gcd hd1 hd2
      rw [hcop.gcd_eq_one] at hg
      omega
    rcases h840 with h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact Or.inl h
    · omega
    · exact Or.inr h
  · intro p d q hp hpodd hd hnd hdvd hmod hsq
    obtain ⟨t, ht⟩ := hdvd
    obtain ⟨c, hc⟩ := hmod
    have hp2 : 2 ≤ p := hp.two_le
    have hnot4 : ¬ p ∣ 4 := by
      intro h4
      have hle : p ≤ 4 := Nat.le_of_dvd (by decide) h4
      have hp3 : p = 3 := by omega
      rw [hp3] at h4
      exact absurd h4 (by decide)
    have hnot4d : ¬ p ∣ 4 * d := fun h => (hp.dvd_mul.mp h).elim hnot4 hnd
    have hcop : p.Coprime (4 * d) := hp.coprime_iff_not_dvd.mpr hnot4d
    have hmul_dvd : 4 * d ∣ p * (t + p) := by
      have hid : t * (q + p) = p * (t + p) + 4 * d := by
        calc t * (q + p) = q * t + t * p := by ring
          _ = (p ^ 2 + 4 * d) + t * p := by rw [← ht]
          _ = p * (t + p) + 4 * d := by ring
      have htot : 4 * d ∣ p * (t + p) + 4 * d := by
        rw [← hid]
        exact dvd_mul_of_dvd_right ⟨c, hc⟩ t
      exact (Nat.dvd_add_left (dvd_refl (4 * d))).mp htot
    have htdvd : 4 * d ∣ t + p := hcop.symm.dvd_of_dvd_mul_left hmul_dvd
    obtain ⟨b, hb⟩ := htdvd
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · omega
      · exact hpos
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · omega
      · exact hpos
    have hrelZ : (4 * (d : ℤ)) * (4 * (b : ℤ) * c * d) =
        (4 * (d : ℤ)) * (((b : ℤ) + c) * p + 1) := by
      have eq1 : (q : ℤ) = 4 * d * c - p := by
        have h1 : (q : ℤ) + p = 4 * d * c := by exact_mod_cast hc
        linarith
      have eq2 : (t : ℤ) = 4 * d * b - p := by
        have h2 : (t : ℤ) + p = 4 * d * b := by exact_mod_cast hb
        linarith
      have eq3 : (q : ℤ) * t = (p : ℤ) ^ 2 + 4 * d := by exact_mod_cast ht.symm
      rw [eq1, eq2] at eq3
      linear_combination eq3
    have hd4Z : (4 * (d : ℤ)) ≠ 0 := by positivity
    have hrel : (b + c) * p + 1 = 4 * b * c * d := by
      have hZ := (mul_left_cancel₀ hd4Z hrelZ).symm
      exact_mod_cast hZ
    have hne : c ≠ b := by
      intro hcb
      apply hsq
      rw [hcb] at hc
      have hqt : q = t := by omega
      rw [ht, ← hqt]
    have hbuild : ∀ u v : ℕ, 0 < u → 0 < v → u < v → (u + v) * p + 1 = 4 * u * v * d →
        ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
      intro u v hu hv huv huv_rel
      refine ⟨u * d, v * d, u * v * d * p, ?_, ?_, ?_, ?_⟩
      · have hpos : 0 < u * d := Nat.mul_pos hu hd
        omega
      · exact Nat.mul_lt_mul_of_pos_right huv hd
      · have h1up : 1 < u * p := by nlinarith
        have hvd : 0 < v * d := Nat.mul_pos hv hd
        calc v * d = 1 * (v * d) := (one_mul _).symm
          _ < (u * p) * (v * d) := Nat.mul_lt_mul_of_pos_right h1up hvd
          _ = u * v * d * p := by ring
      · have hrelQ : ((u : ℚ) + v) * p + 1 = 4 * u * v * d := by exact_mod_cast huv_rel
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
        have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        have huvdp0 : (u : ℚ) * v * d * p ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hd0) hp0
        push_cast
        have h1 : (1 : ℚ) / ((u : ℚ) * d) = (v : ℚ) * p / ((u : ℚ) * v * d * p) := by
          rw [div_eq_div_iff (mul_ne_zero hu0 hd0) huvdp0]
          ring
        have h2 : (1 : ℚ) / ((v : ℚ) * d) = (u : ℚ) * p / ((u : ℚ) * v * d * p) := by
          rw [div_eq_div_iff (mul_ne_zero hv0 hd0) huvdp0]
          ring
        rw [h1, h2, ← add_div, ← add_div, div_eq_div_iff hp0 huvdp0]
        linear_combination -(p : ℚ) * hrelQ
    rcases lt_or_gt_of_ne hne with hcb | hbc
    · exact hbuild c b hc_pos hb_pos hcb (by linarith [hrel])
    · exact hbuild b c hb_pos hc_pos hbc hrel
