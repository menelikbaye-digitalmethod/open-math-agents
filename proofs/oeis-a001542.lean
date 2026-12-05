import OMAStatements.S_oeis_a001542

namespace OMA.Proof_oeis_a001542

open OMA.S_oeis_a001542

private lemma pell_eq (n : ℕ) : (pell n).1 ^ 2 = 2 * (pell n).2 ^ 2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [pell]
    nlinarith

private lemma lowerSeq_rec (n : ℕ) :
    lowerSeq (n + 2) + lowerSeq n = 6 * lowerSeq (n + 1) := by
  dsimp [lowerSeq, pell]
  ring

private lemma pell_lt (n : ℕ) : lowerSeq n < lowerSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := lowerSeq_rec n
    rw [show n + 1 + 1 = n + 2 by omega]
    omega

private lemma pell_mono : StrictMono lowerSeq :=
  strictMono_nat_of_lt_succ pell_lt

private lemma pell_pos_fst (n : ℕ) : 1 ≤ (pell n).1 := by
  have h := pell_eq n
  nlinarith

private lemma pell_descent (x y : ℕ) (h : x ^ 2 = 2 * y ^ 2 + 1) :
    ∃ n : ℕ, pell n = (x, y) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rcases eq_or_ne y 0 with rfl | hy0
    · have hx : x = 1 := by nlinarith
      exact ⟨0, by simp [pell, hx]⟩
    · have hy2 : 2 ≤ y := by
        by_contra h1
        have hy1 : y = 1 := by omega
        subst hy1
        have hx1 : x ^ 2 = 3 := h
        have hle : x ≤ 2 := by nlinarith
        interval_cases x <;> omega
      have h3x4y : 4 * y < 3 * x := by nlinarith
      have h3y2x : 2 * x ≤ 3 * y := by nlinarith
      let x' := 3 * x - 4 * y
      let y' := 3 * y - 2 * x
      have hy'_lt : y' < y := by
        dsimp [y']
        have : y < x := by nlinarith
        omega
      have heq' : x' ^ 2 = 2 * y' ^ 2 + 1 := by
        dsimp [x', y']
        zify [h3x4y.le, h3y2x]
        have hz : (x : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast h
        nlinarith
      obtain ⟨k, hk⟩ := ih y' hy'_lt x' heq'
      refine ⟨k + 1, ?_⟩
      dsimp [pell]
      rw [hk]
      ext <;> dsimp [x', y'] <;> omega

private lemma pell_triangle (n : ℕ) :
    ∃ t : Triangle, perimeter t = lowerSeq (n + 2) ∧ t.b = t.a + 1 := by
  set x := (pell (n + 2)).1
  set m := (pell (n + 2)).2
  have hpe : x ^ 2 = 2 * m ^ 2 + 1 := pell_eq (n + 2)
  have hm12 : 12 ≤ m := by
    have h2 : lowerSeq 2 = 12 := by decide
    have hle : 2 ≤ n + 2 := by omega
    have := pell_mono.monotone hle
    change lowerSeq 2 ≤ m at this
    omega
  have hm_even : m % 2 = 0 := by
    have h0 : lowerSeq 0 % 2 = 0 := by decide
    have h1 : lowerSeq 1 % 2 = 0 := by decide
    have hall : ∀ k, lowerSeq k % 2 = 0 ∧ lowerSeq (k + 1) % 2 = 0 := by
      intro k
      induction k with
      | zero => exact ⟨h0, h1⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrec := lowerSeq_rec k
        rw [show k + 1 + 1 = k + 2 by omega]
        omega
    exact (hall (n + 1)).2
  have hx_odd : x % 2 = 1 := by
    have h2 : (x % 2) ^ 2 % 2 = x ^ 2 % 2 := (Nat.pow_mod x 2 2).symm
    have hmod : x ^ 2 % 2 = 1 := by omega
    have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
    interval_cases hx2 : x % 2 <;> simp_all
  have hxm : m < x := by
    have hpe_z : (x : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast hpe
    have hm_z : (12 : ℤ) ≤ m := by exact_mod_cast hm12
    have hx_z : (0 : ℤ) ≤ x := by positivity
    have : (m : ℤ) < x := by nlinarith only [hpe_z, hm_z, hx_z]
    exact_mod_cast this
  have hx2m : x + 1 < 2 * m := by
    by_contra h
    have h1_nat : 2 * m ≤ x + 1 := by omega
    have h1 : (2 : ℤ) * m ≤ x + 1 := by exact_mod_cast h1_nat
    have hpe_z : (x : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast hpe
    have hm_z : (12 : ℤ) ≤ m := by exact_mod_cast hm12
    nlinarith only [h1, hpe_z, hm_z]
  let c := x - m
  have hc_eq : m + c = x := Nat.add_sub_cancel' hxm.le
  have hc_odd : c % 2 = 1 := by omega
  have hmc_even : (m - c - 1) % 2 = 0 := by omega
  let a := (m - c - 1) / 2
  let b := a + 1
  have ha_eq : 2 * a = m - c - 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmc_even)
  have hmc : c + 1 < m := by omega
  have h4m3x : 4 * m + 1 < 3 * x := by
    by_contra h
    have h1_nat : 3 * x ≤ 4 * m + 1 := by omega
    have h1 : (3 : ℤ) * x ≤ 4 * m + 1 := by exact_mod_cast h1_nat
    have hpe_z : (x : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast hpe
    have hm_z : (12 : ℤ) ≤ m := by exact_mod_cast hm12
    have hx_z : (0 : ℤ) ≤ x := by positivity
    nlinarith only [h1, hpe_z, hm_z, hx_z]
  have ha_pos : 0 < a := by omega
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hright : a ^ 2 + b ^ 2 = c ^ 2 := by
    have h2c : (2 : ℤ) * (c : ℤ) ^ 2 = ((m : ℤ) - c) ^ 2 + 1 := by
      have hc_z : (m : ℤ) + c = x := by exact_mod_cast hc_eq
      have hpe_z : (x : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast hpe
      nlinarith only [hc_z, hpe_z]
    have hab_sum_nat : a + b + c = m := by omega
    have hab_sum : (a : ℤ) + b = (m : ℤ) - c := by
      have : (a : ℤ) + b + c = m := by exact_mod_cast hab_sum_nat
      linarith
    have hb_eq : (b : ℤ) = a + 1 := by exact_mod_cast (rfl : b = a + 1)
    have hright_z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
      nlinarith only [h2c, hab_sum, hb_eq]
    exact_mod_cast hright_z
  have hper_m : a + b + c = m := by omega
  exact ⟨⟨a, b, c, ha_pos, hab, hbc, hright⟩, hper_m, rfl⟩

private lemma triangle_pell_diff (t : Triangle) :
    (perimeter t + t.c) ^ 2 = 2 * (perimeter t) ^ 2 + (t.b - t.a) ^ 2 := by
  have hab : t.a ≤ t.b := t.ab.le
  zify [hab]
  have hr : (t.a : ℤ) ^ 2 + (t.b : ℤ) ^ 2 = (t.c : ℤ) ^ 2 := by exact_mod_cast t.right
  dsimp [perimeter]
  nlinarith

private lemma perimeter_pos (t : Triangle) : 0 < perimeter t := by
  have := t.apos
  dsimp [perimeter]
  omega

private lemma ratio_pos (t : Triangle) : 0 < ratio t := by
  have hc : (0 : ℚ) < t.c := by exact_mod_cast (by have := t.apos; have := t.ab; have := t.bc; omega : 0 < t.c)
  have hm : (0 : ℚ) < perimeter t := by exact_mod_cast perimeter_pos t
  exact div_pos hc hm

private lemma ratio_lt_one (t : Triangle) : ratio t < 1 := by
  have hm : (0 : ℚ) < perimeter t := by exact_mod_cast perimeter_pos t
  rw [ratio, div_lt_one hm]
  have := t.apos
  have := t.ab
  dsimp [perimeter]
  exact_mod_cast (by omega : t.c < t.a + t.b + t.c)

private lemma ratio_lt_iff (t u : Triangle) :
    ratio t < ratio u ↔
      ((t.b - t.a : ℕ) : ℚ) / perimeter t < ((u.b - u.a : ℕ) : ℚ) / perimeter u := by
  have hrt : 0 < ratio t + 1 := by linarith [ratio_pos t]
  have hru : 0 < ratio u + 1 := by linarith [ratio_pos u]
  have hdt : (0 : ℚ) ≤ ((t.b - t.a : ℕ) : ℚ) / perimeter t := by positivity
  have hdu : (0 : ℚ) ≤ ((u.b - u.a : ℕ) : ℚ) / perimeter u := by positivity
  have hsq_t : (ratio t + 1) ^ 2 = 2 + (((t.b - t.a : ℕ) : ℚ) / perimeter t) ^ 2 := by
    have hm : (perimeter t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (perimeter_pos t).ne'
    have hdiff : ((perimeter t + t.c : ℕ) : ℚ) ^ 2 =
        2 * (perimeter t : ℚ) ^ 2 + ((t.b - t.a : ℕ) : ℚ) ^ 2 := by
      exact_mod_cast triangle_pell_diff t
    dsimp [ratio]
    field_simp
    push_cast at hdiff
    linarith
  have hsq_u : (ratio u + 1) ^ 2 = 2 + (((u.b - u.a : ℕ) : ℚ) / perimeter u) ^ 2 := by
    have hm : (perimeter u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (perimeter_pos u).ne'
    have hdiff : ((perimeter u + u.c : ℕ) : ℚ) ^ 2 =
        2 * (perimeter u : ℚ) ^ 2 + ((u.b - u.a : ℕ) : ℚ) ^ 2 := by
      exact_mod_cast triangle_pell_diff u
    dsimp [ratio]
    field_simp
    push_cast at hdiff
    linarith
  constructor
  · intro h
    have h1 : (ratio t + 1) ^ 2 < (ratio u + 1) ^ 2 := by nlinarith
    rw [hsq_t, hsq_u] at h1
    have h2 : (((t.b - t.a : ℕ) : ℚ) / perimeter t) ^ 2 <
        (((u.b - u.a : ℕ) : ℚ) / perimeter u) ^ 2 := by linarith
    nlinarith
  · intro h
    have h1 : (((t.b - t.a : ℕ) : ℚ) / perimeter t) ^ 2 <
        (((u.b - u.a : ℕ) : ℚ) / perimeter u) ^ 2 := by nlinarith
    have h2 : (ratio t + 1) ^ 2 < (ratio u + 1) ^ 2 := by rw [hsq_t, hsq_u]; linarith
    nlinarith

private lemma scale_down_not_record (f : Triangle → ℚ)
    (hf : ∀ t u : Triangle, ∀ k : ℕ, 1 ≤ k →
      u.a = k * t.a → u.b = k * t.b → u.c = k * t.c → f u = f t)
    {t : Triangle} {k : ℕ} (hk : 2 ≤ k)
    (hka : k ∣ t.a) (hkb : k ∣ t.b) (hkc : k ∣ t.c) :
    ¬ ∀ u, perimeter u < perimeter t → f t < f u := by
  intro hrec
  rcases hka with ⟨a', ha'⟩
  rcases hkb with ⟨b', hb'⟩
  rcases hkc with ⟨c', hc'⟩
  have ha0 : 0 < a' := by nlinarith [t.apos]
  have hab : a' < b' := by nlinarith [t.ab]
  have hbc : b' < c' := by nlinarith [t.bc]
  have hr' : a' ^ 2 + b' ^ 2 = c' ^ 2 := by
    have hsq : k ^ 2 * (a' ^ 2 + b' ^ 2) = k ^ 2 * c' ^ 2 := by
      calc k ^ 2 * (a' ^ 2 + b' ^ 2) = (k * a') ^ 2 + (k * b') ^ 2 := by ring
        _ = t.a ^ 2 + t.b ^ 2 := by rw [← ha', ← hb']
        _ = t.c ^ 2 := t.right
        _ = (k * c') ^ 2 := by rw [hc']
        _ = k ^ 2 * c' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hsq
  let u : Triangle := ⟨a', b', c', ha0, hab, hbc, hr'⟩
  have hper : perimeter u < perimeter t := by
    dsimp [perimeter, u]
    nlinarith [t.apos]
  have heq : f t = f u := hf u t k (by omega) ha' hb' hc'
  linarith [hrec u hper]

private lemma triangle_min_perim (t : Triangle) : 12 ≤ perimeter t := by
  have ha := t.apos
  have hab := t.ab
  have hbc := t.bc
  have hr := t.right
  by_contra hlt
  have hle : t.c ≤ 11 := by dsimp [perimeter] at hlt; omega
  have hdec : ∀ a b c : Fin 12,
      0 < a.1 → a.1 < b.1 → b.1 < c.1 → a.1 ^ 2 + b.1 ^ 2 = c.1 ^ 2 →
      12 ≤ a.1 + b.1 + c.1 := by decide
  have h12 := hdec ⟨t.a, by omega⟩ ⟨t.b, by omega⟩ ⟨t.c, by omega⟩ ha hab hbc hr
  dsimp at h12
  dsimp [perimeter] at hlt
  omega

private lemma record_ratio_iff (m : ℕ) :
    record ratio m ↔ ∃ n : ℕ, m = lowerSeq (n + 2) := by
  constructor
  · rintro ⟨t, rfl, hrec⟩
    let d := t.b - t.a
    have hd1 : 1 ≤ d := by have := t.ab; omega
    have hratio_scale : ∀ u v : Triangle, ∀ k : ℕ, 1 ≤ k →
        v.a = k * u.a → v.b = k * u.b → v.c = k * u.c → ratio v = ratio u := by
      intro u v k hk ha hb hc
      have hpu : (perimeter u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (perimeter_pos u).ne'
      have hpv : (perimeter v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (perimeter_pos v).ne'
      have hpe : perimeter v = k * perimeter u := by
        dsimp [perimeter]
        rw [ha, hb, hc]
        ring
      dsimp [ratio]
      rw [hc, hpe]
      push_cast
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hnd2 : ¬ 2 ∣ d := by
      intro ⟨k, hk⟩
      have hmod_ab : t.a % 2 = t.b % 2 := by omega
      have hr2 : (t.a ^ 2 + t.b ^ 2) % 4 = t.c ^ 2 % 4 := congrArg (· % 4) t.right
      rw [Nat.add_mod, Nat.pow_mod t.a 2 4, Nat.pow_mod t.b 2 4, Nat.pow_mod t.c 2 4] at hr2
      have ha4 : t.a % 4 < 4 := Nat.mod_lt _ (by decide)
      have hb4 : t.b % 4 < 4 := Nat.mod_lt _ (by decide)
      have hc4 : t.c % 4 < 4 := Nat.mod_lt _ (by decide)
      have hdec : ∀ a b c : Fin 4,
          a.1 % 2 = b.1 % 2 →
          ((a.1 ^ 2 % 4 + b.1 ^ 2 % 4) % 4 = c.1 ^ 2 % 4) →
          a.1 % 2 = 0 ∧ b.1 % 2 = 0 ∧ c.1 % 2 = 0 := by decide
      have hm2 := hdec ⟨t.a % 4, ha4⟩ ⟨t.b % 4, hb4⟩ ⟨t.c % 4, hc4⟩
        (by dsimp; omega) (by dsimp; exact hr2)
      dsimp at hm2
      have hdvd : 2 ∣ t.a ∧ 2 ∣ t.b ∧ 2 ∣ t.c := by omega
      exact scale_down_not_record ratio hratio_scale (by decide : 2 ≤ 2)
        hdvd.1 hdvd.2.1 hdvd.2.2 hrec
    have hnd3 : ¬ 3 ∣ d := by
      intro ⟨k, hk⟩
      have hmod_ab : t.a % 3 = t.b % 3 := by omega
      have hr3 : (t.a ^ 2 + t.b ^ 2) % 3 = t.c ^ 2 % 3 := congrArg (· % 3) t.right
      rw [Nat.add_mod, Nat.pow_mod t.a 2 3, Nat.pow_mod t.b 2 3, Nat.pow_mod t.c 2 3] at hr3
      have ha3 : t.a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hb3 : t.b % 3 < 3 := Nat.mod_lt _ (by decide)
      have hc3 : t.c % 3 < 3 := Nat.mod_lt _ (by decide)
      have hdec : ∀ a b c : Fin 3,
          a.1 = b.1 →
          ((a.1 ^ 2 % 3 + b.1 ^ 2 % 3) % 3 = c.1 ^ 2 % 3) →
          a.1 = 0 ∧ b.1 = 0 ∧ c.1 = 0 := by decide
      have hm3 := hdec ⟨t.a % 3, ha3⟩ ⟨t.b % 3, hb3⟩ ⟨t.c % 3, hc3⟩ hmod_ab hr3
      dsimp at hm3
      have hdvd : 3 ∣ t.a ∧ 3 ∣ t.b ∧ 3 ∣ t.c := by omega
      exact scale_down_not_record ratio hratio_scale (by decide : 2 ≤ 3)
        hdvd.1 hdvd.2.1 hdvd.2.2 hrec
    have hnd5 : ¬ 5 ∣ d := by
      intro ⟨k, hk⟩
      have hmod_ab : t.a % 5 = t.b % 5 := by omega
      have hr5 : (t.a ^ 2 + t.b ^ 2) % 5 = t.c ^ 2 % 5 := congrArg (· % 5) t.right
      rw [Nat.add_mod, Nat.pow_mod t.a 2 5, Nat.pow_mod t.b 2 5, Nat.pow_mod t.c 2 5] at hr5
      have ha5 : t.a % 5 < 5 := Nat.mod_lt _ (by decide)
      have hb5 : t.b % 5 < 5 := Nat.mod_lt _ (by decide)
      have hc5 : t.c % 5 < 5 := Nat.mod_lt _ (by decide)
      have hdec : ∀ a b c : Fin 5,
          a.1 = b.1 →
          ((a.1 ^ 2 % 5 + b.1 ^ 2 % 5) % 5 = c.1 ^ 2 % 5) →
          a.1 = 0 ∧ b.1 = 0 ∧ c.1 = 0 := by decide
      have hm5 := hdec ⟨t.a % 5, ha5⟩ ⟨t.b % 5, hb5⟩ ⟨t.c % 5, hc5⟩ hmod_ab hr5
      dsimp at hm5
      have hdvd : 5 ∣ t.a ∧ 5 ∣ t.b ∧ 5 ∣ t.c := by omega
      exact scale_down_not_record ratio hratio_scale (by decide : 2 ≤ 5)
        hdvd.1 hdvd.2.1 hdvd.2.2 hrec
    by_cases hd_eq1 : d = 1
    · have hpe := triangle_pell_diff t
      rw [show t.b - t.a = 1 from hd_eq1, one_pow] at hpe
      obtain ⟨k, hk⟩ := pell_descent (perimeter t + t.c) (perimeter t) hpe
      have hm12 := triangle_min_perim t
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_le : k ≤ 1 := by omega
        have hmk : perimeter t = lowerSeq k := by rw [lowerSeq, hk]
        interval_cases k <;> simp_all [lowerSeq, pell]
      exact ⟨k - 2, by rw [show k - 2 + 2 = k by omega, lowerSeq, hk]⟩
    · have hd7 : 7 ≤ d := by
        have hdec : ∀ m : Fin 7,
            1 ≤ m.1 → m.1 ≠ 1 → ¬ 2 ∣ m.1 → ¬ 3 ∣ m.1 → ¬ 5 ∣ m.1 → False := by decide
        by_contra hlt
        exact hdec ⟨d, by omega⟩ hd1 hd_eq1 hnd2 hnd3 hnd5
      have hm12 := triangle_min_perim t
      rcases eq_or_lt_of_le hm12 with hm_eq | hm_gt
      · exact ⟨0, by rw [← hm_eq]; decide⟩
      · have hex_ge : ∃ m : ℕ, perimeter t ≤ lowerSeq (m + 2) :=
          ⟨perimeter t, by
            have hle : perimeter t + 2 ≤ lowerSeq (perimeter t + 2) :=
              pell_mono.id_le (perimeter t + 2)
            omega⟩
        let m0 := Nat.find hex_ge
        have hm0_le : perimeter t ≤ lowerSeq (m0 + 2) := Nat.find_spec hex_ge
        have hm0_pos : 0 < m0 := by
          by_contra h0
          have hm0_eq : m0 = 0 := by omega
          have h12 : lowerSeq 2 = 12 := by decide
          rw [hm0_eq] at hm0_le
          simp only [zero_add, h12] at hm0_le
          omega
        let j := m0 - 1
        have hj_lt : lowerSeq (j + 2) < perimeter t := by
          have := Nat.find_min hex_ge (show j < m0 by omega)
          omega
        have hj_le : perimeter t ≤ lowerSeq (j + 3) := by
          rw [show j + 3 = m0 + 2 by omega]
          exact hm0_le
        obtain ⟨u, hu_per, hu_d⟩ := pell_triangle j
        have hlt_rat := hrec u (hu_per ▸ hj_lt)
        rw [ratio_lt_iff] at hlt_rat
        have hu_diff : u.b - u.a = 1 := by omega
        rw [hu_diff, hu_per] at hlt_rat
        have hlt_6 : lowerSeq (j + 3) < 6 * lowerSeq (j + 2) := by
          have hpos : 0 < lowerSeq (j + 1) := by
            have h0 : lowerSeq 0 = 0 := by decide
            have := pell_mono (show 0 < j + 1 by omega)
            omega
          have hrec' : lowerSeq (j + 3) + lowerSeq (j + 1) = 6 * lowerSeq (j + 2) := by
            simpa [Nat.add_assoc] using lowerSeq_rec (j + 1)
          omega
        have hpu : (0 : ℚ) < lowerSeq (j + 2) := by
          exact_mod_cast (by have := triangle_min_perim u; rw [hu_per] at this; omega :
            0 < lowerSeq (j + 2))
        have hpt : (0 : ℚ) < perimeter t := by exact_mod_cast perimeter_pos t
        rw [div_lt_div_iff₀ hpt hpu] at hlt_rat
        have hnat_lt : d * lowerSeq (j + 2) < perimeter t := by
          have hrat' : ((d * lowerSeq (j + 2) : ℕ) : ℚ) < (perimeter t : ℚ) := by
            push_cast
            simpa [d] using hlt_rat
          exact_mod_cast hrat'
        have hd_mul : 7 * lowerSeq (j + 2) ≤ d * lowerSeq (j + 2) :=
          Nat.mul_le_mul_right _ hd7
        omega
  · rintro ⟨n, rfl⟩
    obtain ⟨t, ht_per, ht_d⟩ := pell_triangle n
    refine ⟨t, ht_per, fun u hu => ?_⟩
    rw [ratio_lt_iff]
    have hdt : t.b - t.a = 1 := by omega
    have hdu : 1 ≤ u.b - u.a := by have := u.ab; omega
    rw [hdt]
    have hpu : (0 : ℚ) < perimeter u := by exact_mod_cast perimeter_pos u
    have hpt : (0 : ℚ) < perimeter t := by exact_mod_cast perimeter_pos t
    rw [div_lt_div_iff₀ hpt hpu]
    have h1 : (perimeter u : ℚ) < perimeter t := by
      exact_mod_cast (by rw [ht_per]; exact hu : perimeter u < perimeter t)
    have h2 : (perimeter t : ℚ) ≤ ((u.b - u.a : ℕ) : ℚ) * perimeter t := by
      have : (1 : ℚ) ≤ ((u.b - u.a : ℕ) : ℚ) := by exact_mod_cast hdu
      nlinarith
    simp only [Nat.cast_one, one_mul]
    linarith

private lemma inradius_decomp (t : Triangle) :
    ∃ r u v : ℕ, 1 ≤ r ∧ 1 ≤ u ∧ u < v ∧ u * v = 2 * r ^ 2 ∧
      t.a = 2 * r + u ∧ t.b = 2 * r + v ∧ t.c = 2 * r + u + v ∧
      perimeter t = 6 * r + 2 * u + 2 * v := by
  have hsum_even : (t.a + t.b + t.c) % 2 = 0 := by
    have hr := congrArg (· % 2) t.right
    rw [Nat.add_mod, Nat.pow_mod t.a 2 2, Nat.pow_mod t.b 2 2, Nat.pow_mod t.c 2 2] at hr
    have ha2 := Nat.mod_lt t.a (by decide : 0 < 2)
    have hb2 := Nat.mod_lt t.b (by decide : 0 < 2)
    have hc2 := Nat.mod_lt t.c (by decide : 0 < 2)
    interval_cases h1 : t.a % 2 <;> interval_cases h2 : t.b % 2 <;>
      interval_cases h3 : t.c % 2 <;> omega
  have htri : t.c < t.a + t.b := by
    have : t.c ^ 2 < (t.a + t.b) ^ 2 := by
      rw [← t.right]
      have := t.apos
      have := t.ab
      nlinarith
    nlinarith
  have hdvd2 : 2 ∣ t.a + t.b - t.c := by omega
  let r := (t.a + t.b - t.c) / 2
  have hr_eq : 2 * r = t.a + t.b - t.c := Nat.mul_div_cancel' hdvd2
  have hr_pos : 1 ≤ r := by omega
  let u := t.c - t.b
  let v := t.c - t.a
  have hu_pos : 1 ≤ u := by have := t.bc; omega
  have huv_lt : u < v := by have := t.ab; have := t.bc; omega
  have huv_eq : u * v = 2 * r ^ 2 := by
    have hu_eq : (u : ℤ) = t.c - t.b := by have := t.bc; omega
    have hv_eq : (v : ℤ) = t.c - t.a := by have := t.ab; have := t.bc; omega
    have hr_eq' : 2 * (r : ℤ) = t.a + t.b - t.c := by omega
    have hright : (t.a : ℤ) ^ 2 + (t.b : ℤ) ^ 2 = (t.c : ℤ) ^ 2 := by exact_mod_cast t.right
    have hz : (u : ℤ) * v = 2 * (r : ℤ) ^ 2 := by nlinarith
    exact_mod_cast hz
  refine ⟨r, u, v, hr_pos, hu_pos, huv_lt, huv_eq, ?_, ?_, ?_, ?_⟩
  · have := t.bc; omega
  · have := t.ab; have := t.bc; omega
  · have := t.ab; have := t.bc; omega
  · dsimp [perimeter]; have := t.ab; have := t.bc; omega

private lemma neg_ratio_lt_iff (t₁ t₂ : Triangle)
    {r₁ u₁ v₁ r₂ u₂ v₂ : ℕ}
    (ht₁ : 1 ≤ r₁ ∧ perimeter t₁ = 6 * r₁ + 2 * u₁ + 2 * v₁ ∧ t₁.c = 2 * r₁ + u₁ + v₁)
    (ht₂ : 1 ≤ r₂ ∧ perimeter t₂ = 6 * r₂ + 2 * u₂ + 2 * v₂ ∧ t₂.c = 2 * r₂ + u₂ + v₂) :
    -ratio t₁ < -ratio t₂ ↔ r₁ * (u₂ + v₂) < r₂ * (u₁ + v₁) := by
  have hp₁ : (0 : ℚ) < perimeter t₁ := by exact_mod_cast perimeter_pos t₁
  have hp₂ : (0 : ℚ) < perimeter t₂ := by exact_mod_cast perimeter_pos t₂
  have heq₁ : 1 - 2 * ratio t₁ = (2 * (r₁ : ℚ)) / perimeter t₁ := by
    dsimp [ratio]
    rw [ht₁.2.1, ht₁.2.2]
    push_cast
    have hm₁ : (6 * (r₁ : ℚ) + 2 * u₁ + 2 * v₁) ≠ 0 := by
      have : (1 : ℚ) ≤ r₁ := by exact_mod_cast ht₁.1
      positivity
    rw [eq_div_iff hm₁, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hm₁]
    ring
  have heq₂ : 1 - 2 * ratio t₂ = (2 * (r₂ : ℚ)) / perimeter t₂ := by
    dsimp [ratio]
    rw [ht₂.2.1, ht₂.2.2]
    push_cast
    have hm₂ : (6 * (r₂ : ℚ) + 2 * u₂ + 2 * v₂) ≠ 0 := by
      have : (1 : ℚ) ≤ r₂ := by exact_mod_cast ht₂.1
      positivity
    rw [eq_div_iff hm₂, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hm₂]
    ring
  have h1 : -ratio t₁ < -ratio t₂ ↔ 1 - 2 * ratio t₁ < 1 - 2 * ratio t₂ := by
    constructor <;> intro h <;> linarith
  rw [h1, heq₁, heq₂, div_lt_div_iff₀ hp₁ hp₂, ht₁.2.1, ht₂.2.1]
  constructor
  · intro h
    have hq : (r₁ : ℚ) * (u₂ + v₂) < (r₂ : ℚ) * (u₁ + v₁) := by
      push_cast at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (r₁ : ℚ) * (u₂ + v₂) < (r₂ : ℚ) * (u₁ + v₁) := by exact_mod_cast h
    push_cast
    linarith

private lemma upper_triangle (r : ℕ) (hr : 1 ≤ r) :
    ∃ t : Triangle, perimeter t = upperSeq (r + 1) ∧
      t.c = 2 * r + 1 + 2 * r ^ 2 := by
  let a := 2 * r + 1
  let b := 2 * r + 2 * r ^ 2
  let c := 2 * r + 1 + 2 * r ^ 2
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hbc : b < c := by dsimp [b, c]; omega
  have hright : a ^ 2 + b ^ 2 = c ^ 2 := by dsimp [a, b, c]; ring
  refine ⟨⟨a, b, c, ha, hab, hbc, hright⟩, ?_, rfl⟩
  dsimp [perimeter, upperSeq, a, b, c]
  have : 1 ≤ 2 * (r + 1) := by omega
  zify [this]
  ring

private lemma upper_gt_bounds {r u v rp : ℕ} (hr3 : 3 ≤ r) (hu2 : 2 ≤ u) (huv : u < v)
    (huv_eq : u * v = 2 * r ^ 2) (huv_gt : 3 * r < u + v)
    (hrp : rp = (u + v + 2 * r - 1) / (2 * r)) :
    1 ≤ rp ∧ u + v ≤ 2 * r * rp ∧ upperSeq (rp + 1) < 6 * r + 2 * u + 2 * v := by
  have hrp_pos : 1 ≤ rp := by
    rw [hrp]
    exact Nat.div_pos (by omega) (by omega)
  have hdiv_le : 2 * r * rp ≤ u + v + 2 * r - 1 := by
    rw [hrp]
    exact Nat.mul_div_le _ (2 * r)
  have hlt_rem : u + v + 2 * r - 1 < 2 * r * (rp + 1) := by
    rw [hrp]
    exact Nat.lt_mul_div_succ (u + v + 2 * r - 1) (by omega : 0 < 2 * r)
  have hmul_add : 2 * r * (rp + 1) = 2 * r * rp + 2 * r := by ring
  have hmul_sub : 2 * r * (rp - 1) + 2 * r = 2 * r * rp := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hrp_pos]
  clear hrp
  have hrp_bounds : u + v ≤ 2 * r * rp ∧ 2 * r * (rp - 1) < u + v := ⟨by omega, by omega⟩
  have hrp_ge2 : 2 ≤ rp := by
    by_contra hrp1
    have : rp ≤ 1 := by omega
    have : 2 * r * rp ≤ 2 * r := by nlinarith
    omega
  have hu_le : u ≤ r ^ 2 := by
    have : 2 * v ≤ 2 * r ^ 2 := by nlinarith
    nlinarith
  have huv_ub : u + v ≤ r ^ 2 + 2 := by
    have hu_pos_z : (0 : ℤ) < u := by omega
    have huv_eq_z : (u : ℤ) * v = 2 * (r : ℤ) ^ 2 := by exact_mod_cast huv_eq
    have hprod : ((u : ℤ) - 2) * ((r : ℤ) ^ 2 - u) ≥ 0 := by
      have h1 : (2 : ℤ) ≤ u := by exact_mod_cast hu2
      have h2 : (u : ℤ) ≤ (r : ℤ) ^ 2 := by exact_mod_cast hu_le
      nlinarith
    have hmul : (u : ℤ) * ((r : ℤ) ^ 2 + 2 - (u + v)) = ((u : ℤ) - 2) * ((r : ℤ) ^ 2 - u) := by
      linarith
    have hge : (0 : ℤ) ≤ (u : ℤ) * ((r : ℤ) ^ 2 + 2 - (u + v)) := by linarith
    have hnonneg : (0 : ℤ) ≤ (r : ℤ) ^ 2 + 2 - (u + v) := nonneg_of_mul_nonneg_right hge hu_pos_z
    omega
  have hupper_eq : upperSeq (rp + 1) = 4 * rp ^ 2 + 6 * rp + 2 := by
    dsimp [upperSeq]
    have : 1 ≤ 2 * (rp + 1) := by omega
    zify [this]
    ring
  refine ⟨hrp_pos, hrp_bounds.1, ?_⟩
  rw [hupper_eq]
  by_cases hrp2 : rp = 2
  · rw [hrp2]
    norm_num
    omega
  · have hrp3 : 3 ≤ rp := by omega
    have hr4 : 4 ≤ r := by
      by_contra hr3'
      have hreq3 : r = 3 := by omega
      rw [hreq3] at huv_ub hrp_bounds
      have : 2 * 3 * (rp - 1) < u + v := hrp_bounds.2
      omega
    have h2rp_ub : 2 * rp ≤ r + 2 := by
      have h1 : 2 * r * rp ≤ (r + 2) * r + 1 := by nlinarith
      by_contra hbad
      have h2 : r + 3 ≤ 2 * rp := by omega
      have h3 : (r + 3) * r ≤ 2 * r * rp := by nlinarith
      nlinarith
    have hquad : 2 * rp ^ 2 + 3 * rp < 2 * r * rp + r := by
      by_cases hr4' : r = 4
      · rw [hr4'] at h2rp_ub ⊢
        have hrp3' : rp = 3 := by omega
        rw [hrp3']
        norm_num
      · have hr5 : 5 ≤ r := by omega
        have hquad_z : 2 * (rp : ℤ) ^ 2 + 3 * rp < 2 * r * rp + r := by
          have h1 : (3 : ℤ) ≤ rp := by exact_mod_cast hrp3
          have h2 : 2 * (rp : ℤ) ≤ r + 2 := by exact_mod_cast h2rp_ub
          have h3 : (0 : ℤ) ≤ (rp - 3) * (2 * rp + 1) := by nlinarith only [h1]
          have h4 : (0 : ℤ) ≤ ((r : ℤ) + 2 - 2 * rp) * (2 * rp + 1) := by nlinarith only [h1, h2]
          linarith
        exact_mod_cast hquad_z
    have hm_lb : 4 * r * rp + 2 * r + 2 ≤ 6 * r + 2 * u + 2 * v := by
      have h1 : 2 * r * (rp - 1) + 1 ≤ u + v := hrp_bounds.2
      zify [hrp_pos] at h1 ⊢
      ring_nf at h1 ⊢
      linarith
    linarith [hquad, hm_lb]

private lemma upper_not_beaten {r r' u' v' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r') (hu' : 1 ≤ u')
    (huv'_eq : u' * v' = 2 * r' ^ 2)
    (hper : 6 * r' + 2 * u' + 2 * v' < 6 * r + 2 * 1 + 2 * (2 * r ^ 2)) :
    r * (u' + v') < r' * (1 + 2 * r ^ 2) := by
  by_contra hnot
  have hle : r' * (1 + 2 * r ^ 2) ≤ r * (u' + v') := by omega
  have huv'_ub : u' + v' ≤ 1 + 2 * r' ^ 2 := by
    have hv' : 1 ≤ v' := Nat.pos_of_ne_zero fun hv0 => by
      rw [hv0, mul_zero] at huv'_eq
      nlinarith
    have hu'_pos_z : (0 : ℤ) < u' := by exact_mod_cast hu'
    have huv'_eq_z : (u' : ℤ) * v' = 2 * (r' : ℤ) ^ 2 := by exact_mod_cast huv'_eq
    have hu'_le : u' ≤ 2 * r' ^ 2 := by
      rw [← huv'_eq]
      exact Nat.le_mul_of_pos_right u' hv'
    have hprod : ((u' : ℤ) - 1) * (2 * (r' : ℤ) ^ 2 - u') ≥ 0 := by
      have h1 : (1 : ℤ) ≤ u' := by exact_mod_cast hu'
      have h2 : (u' : ℤ) ≤ 2 * (r' : ℤ) ^ 2 := by exact_mod_cast hu'_le
      nlinarith
    have hmul : (u' : ℤ) * (1 + 2 * (r' : ℤ) ^ 2 - (u' + v')) =
        ((u' : ℤ) - 1) * (2 * (r' : ℤ) ^ 2 - u') := by
      linarith
    have hge : (0 : ℤ) ≤ (u' : ℤ) * (1 + 2 * (r' : ℤ) ^ 2 - (u' + v')) := by linarith
    have hnonneg : (0 : ℤ) ≤ 1 + 2 * (r' : ℤ) ^ 2 - (u' + v') :=
      nonneg_of_mul_nonneg_right hge hu'_pos_z
    omega
  by_cases hrr' : r' ≤ r
  · have hrr'2 : r' = r := by
      by_contra hne
      have hlt : r' < r := by omega
      have hstrict : r * (1 + 2 * r' ^ 2) < r' * (1 + 2 * r ^ 2) := by
        have hr'z : (r' : ℤ) < r := by exact_mod_cast hlt
        have hr1z : (1 : ℤ) ≤ r' := by exact_mod_cast hr'
        have hdiff_pos : 0 < ((r : ℤ) - r') * (2 * r * r' - 1) := by
          have h1 : (0 : ℤ) < r - r' := by linarith
          have h2 : (0 : ℤ) < 2 * r * r' - 1 := by nlinarith only [hr'z, hr1z]
          exact mul_pos h1 h2
        have hineq : (r : ℤ) * (1 + 2 * (r' : ℤ) ^ 2) < (r' : ℤ) * (1 + 2 * (r : ℤ) ^ 2) := by
          linarith
        exact_mod_cast hineq
      have hmul_ub : r * (u' + v') ≤ r * (1 + 2 * r' ^ 2) := Nat.mul_le_mul_left r huv'_ub
      omega
    subst hrr'2
    have : u' + v' < 1 + 2 * r' ^ 2 := by omega
    have hmul_le : r' * (u' + v') < r' * (1 + 2 * r' ^ 2) :=
      Nat.mul_lt_mul_of_pos_left this hr'
    omega
  · have hrp1 : r + 1 ≤ r' := by omega
    have h1 : r * (6 * r' + 2 * u' + 2 * v') ≥ 6 * r * r' + 2 * (r' * (1 + 2 * r ^ 2)) := by
      nlinarith
    have h2 : 6 * r * r' + 2 * (r' * (1 + 2 * r ^ 2)) ≥
        6 * r * (r + 1) + 2 * ((r + 1) * (1 + 2 * r ^ 2)) := by
      nlinarith
    have h3 : 6 * r * (r + 1) + 2 * ((r + 1) * (1 + 2 * r ^ 2)) >
        r * (6 * r + 2 * 1 + 2 * (2 * r ^ 2)) := by
      nlinarith
    have hper_lt : r * (6 * r' + 2 * u' + 2 * v') < r * (6 * r + 2 * 1 + 2 * (2 * r ^ 2)) :=
      Nat.mul_lt_mul_of_pos_left hper hr
    omega

private lemma record_neg_ratio_iff (m : ℕ) :
    record (fun t => -ratio t) m ↔ ∃ n : ℕ, m = upperSeq (n + 2) := by
  constructor
  · rintro ⟨t, rfl, hrec⟩
    obtain ⟨r, u, v, hr, hu, huv, huv_eq, _, _, htc, htp⟩ := inradius_decomp t
    rcases eq_or_lt_of_le hu with rfl | hu2
    · have hv : v = 2 * r ^ 2 := by simpa using huv_eq
      refine ⟨r - 1, ?_⟩
      have hper_eq : 6 * r + 2 * 1 + 2 * v = upperSeq (r + 1) := by
        rw [hv, upperSeq]
        have : 1 ≤ 2 * (r + 1) := by omega
        zify [this]
        ring
      rw [htp, hper_eq, show r - 1 + 2 = r + 1 by omega]
    · exfalso
      have hr2 : 2 ≤ r := by
        by_contra hr1
        have hreq1 : r = 1 := by omega
        subst hreq1
        have hlt : u * u < 2 := by nlinarith
        have : 4 ≤ u * u := by nlinarith
        omega
      by_cases huv_le : u + v ≤ 3 * r
      · obtain ⟨t', ht'p, ht'c⟩ := upper_triangle 1 (by decide)
        have hper_lt : perimeter t' < perimeter t := by
          have hupper2 : upperSeq 2 = 12 := by decide
          rw [ht'p, hupper2, htp]
          nlinarith
        have hlt := hrec t' hper_lt
        rw [neg_ratio_lt_iff t t' ⟨hr, htp, htc⟩
          ⟨by decide, ht'p.trans (by decide : upperSeq 2 = 6 * 1 + 2 * 1 + 2 * 2), ht'c⟩] at hlt
        nlinarith
      · have huv_gt : 3 * r < u + v := by omega
        have hr3 : 3 ≤ r := by
          by_contra hr2'
          have hreq2 : r = 2 := by omega
          subst hreq2
          have : u * v = 8 := huv_eq
          have : u < 3 := by nlinarith
          have : u = 2 := by omega
          subst this
          omega
        obtain ⟨hrp_pos, hrp_le, hper_lt⟩ := upper_gt_bounds hr3 hu2 huv huv_eq huv_gt rfl
        set rp := (u + v + 2 * r - 1) / (2 * r)
        obtain ⟨t', ht'p, ht'c⟩ := upper_triangle rp hrp_pos
        have hlt := hrec t' (by rw [ht'p, htp]; exact hper_lt)
        have ht'p' : perimeter t' = 6 * rp + 2 * 1 + 2 * (2 * rp ^ 2) := by
          rw [ht'p, upperSeq]
          have : 1 ≤ 2 * (rp + 1) := by omega
          zify [this]
          ring
        rw [neg_ratio_lt_iff t t' ⟨hr, htp, htc⟩ ⟨hrp_pos, ht'p', ht'c⟩] at hlt
        nlinarith
  · rintro ⟨n, rfl⟩
    let r := n + 1
    obtain ⟨t, ht_per, ht_c⟩ := upper_triangle r (by omega)
    have hupper_eq : upperSeq (n + 2) = 6 * r + 2 * 1 + 2 * (2 * r ^ 2) := by
      rw [show n + 2 = r + 1 by omega, upperSeq]
      have : 1 ≤ 2 * (r + 1) := by omega
      zify [this]
      ring
    refine ⟨t, ht_per.trans (by rw [show n + 2 = r + 1 by omega]), fun t' ht' => ?_⟩
    obtain ⟨r', u', v', hr', hu', huv', huv'_eq, _, _, ht'c, ht'p⟩ := inradius_decomp t'
    rw [neg_ratio_lt_iff t t' ⟨by omega, ht_per.trans hupper_eq, ht_c⟩ ⟨hr', ht'p, ht'c⟩]
    have hper : 6 * r' + 2 * u' + 2 * v' < 6 * r + 2 * 1 + 2 * (2 * r ^ 2) := by
      rw [← ht'p, ← hupper_eq]
      exact ht'
    exact upper_not_beaten (by omega) hr' hu' huv'_eq hper

private lemma main' : Statement := by
  refine ⟨?_, record_ratio_iff, record_neg_ratio_iff, rfl, rfl, lowerSeq_rec⟩
  intro k
  constructor
  · intro h
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    obtain ⟨t, _, _⟩ := pell_triangle 0
    have h0 := h t
    have hp := ratio_pos t
    simp at h0
    linarith
  · intro hk t
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    exact (ratio_lt_one t).trans_le h1

end OMA.Proof_oeis_a001542

theorem OMA.solution : type_of% @OMA.S_oeis_a001542.main := OMA.Proof_oeis_a001542.main'
