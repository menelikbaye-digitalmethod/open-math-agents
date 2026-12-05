import OMAStatements.S_mo_152689

/-!
The finite-window question was posed by Victor Wang at https://mathoverflow.net/questions/152689.
Eleven consecutive terms taking at most two values force the full sequence to be
constant. If three-term sums return below a fixed height, matching windows give
a finite cyclic word. For a prescribed period, a cubic window bound suffices.

The integer descent below, through no_four_squares_ap, is from @nitdaman,
https://github.com/lefttosolve2/open-math-agents/pull/852.
-/

namespace OMA.R_mo_152689_R1

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h1]
  omega

private lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  rw [h1]
  omega

private lemma coprime_mul_eq_mul_pos {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D) (heq : A * B = C * D) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      A = a * b ∧ B = c * d ∧ C = a * c ∧ D = b * d ∧
      Nat.Coprime a b ∧ Nat.Coprime a d ∧ Nat.Coprime b c ∧ Nat.Coprime c d := by
  set a := Nat.gcd A C
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left C hA
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left A C
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right A C
  have hb_pos : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  have hc_pos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  have hbc : Nat.Coprime b c := by
    have hgcd : Nat.gcd (a * b) (a * c) = a := by rw [← hb, ← hc]
    rw [Nat.gcd_mul_left] at hgcd
    have h1 : a * Nat.gcd b c = a * 1 := by simpa using hgcd
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  have hmul : b * B = c * D := by
    have h1 : a * (b * B) = a * (c * D) := by
      calc a * (b * B) = (a * b) * B := by ring
        _ = A * B := by rw [← hb]
        _ = C * D := heq
        _ = (a * c) * D := by rw [hc]
        _ = a * (c * D) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  obtain ⟨d, hd⟩ := hbc.symm.dvd_of_dvd_mul_left ⟨D, hmul⟩
  have hd_pos : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  have hD_eq : D = b * d := by
    have h1 : c * D = c * (b * d) := by
      calc c * D = b * B := hmul.symm
        _ = b * (c * d) := by rw [hd]
        _ = c * (b * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hab : Nat.Coprime a b := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).1).1
  have had : Nat.Coprime a d := by
    rw [hb, hd] at hAB
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hAB).1).2
  have hcd : Nat.Coprime c d := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).2).2
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hb, hd, hc, hD_eq, hab, had, hbc, hcd⟩

private lemma isSquare_of_coprime_mul_eq_sq_left {x y z : ℕ} (hxy : Nat.Coprime x y)
    (heq : x * y = z ^ 2) : ∃ u : ℕ, x = u ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · set u := Nat.gcd x z
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z hx_pos
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hx'_pos : 0 < x' := by
      by_contra h; have : x' = 0 := by omega
      rw [this, mul_zero] at hx'; omega
    have hcop_xz : Nat.Coprime x' z' := by
      have hgcd : Nat.gcd (u * x') (u * z') = u := by rw [← hx', ← hz']
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hu_pos (by simpa using hgcd)
    have hmul : x' * y = u * z' ^ 2 := by
      have h1 : u * (x' * y) = u * (u * z' ^ 2) := by
        calc u * (x' * y) = (u * x') * y := by ring
          _ = x * y := by rw [← hx']
          _ = z ^ 2 := heq
          _ = (u * z') ^ 2 := by rw [hz']
          _ = u * (u * z' ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hu_pos h1
    have hx'_dvd_u : x' ∣ u := (hcop_xz.pow_right 2).dvd_of_dvd_mul_right ⟨y, hmul.symm⟩
    obtain ⟨k, hk⟩ := hx'_dvd_u
    have hy_eq : y = k * z' ^ 2 := by
      have h1 : x' * y = x' * (k * z' ^ 2) := by rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hx'_pos h1
    have hk_dvd_x : k ∣ x := ⟨x' * x', by change x = u * x' at hx'; rw [hx', hk]; ring⟩
    have hk_dvd_y : k ∣ y := ⟨z' ^ 2, hy_eq⟩
    have hk1 : k = 1 := by
      have hkg : k ∣ Nat.gcd x y := Nat.dvd_gcd hk_dvd_x hk_dvd_y
      rw [hxy.gcd_eq_one] at hkg
      exact Nat.dvd_one.mp hkg
    refine ⟨u, ?_⟩
    change x = u * x' at hx'
    rw [hx', hk, hk1, mul_one, sq]

private lemma coprime_mul_eq_sq {x y z : ℕ} (hxy : Nat.Coprime x y) (heq : x * y = z ^ 2) :
    ∃ u v : ℕ, x = u ^ 2 ∧ y = v ^ 2 ∧ Nat.Coprime u v := by
  obtain ⟨u, hx⟩ := isSquare_of_coprime_mul_eq_sq_left hxy heq
  obtain ⟨v, hy⟩ := isSquare_of_coprime_mul_eq_sq_left hxy.symm (by rwa [mul_comm])
  have huv : Nat.Coprime u v := by
    rw [hx, hy, sq, sq] at hxy
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hxy).1).1
  exact ⟨u, v, hx, hy, huv⟩

private lemma coprime_half_sum_diff {m n : ℕ} (hmn : Nat.Coprime m n) (hsame : m % 2 = n % 2)
    (hlt : n < m) : Nat.Coprime ((m + n) / 2) ((m - n) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (m + n) / 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (m - n) / 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpm : p ∣ m := by
    have : (m + n) / 2 + (m - n) / 2 = m := by omega
    rw [← this]; exact dvd_add hp1 hp2
  have hpn : p ∣ n := by
    have : (m + n) / 2 - (m - n) / 2 = n := by omega
    rw [← this]; exact Nat.dvd_sub hp1 hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hmn.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 4 * a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp3a : p ∣ 3 * a ^ 2 := by
    have hsub : 4 * a ^ 2 + d ^ 2 - (a ^ 2 + d ^ 2) = 3 * a ^ 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  rcases hp.dvd_mul.mp hp3a with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hmod : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
      simp [sq, Nat.add_mod, Nat.mul_mod]
    rw [hsq] at hmod
    have ha3 : 3 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have hd3 : 3 ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have h3 : 3 ∣ Nat.gcd a d := Nat.dvd_gcd ha3 hd3
    rw [had.gcd_eq_one] at h3
    omega
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := by
      have hsub : a ^ 2 + d ^ 2 - a ^ 2 = d ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp1 hpa2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

private lemma eq_of_coprime_mul_eq {x y u v : ℕ} (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (heq : x * u = y * v) : x = v ∧ y = u := by
  have hxv : x ∣ v := hxy.dvd_of_dvd_mul_left ⟨u, heq.symm⟩
  have hvx : v ∣ x := huv.symm.dvd_of_dvd_mul_right ⟨y, by rw [mul_comm v y, ← heq]⟩
  have h1 : x = v := Nat.dvd_antisymm hxv hvx
  have hyu : y ∣ u := hxy.symm.dvd_of_dvd_mul_left ⟨v, heq⟩
  have huy : u ∣ y := huv.dvd_of_dvd_mul_right ⟨x, by rw [mul_comm u x, heq]⟩
  exact ⟨h1, Nat.dvd_antisymm hyu huy⟩

private lemma system_S_to_P {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) :
    ∃ a d b c : ℕ, 0 < a ∧ 0 < d ∧ Nat.Coprime a d ∧
      a ^ 2 + d ^ 2 = b ^ 2 ∧ 4 * a ^ 2 + d ^ 2 = c ^ 2 ∧ c ≤ A := by
  have h2AB : 2 ∣ A * B := ⟨C * D, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_pos : 0 < A' := by omega
    have hA'B : Nat.Coprime A' B := by
      rw [hA'] at hAB
      exact (Nat.coprime_mul_iff_left.mp hAB).2
    have hmul' : A' * B = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hA'eq, hBeq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA'_pos hB hC hD hA'B hCD hmul'
    have hpoly : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
      rw [hA', hA'eq, hBeq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (4 * a ^ 2 + d ^ 2) (a ^ 2 + d ^ 2) :=
      (coprime_sq_add_four_sq had).symm
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨a, d, b, c, ha, hd, had, h1.symm, h2.symm, ?_⟩
    have hcB : c ≤ B := by
      rw [hBeq]
      exact Nat.le_mul_of_pos_right c hd
    omega
  · have hB'_pos : 0 < B' := by omega
    have hAB' : Nat.Coprime A B' := by
      rw [hB'] at hAB
      exact (Nat.coprime_mul_iff_right.mp hAB).2
    have hmul' : A * B' = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hAeq, hB'eq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA hB'_pos hC hD hAB' hCD hmul'
    have hpoly : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + 4 * d ^ 2) := by
      rw [hB', hAeq, hB'eq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (a ^ 2 + d ^ 2) (a ^ 2 + 4 * d ^ 2) := by
      have h := coprime_sq_add_four_sq had.symm
      rwa [add_comm (d ^ 2) (a ^ 2), add_comm (4 * d ^ 2) (a ^ 2)] at h
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨d, a, c, b, hd, ha, had.symm, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [hAeq]
      exact Nat.le_mul_of_pos_left b ha

private lemma system_P_odd_step {a d b c : ℕ} (ha : 0 < a) (hd : 0 < d) (had : Nat.Coprime a d)
    (hdeven : ¬ 2 ∣ d) (hb : a ^ 2 + d ^ 2 = b ^ 2) (hc : 4 * a ^ 2 + d ^ 2 = c ^ 2) :
    ∃ a1 d1 b1 c1 : ℕ, 0 < a1 ∧ 0 < d1 ∧ Nat.Coprime a1 d1 ∧
      a1 ^ 2 + d1 ^ 2 = b1 ^ 2 ∧ 4 * a1 ^ 2 + d1 ^ 2 = c1 ^ 2 ∧ c1 < c := by
  have hd_odd : d % 2 = 1 := by omega
  have haeven : 2 ∣ a := by
    by_contra haodd
    have ha_odd : a % 2 = 1 := by omega
    have h1 := sq_mod_four_of_odd ha_odd
    have h2 := sq_mod_four_of_odd hd_odd
    have hbm : b ^ 2 % 4 = 2 := by rw [← hb]; omega
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have := sq_mod_four_of_even hb0; omega
    · have := sq_mod_four_of_odd hb1; omega
  obtain ⟨a', ha'⟩ := haeven
  have ha'_pos : 0 < a' := by omega
  have ha2_mod : a ^ 2 % 2 = 0 := by
    rw [ha']
    have h2 : (2 * a') ^ 2 = 2 * (2 * a' ^ 2) := by ring
    omega
  have hb_odd : b % 2 = 1 := by
    have h1 : b ^ 2 % 2 = 1 := by rw [← hb, Nat.add_mod, ha2_mod, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hc_odd : c % 2 = 1 := by
    have h1 : c ^ 2 % 2 = 1 := by
      rw [← hc, Nat.add_mod]
      have h4 : (4 * a ^ 2) % 2 = 0 := by omega
      rw [h4, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hdb : d < b := by nlinarith
  have hdc : d < c := by nlinarith
  have hbd_cop : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa2 : p ∣ a ^ 2 := by
      have hsub : b ^ 2 - d ^ 2 = a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpb (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hcd_cop : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; exact hdeven hpd
    have hp4a2 : p ∣ 4 * a ^ 2 := by
      have hsub : c ^ 2 - d ^ 2 = 4 * a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hp.dvd_mul.mp hp4a2 with hp4 | hpa2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hpne2
      · exact hpa2
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxy1_cop : Nat.Coprime ((b + d) / 2) ((b - d) / 2) :=
    coprime_half_sum_diff hbd_cop (by omega) hdb
  have hxy1_mul : ((b + d) / 2) * ((b - d) / 2) = a' ^ 2 := by
    set x1 := (b + d) / 2
    set y1 := (b - d) / 2
    have h1 : 2 * x1 = b + d := by omega
    have h2 : 2 * y1 = b - d := by omega
    zify [hdb.le] at h1 h2 hb ha' ⊢
    have h4 : 4 * ((x1 : ℤ) * (y1 : ℤ)) = 4 * ((a' : ℤ) ^ 2) := by
      calc 4 * ((x1 : ℤ) * (y1 : ℤ))
          = (2 * (x1 : ℤ)) * (2 * (y1 : ℤ)) := by ring
        _ = ((b : ℤ) + (d : ℤ)) * ((b : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (b : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = (a : ℤ) ^ 2 := by linarith only [hb]
        _ = (2 * (a' : ℤ)) ^ 2 := by rw [ha']
        _ = 4 * ((a' : ℤ) ^ 2) := by ring
    linarith only [h4]
  obtain ⟨p, q, hp_eq, hq_eq, hpq_cop⟩ := coprime_mul_eq_sq hxy1_cop hxy1_mul
  have hp_pos : 0 < p := by
    by_contra h; have : p = 0 := by omega
    rw [this] at hp_eq; omega
  have hq_pos : 0 < q := by
    by_contra h; have : q = 0 := by omega
    rw [this] at hq_eq; omega
  have ha'_pq : a' = p * q := by
    have hsq : a' ^ 2 = (p * q) ^ 2 := by
      calc a' ^ 2 = ((b + d) / 2) * ((b - d) / 2) := hxy1_mul.symm
        _ = p ^ 2 * q ^ 2 := by rw [hp_eq, hq_eq]
        _ = (p * q) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hxy2_cop : Nat.Coprime ((c + d) / 2) ((c - d) / 2) :=
    coprime_half_sum_diff hcd_cop (by omega) hdc
  have hxy2_mul : ((c + d) / 2) * ((c - d) / 2) = a ^ 2 := by
    set x2 := (c + d) / 2
    set y2 := (c - d) / 2
    have h1 : 2 * x2 = c + d := by omega
    have h2 : 2 * y2 = c - d := by omega
    zify [hdc.le] at h1 h2 hc ⊢
    have h4 : 4 * ((x2 : ℤ) * (y2 : ℤ)) = 4 * ((a : ℤ) ^ 2) := by
      calc 4 * ((x2 : ℤ) * (y2 : ℤ))
          = (2 * (x2 : ℤ)) * (2 * (y2 : ℤ)) := by ring
        _ = ((c : ℤ) + (d : ℤ)) * ((c : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = 4 * ((a : ℤ) ^ 2) := by linarith only [hc]
    linarith only [h4]
  obtain ⟨u, v, hu_eq, hv_eq, huv_cop⟩ := coprime_mul_eq_sq hxy2_cop hxy2_mul
  have hu_pos : 0 < u := by
    by_contra h; have : u = 0 := by omega
    rw [this] at hu_eq; omega
  have hv_pos : 0 < v := by
    by_contra h; have : v = 0 := by omega
    rw [this] at hv_eq; omega
  have ha_uv : a = u * v := by
    have hsq : a ^ 2 = (u * v) ^ 2 := by
      calc a ^ 2 = ((c + d) / 2) * ((c - d) / 2) := hxy2_mul.symm
        _ = u ^ 2 * v ^ 2 := by rw [hu_eq, hv_eq]
        _ = (u * v) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hp2_sub_q2 : p ^ 2 = q ^ 2 + d := by omega
  have hu2_sub_v2 : u ^ 2 = v ^ 2 + d := by omega
  have huv_lt : v < u := by
    have : v ^ 2 < u ^ 2 := by omega
    nlinarith only [this]
  have hS_sq : u ^ 2 + q ^ 2 = p ^ 2 + v ^ 2 := by omega
  have hS_mul : u * v = 2 * p * q := by linarith only [ha', ha'_pq, ha_uv]
  obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hc1_le⟩ :=
    system_S_to_P hu_pos hv_pos hp_pos hq_pos huv_lt huv_cop hpq_cop hS_sq hS_mul
  have hu_lt_c : u < c := by
    have huc : u ^ 2 + v ^ 2 = c := by omega
    have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) u
    have hv_pos2 : 0 < v ^ 2 := by positivity
    omega
  exact ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, lt_of_le_of_lt hc1_le hu_lt_c⟩

private lemma no_system_P :
    ∀ c : ℕ, ∀ a d b : ℕ, 0 < a → 0 < d → Nat.Coprime a d →
      a ^ 2 + d ^ 2 = b ^ 2 → 4 * a ^ 2 + d ^ 2 = c ^ 2 → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a d b ha hd had hb hc
    have hbc : b < c := by nlinarith
    by_cases hdeven : 2 ∣ d
    · obtain ⟨e, he⟩ := hdeven
      have he_pos : 0 < e := by omega
      have hc2 : 2 ∣ c := by
        have h2c2 : 2 ∣ c ^ 2 := ⟨2 * a ^ 2 + 2 * e ^ 2, by rw [← hc, he]; ring⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2c2
      obtain ⟨f, hf⟩ := hc2
      have hea : Nat.Coprime e a := by
        rw [he] at had
        exact (Nat.coprime_mul_iff_right.mp had).2.symm
      have hf_eq : e ^ 2 + a ^ 2 = f ^ 2 := by nlinarith
      have hb_eq : 4 * e ^ 2 + a ^ 2 = b ^ 2 := by nlinarith
      exact ih b hbc e a f he_pos ha hea hf_eq hb_eq
    · obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hlt⟩ :=
        system_P_odd_step ha hd had hdeven hb hc
      exact ih c1 hlt a1 d1 b1 ha1 hd1 had1 hb1 hc1

private lemma no_system_S {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) : False := by
  obtain ⟨a, d, b, c, ha, hd, had, hb, hc, _⟩ :=
    system_S_to_P hA hB hC hD hAB_lt hAB hCD hsq hmul
  exact no_system_P c a d b ha hd had hb hc

private lemma no_R_S_T_U {R S T U : ℕ} (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) (hU : 0 < U)
    (hRU : Nat.Coprime R U) (hTS : Nat.Coprime T S)
    (heq1 : T ^ 2 = S ^ 2 + 2 * R * U) (heq2 : R ^ 2 = U ^ 2 + T * S) : False := by
  have hTS_same : T % 2 = S % 2 := by
    have h1 : T ^ 2 % 2 = S ^ 2 % 2 := by
      have h2 : 2 * R * U = 2 * (R * U) := by ring
      rw [heq1, h2]; omega
    rw [sq_mod_two, sq_mod_two] at h1
    exact h1
  have hS_lt_T : S < T := by nlinarith
  have hU_lt_R : U < R := by nlinarith
  set α := (T + S) / 2
  set β := (T - S) / 2
  have hα_pos : 0 < α := by omega
  have hβ_pos : 0 < β := by omega
  have hαβ_cop : Nat.Coprime α β := coprime_half_sum_diff hTS hTS_same hS_lt_T
  have h1 : 2 * α = T + S := by omega
  have h2 : 2 * β = T - S := by omega
  have hS_sq : R ^ 2 + β ^ 2 = α ^ 2 + U ^ 2 := by
    zify [hS_lt_T.le] at h1 h2 heq2 ⊢
    nlinarith
  have hS_mul : R * U = 2 * α * β := by
    zify [hS_lt_T.le] at h1 h2 heq1 ⊢
    nlinarith
  exact no_system_S hR hU hα_pos hβ_pos hU_lt_R hRU hαβ_cop hS_sq hS_mul

private lemma no_sq_eq_two_mul_sq : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

private lemma no_four_odd_coprime_squares_ap {w1 x1 y1 z1 d1 : ℕ} (hd1 : 0 < d1)
    (hw1_pos : 0 < w1) (hwx_cop : Nat.Coprime w1 x1)
    (hw1_odd : w1 % 2 = 1) (hx1_odd : x1 % 2 = 1) (hy1_odd : y1 % 2 = 1) (hz1_odd : z1 % 2 = 1)
    (hx1_eq : x1 ^ 2 = w1 ^ 2 + d1) (hy1_eq : y1 ^ 2 = x1 ^ 2 + d1)
    (hz1_eq : z1 ^ 2 = y1 ^ 2 + d1) : False := by
  have hw1_lt_y1 : w1 < y1 := by nlinarith
  have hx1_lt_z1 : x1 < z1 := by nlinarith
  have hwy_cop : Nat.Coprime w1 y1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw : p ∣ w1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpy : p ∣ y1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : y1 ^ 2 - w1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpy (by norm_num)) (dvd_pow hpw (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpx2 : p ∣ x1 ^ 2 := by
      rw [hx1_eq]
      exact dvd_add (dvd_pow hpw (by norm_num)) hpd1
    have hpx : p ∣ x1 := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxz_cop : Nat.Coprime x1 z1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : z1 ^ 2 - x1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpz (by norm_num)) (dvd_pow hpx (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpw2 : p ∣ w1 ^ 2 := by
      have hsub : x1 ^ 2 - d1 = w1 ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpx (by norm_num)) hpd1
    have hpw : p ∣ w1 := hp.dvd_of_dvd_pow hpw2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  set A0 := (y1 + w1) / 2
  set B0 := (y1 - w1) / 2
  set P0 := (z1 + x1) / 2
  set Q0 := (z1 - x1) / 2
  have hA0_pos : 0 < A0 := by omega
  have hB0_pos : 0 < B0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hQ0_pos : 0 < Q0 := by omega
  have hAB0_cop : Nat.Coprime A0 B0 := coprime_half_sum_diff hwy_cop.symm (by omega) hw1_lt_y1
  have hPQ0_cop : Nat.Coprime P0 Q0 := coprime_half_sum_diff hxz_cop.symm (by omega) hx1_lt_z1
  have hA0B0_eq : A0 * B0 = P0 * Q0 := by
    have h1 : 2 * A0 = y1 + w1 := by omega
    have h2 : 2 * B0 = y1 - w1 := by omega
    have h3 : 2 * P0 = z1 + x1 := by omega
    have h4 : 2 * Q0 = z1 - x1 := by omega
    zify [hw1_lt_y1.le, hx1_lt_z1.le] at h1 h2 h3 h4 hx1_eq hy1_eq hz1_eq ⊢
    have h4eq : 4 * ((A0 : ℤ) * (B0 : ℤ)) = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by
      calc 4 * ((A0 : ℤ) * (B0 : ℤ))
          = (2 * (A0 : ℤ)) * (2 * (B0 : ℤ)) := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) * ((y1 : ℤ) - (w1 : ℤ)) := by rw [h1, h2]
        _ = (y1 : ℤ) ^ 2 - (w1 : ℤ) ^ 2 := by ring
        _ = (z1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2 := by linarith only [hx1_eq, hy1_eq, hz1_eq]
        _ = ((z1 : ℤ) + (x1 : ℤ)) * ((z1 : ℤ) - (x1 : ℤ)) := by ring
        _ = (2 * (P0 : ℤ)) * (2 * (Q0 : ℤ)) := by rw [← h3, ← h4]
        _ = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by ring
    linarith only [h4eq]
  have hsq_rel : ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
    have h1 : 2 * (A0 : ℤ) = (y1 : ℤ) + (w1 : ℤ) := by omega
    have h2 : 2 * (B0 : ℤ) = (y1 : ℤ) - (w1 : ℤ) := by omega
    have h3 : 2 * (P0 : ℤ) = (z1 : ℤ) + (x1 : ℤ) := by omega
    have h4 : 2 * (Q0 : ℤ) = (z1 : ℤ) - (x1 : ℤ) := by omega
    have h5 : (y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2 = 2 * (x1 : ℤ) ^ 2 := by
      have : y1 ^ 2 + w1 ^ 2 = 2 * x1 ^ 2 := by omega
      exact_mod_cast this
    have h4eq : 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
      calc 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2)
          = (2 * (A0 : ℤ)) ^ 2 + (2 * (B0 : ℤ)) ^ 2 := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) ^ 2 + ((y1 : ℤ) - (w1 : ℤ)) ^ 2 := by rw [h1, h2]
        _ = 2 * ((y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2) := by ring
        _ = 4 * (x1 : ℤ) ^ 2 := by linarith only [h5]
        _ = (2 * (x1 : ℤ)) ^ 2 := by ring
        _ = (2 * (P0 : ℤ) - 2 * (Q0 : ℤ)) ^ 2 := by rw [h3, h4]; ring
        _ = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by ring
    linarith only [h4eq]
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hA0_eq, hB0_eq, hP0_eq, hQ0_eq, _, hru, hst, _⟩ :=
    coprime_mul_eq_mul_pos hA0_pos hB0_pos hP0_pos hQ0_pos hAB0_cop hPQ0_cop hA0B0_eq
  have hmaster : ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
      2 * (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by
    have hA0z : (A0 : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hA0_eq
    have hB0z : (B0 : ℤ) = (t : ℤ) * (u : ℤ) := by exact_mod_cast hB0_eq
    have hP0z : (P0 : ℤ) = (r : ℤ) * (t : ℤ) := by exact_mod_cast hP0_eq
    have hQ0z : (Q0 : ℤ) = (s : ℤ) * (u : ℤ) := by exact_mod_cast hQ0_eq
    rw [hA0z, hB0z, hP0z, hQ0z] at hsq_rel
    linear_combination -hsq_rel
  have hcop_ru_diff : IsCoprime ((r : ℤ) * (u : ℤ)) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
    have h1 : IsCoprime (r : ℤ) (u : ℤ) := by exact_mod_cast hru.isCoprime
    have hr_diff : IsCoprime (r : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (r : ℤ) (-(u : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (r : ℤ)
    have hu_diff : IsCoprime (u : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (u : ℤ) ((r : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(u : ℤ))
    exact hr_diff.mul_left hu_diff
  have hcop_ts_diff : IsCoprime ((t : ℤ) * (s : ℤ)) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    have h1 : IsCoprime (t : ℤ) (s : ℤ) := by exact_mod_cast hst.symm.isCoprime
    have ht_diff : IsCoprime (t : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (t : ℤ) (-(s : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (t : ℤ)
    have hs_diff : IsCoprime (s : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (s : ℤ) ((t : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(s : ℤ))
    exact ht_diff.mul_left hs_diff
  have hru_dvd : (r : ℤ) * (u : ℤ) ∣ (t : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
    have h1 : (r : ℤ) * (u : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (s : ℤ) * (t : ℤ), by linarith⟩
    exact hcop_ru_diff.dvd_of_dvd_mul_left h1
  have hts_dvd : (t : ℤ) * (s : ℤ) ∣ (r : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
    have h1 : (t : ℤ) * (s : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (r : ℤ) * (u : ℤ), by linarith⟩
    exact hcop_ts_diff.dvd_of_dvd_mul_right h1
  obtain ⟨k1, hk1⟩ := hru_dvd
  obtain ⟨k2, hk2⟩ := hts_dvd
  have hprod_k : k1 * k2 = 2 := by
    have hrstu : (0 : ℤ) < (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by positivity
    have h1 : (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) =
        2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by
      calc (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ))
          = ((t : ℤ) * (s : ℤ) * k2) * ((r : ℤ) * (u : ℤ) * k1) := by ring
        _ = ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by linarith
    exact mul_right_cancel₀ hrstu.ne' h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) ∨
      (k1 = -2 ∧ k2 = -1) ∨ (k1 = -1 ∧ k2 = -2) := by
    have hk1_dvd : k1 ∣ 2 := ⟨k2, hprod_k.symm⟩
    have hle : k1.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hk1_dvd)
    have hne0 : k1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod_k; omega
    have hcases : k1 = 1 ∨ k1 = 2 ∨ k1 = -1 ∨ k1 = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · right; left; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; right; right; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega⟩
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_R_S_T_U hr hs ht hu hru hst.symm (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U ht hu hr hs hst.symm hru (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hu ht hs hr hru.symm hst (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hs hr hu ht hst hru.symm (by zify; linarith) (by zify; linarith)

private lemma no_four_squares_ap {w x y z d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 = w ^ 2 + d) (hy : y ^ 2 = x ^ 2 + d) (hz : z ^ 2 = y ^ 2 + d) : False := by
  have hw_pos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    have hx_pos : 0 < x := by nlinarith
    exact no_sq_eq_two_mul_sq x y hx_pos (by linarith)
  set g := Nat.gcd w x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hw_pos
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_left w x
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_right w x
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hwx_eq : g ^ 2 * x1 ^ 2 = g ^ 2 * w1 ^ 2 + d := by
    calc g ^ 2 * x1 ^ 2 = (g * x1) ^ 2 := by ring
      _ = x ^ 2 := by rw [← hx1]
      _ = w ^ 2 + d := hx
      _ = (g * w1) ^ 2 + d := by rw [hw1]
      _ = g ^ 2 * w1 ^ 2 + d := by ring
  have hle : w1 ^ 2 ≤ x1 ^ 2 := by nlinarith
  have hd_dvd : g ^ 2 ∣ d := by
    refine ⟨x1 ^ 2 - w1 ^ 2, ?_⟩
    zify [hle] at hwx_eq ⊢
    linarith
  obtain ⟨d1, hd1⟩ := hd_dvd
  have hgy2 : g ^ 2 ∣ y ^ 2 := ⟨x1 ^ 2 + d1, by rw [hy, hx1, hd1]; ring⟩
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgy2
  obtain ⟨y1, hy1⟩ := hgy
  have hgz2 : g ^ 2 ∣ z ^ 2 := ⟨y1 ^ 2 + d1, by rw [hz, hy1, hd1]; ring⟩
  have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
  obtain ⟨z1, hz1⟩ := hgz
  have hd1_pos : 0 < d1 := by nlinarith
  have hx1_eq : x1 ^ 2 = w1 ^ 2 + d1 := by
    have : g ^ 2 * x1 ^ 2 = g ^ 2 * (w1 ^ 2 + d1) := by rw [hwx_eq, hd1]; ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hy1_eq : y1 ^ 2 = x1 ^ 2 + d1 := by
    have : g ^ 2 * y1 ^ 2 = g ^ 2 * (x1 ^ 2 + d1) := by
      calc g ^ 2 * y1 ^ 2 = (g * y1) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy1]
        _ = x ^ 2 + d := hy
        _ = (g * x1) ^ 2 + g ^ 2 * d1 := by rw [hx1, hd1]
        _ = g ^ 2 * (x1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hz1_eq : z1 ^ 2 = y1 ^ 2 + d1 := by
    have : g ^ 2 * z1 ^ 2 = g ^ 2 * (y1 ^ 2 + d1) := by
      calc g ^ 2 * z1 ^ 2 = (g * z1) ^ 2 := by ring
        _ = z ^ 2 := by rw [← hz1]
        _ = y ^ 2 + d := hz
        _ = (g * y1) ^ 2 + g ^ 2 * d1 := by rw [hy1, hd1]
        _ = g ^ 2 * (y1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hwx_cop : Nat.Coprime w1 x1 := by
    have hgcd : Nat.gcd (g * w1) (g * x1) = g := by rw [← hw1, ← hx1]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
  have hw1_pos : 0 < w1 := by
    by_contra h; have : w1 = 0 := by omega
    rw [this, mul_zero] at hw1; omega
  have hd1_even : d1 % 2 = 0 := by
    by_contra hdodd
    have hwx_odd : w1 % 2 = 1 ∨ x1 % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
      rw [hwx_cop.gcd_eq_one] at h2g; omega
    rcases hwx_odd with hw_odd | hx_odd
    · have hy_odd : y1 % 2 = 1 := by
        have h1 : y1 ^ 2 % 2 = 1 := by
          have : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hw_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hy_odd
      have h3 : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
      omega
    · have hz_odd : z1 % 2 = 1 := by
        have h1 : z1 ^ 2 % 2 = 1 := by
          have : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hx_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hx_odd
      have h2 := sq_mod_four_of_odd hz_odd
      have h3 : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
      omega
  have hw1_odd : w1 % 2 = 1 := by
    by_contra h
    have hw2 : w1 % 2 = 0 := by omega
    have hx2 : x1 % 2 = 0 := by
      have h1 : x1 ^ 2 % 2 = 0 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw2, hd1_even]
      rwa [sq_mod_two] at h1
    have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
    rw [hwx_cop.gcd_eq_one] at h2g; omega
  have hx1_odd : x1 % 2 = 1 := by
    have h1 : x1 ^ 2 % 2 = 1 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hy1_odd : y1 % 2 = 1 := by
    have h1 : y1 ^ 2 % 2 = 1 := by rw [hy1_eq, Nat.add_mod, sq_mod_two, hx1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hz1_odd : z1 % 2 = 1 := by
    have h1 : z1 ^ 2 % 2 = 1 := by rw [hz1_eq, Nat.add_mod, sq_mod_two, hy1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  exact no_four_odd_coprime_squares_ap hd1_pos hw1_pos hwx_cop
    hw1_odd hx1_odd hy1_odd hz1_odd hx1_eq hy1_eq hz1_eq


private theorem four_sq_equal (u v x y : ℤ)
    (h₁ : 2*v^2 = u^2+x^2) (h₂ : 2*x^2 = v^2+y^2) : u^2 = v^2 := by
  have up (a b c e : ℤ) (hab : a^2 < b^2)
      (h₁ : 2*b^2 = a^2+c^2) (h₂ : 2*c^2 = b^2+e^2) : False := by
    let d := (b^2 - a^2).toNat
    have hd : (d : ℤ) = b^2 - a^2 := Int.toNat_of_nonneg (by linarith)
    have hs (t : ℤ) : (t.natAbs : ℤ)^2 = t^2 := by rw [Int.natCast_natAbs, sq_abs]
    apply no_four_squares_ap (w := a.natAbs) (x := b.natAbs) (y := c.natAbs)
      (z := e.natAbs) (d := d)
    · have : 0 < (d : ℤ) := by omega
      exact_mod_cast this
    · exact_mod_cast (show (b.natAbs : ℤ)^2 = (a.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; ring)
    · exact_mod_cast (show (c.natAbs : ℤ)^2 = (b.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
    · exact_mod_cast (show (e.natAbs : ℤ)^2 = (c.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
  rcases lt_trichotomy (u^2) (v^2) with h | h | h
  · exact (up _ _ _ _ h h₁ h₂).elim
  · exact h
  · exact (up y x v u (by linarith) (by linarith) (by linarith)).elim

private theorem zero_of_sq_twice_sq (x y : ℤ) (h : x^2 = 2*y^2) : x^2 = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  have habs : (x.natAbs : ℤ)^2 = 2*(y.natAbs : ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact (no_sq_eq_two_mul_sq y.natAbs x.natAbs (Int.natAbs_pos.mpr hy) (by exact_mod_cast habs)).elim


set_option maxHeartbeats 3000000 in
/-- In a word of length eleven the frequencies of either symbol, multiplied by 27720,
are integers. Discard a word as soon as four of its frequencies are in progression. -/
theorem constant_on_two_value_block
    {a : ℕ → ℤ} (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    {n : ℕ} {A B : ℤ} (binary : ∀ i < 11, a (n+i) = A ∨ a (n+i) = B) :
    ∀ i < 11, a (n+i) = a n := by
  by_cases hab : A = B
  · subst B
    have ha : ∀ i < 11, a (n+i) = A := by simpa using binary
    exact fun i hi => (ha i hi).trans (by simpa using (ha 0 (by decide)).symm)
  let count (w : List Bool) (s k : ℕ) : ℤ :=
    ∑ j ∈ Finset.range k, if w.getD (s+j) false then (1 : ℤ) else 0
  let weight (k : ℕ) : ℤ := ((27720/k : ℕ) : ℤ)
  let scores (w : List Bool) : List ℤ :=
    ((List.range w.length).flatMap fun s =>
      (List.range (w.length-s)).map fun j => weight (j+1) * count w s (j+1)).eraseDups
  let progression (xs : List ℤ) : Bool :=
    xs.any fun p => xs.any fun q =>
      decide (p < q) && xs.contains (2*q-p) && xs.contains (3*q-2*p)
  let fits (w : List Bool) (t : ℕ) : Prop := ∀ i < w.length,
    a (t+i) = if w.getD i false then B else A
  have safe (w : List Bool) (t : ℕ) (hlen : w.length ≤ 11) (hw : fits w t) :
      progression (scores w) = false := by
    have cert (z : ℤ) (hz : z ∈ scores w) :
        ∃ m : ℤ, 27720 * m^2 = 27720 * A + z*(B-A) := by
      simp only [scores, List.mem_eraseDups, List.mem_flatMap, List.mem_range,
        List.mem_map] at hz
      obtain ⟨s, hs, j, hj, rfl⟩ := hz
      let k := j+1
      have hk : 1 ≤ k := by omega
      have hsk : s+k ≤ w.length := by dsimp [k]; omega
      have hk11 : k ≤ 11 := by omega
      obtain ⟨m, hm⟩ := sqwin (t+s) k hk hk11
      have weight_eq (l : ℕ) (hl : 1 ≤ l) (hb : l ≤ 11) : weight l * l = 27720 := by
        interval_cases l <;> norm_num [weight]
      have sum_eq : ∑ i ∈ Finset.range k, a (t+s+i) = k*A + count w s k*(B-A) := by
        calc
          _ = ∑ i ∈ Finset.range k, (A + (if w.getD (s+i) false then (1:ℤ) else 0)*(B-A)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Nat.add_assoc, hw (s+i) (by have := Finset.mem_range.mp hi; omega)]
            cases w.getD (s+i) false <;> simp
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, count]
      refine ⟨m, ?_⟩
      change 27720*m^2 = 27720*A + (weight k * count w s k)*(B-A)
      calc
        _ = weight k * ((k : ℤ)*m^2) := by rw [← mul_assoc, weight_eq k hk hk11]
        _ = _ := by rw [← hm, sum_eq, mul_add, ← mul_assoc, weight_eq k hk hk11]; ring
    by_contra! bad
    simp only [progression, Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.contains_iff_mem] at bad
    obtain ⟨p, hp, q, hq, ⟨hlt, hr⟩, hs⟩ := bad
    obtain ⟨u, hu⟩ := cert p hp
    obtain ⟨v, hv⟩ := cert q hq
    obtain ⟨x, hx⟩ := cert _ hr
    obtain ⟨y, hy⟩ := cert _ hs
    have huv := four_sq_equal u v x y (by nlinarith only [hu,hv,hx]) (by nlinarith only [hv,hx,hy])
    have zero : (q-p)*(B-A) = 0 := by nlinarith only [hu,hv,huv]
    rcases mul_eq_zero.mp zero with h | h <;> omega
  let step (ws : List (List Bool)) := ws.flatMap fun w =>
    [false :: w, true :: w].filter fun v => !(progression (scores v))
  let level (k : ℕ) : List (List Bool) := Nat.rec [[]] (fun _ ws => step ws) k
  have keep (w : List Bool) (t : ℕ) (hlen : w.length ≤ 11) (hfit : fits w t) :
      w ∈ level w.length := by
    induction w generalizing t with
    | nil => simp [level]
    | cons b w ih =>
      have tailFit : fits w (t+1) := by
        intro i hi
        simpa only [show t+1+i = t+(i+1) by omega, List.getD_cons_succ] using
          hfit (i+1) (by simp; omega)
      have tailMem := ih (t+1) (by simp at hlen; omega) tailFit
      change b :: w ∈ step (level w.length)
      apply List.mem_flatMap.mpr
      refine ⟨w, tailMem, List.mem_filter.mpr ⟨?_, ?_⟩⟩
      · cases b <;> simp
      · simp [safe (b :: w) t hlen hfit]
  have lastLevel : level 11 = [List.replicate 11 false, List.replicate 11 true] := by
    dsimp only [level, step, progression, scores, count, weight]
    decide
  let w := List.ofFn (n := 11) (fun i => decide (a (n+(i:ℕ)) = B))
  have length_w : w.length = 11 := by simp [w]
  have actual : fits w n := by
    intro i hi
    have hi' : i < 11 := length_w ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    dsimp only [w]
    rw [List.getElem_ofFn]
    rcases binary i hi' with h | h <;> simp [h, hab]
  have member := keep w n length_w.le actual
  rw [length_w, lastLevel] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  intro i hi
  have e₁ := actual i (length_w ▸ hi)
  have e₀ := actual 0 (by omega)
  rcases member with h | h <;>
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hi] at e₁ <;>
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by decide)] at e₀ <;>
    simpa only [Nat.add_zero] using e₁.trans e₀.symm


/-- For a prescribed period, a cubic window bound suffices at every height.
The four lengths D/(1+j*p), for 0 ≤ j ≤ 3, all leave one extra term after
whole periods. Multiplication by p*D makes the four square averages
equally spaced. -/
theorem constant_of_period_bound
    {p : ℕ} (hp : 0 < p) {a : ℕ → ℤ} (per : ∀ n, a (n+p) = a n)
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ (p+1)*(2*p+1)*(3*p+1) →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2) : ∀ n, a n = a 0 := by
  let D := (p+1)*(2*p+1)*(3*p+1)
  let ps (n : ℕ) := ∑ i ∈ Finset.range p, a (n+i)
  have ps_eq (n : ℕ) : ps n = ps 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have split := Finset.sum_range_succ' (fun i => a (n+i)) p
      rw [Finset.sum_range_succ] at split
      have rot : ps (n+1) + a n = ps n + a (n+p) := by
        have sh : ps (n+1) = ∑ i ∈ Finset.range p, a (n+(i+1)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg a (by omega)
        rw [sh]
        simpa only [ps, Nat.add_zero] using split.symm
      rw [per] at rot
      exact (add_right_cancel rot).trans ih
  have whole (n q : ℕ) : ∑ i ∈ Finset.range (q*p), a (n+i) = q * ps 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have rest : ∑ i ∈ Finset.range p, a (n+(q*p+i)) = ps 0 := by
        simpa only [ps, Nat.add_assoc] using ps_eq (n+q*p)
      rw [rest, Nat.cast_succ, add_mul, one_mul]
  have repeat_term (n q : ℕ) : a (n+q*p) = a n := by
    induction q with
    | zero => simp
    | succ q ih => simpa only [Nat.succ_mul, ← Nat.add_assoc, per] using ih
  have hpZ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hD : 0 < D := by dsimp [D]; positivity
  have H : (p:ℤ)*(D:ℤ) ≠ 0 := mul_ne_zero hpZ (by exact_mod_cast hD.ne')
  have each (n : ℕ) : (p:ℤ) * a n = ps 0 := by
    let E := (p:ℤ)*a n - ps 0
    have sample (d q : ℕ) (hd : 0 < d) (factor : (q*p+1)*d = D) :
        ∃ m : ℤ, (p:ℤ)*(D:ℤ)*m^2 = (D:ℤ)*ps 0 + (d:ℤ)*E := by
      have bound : q*p+1 ≤ D := factor ▸ Nat.le_mul_of_pos_right _ hd
      obtain ⟨m,hm⟩ := sqwin n (q*p+1) (by omega) bound
      rw [Finset.sum_range_succ, whole, repeat_term] at hm
      push_cast at hm
      have fac : (((q:ℤ)*p+1)*d) = (D:ℤ) := by exact_mod_cast factor
      refine ⟨m, ?_⟩
      calc
        _ = (d:ℤ)*p*((q*(p:ℤ)+1)*m^2) := by rw [← fac]; ring
        _ = _ := by rw [← hm, ← fac]; dsimp only [E]; ring
    obtain ⟨u,h₀⟩ := sample 1 (6*p^2+11*p+6) (by omega) (by dsimp [D]; ring)
    obtain ⟨v,h₁⟩ := sample (p+1) (6*p+5) (by omega) (by dsimp [D]; ring)
    obtain ⟨x,h₂⟩ := sample (2*p+1) (3*p+4) (by omega) (by dsimp [D]; ring)
    obtain ⟨y,h₃⟩ := sample (3*p+1) (2*p+3) (by omega) (by dsimp [D]; ring)
    push_cast at h₀ h₁ h₂ h₃
    have mid₁ : (p:ℤ)*D*(2*v^2-u^2-x^2) = 0 := by linear_combination 2*h₁-h₀-h₂
    have mid₂ : (p:ℤ)*D*(2*x^2-v^2-y^2) = 0 := by linear_combination 2*h₂-h₁-h₃
    have rel₁ := (mul_eq_zero.mp mid₁).resolve_left H
    have rel₂ := (mul_eq_zero.mp mid₂).resolve_left H
    have eq := four_sq_equal u v x y (by linarith) (by linarith)
    rw [eq] at h₀
    have pe : (p:ℤ)*E = 0 := by linear_combination h₀-h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp pe).resolve_left hpZ)
  intro n
  exact mul_left_cancel₀ hpZ ((each n).trans (each 0).symm)


private theorem flat_global {a : ℕ → ℤ}
    (localFlat : ∀ (n : ℕ) (x y : ℤ), (∀ i < 11, a (n+i) = x ∨ a (n+i) = y) →
      ∀ i < 11, a (n+i) = a n)
    {t : ℕ} {x y : ℤ} (start : ∀ i < 11, a (t+i) = x ∨ a (t+i) = y) :
    ∀ n, a n = a 0 := by
  let flat (n : ℕ) := ∀ i < 11, a (n+i) = a t
  have shift (n : ℕ) : flat n ↔ flat (n+1) := by
    constructor
    · intro hn
      have h := localFlat (n+1) (a t) (a (n+11)) (by
        intro i hi
        by_cases h : i < 10
        · left
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hn (i+1) (by omega)
        · right
          congr 1
          omega)
      intro i hi
      exact (h i hi).trans (hn 1 (by decide))
    · intro hn
      have h := localFlat n (a n) (a t) (by
        intro i hi
        cases i with
        | zero => exact Or.inl (by simp)
        | succ j =>
          right
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hn j (by omega))
      have ht : a n = a t := (h 1 (by decide)).symm.trans (by simpa using hn 0 (by decide))
      exact fun i hi => (h i hi).trans ht
  have same (n : ℕ) : flat n ↔ flat 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (shift n).symm.trans ih
  have h₀ := (same t).mp (localFlat t x y start)
  intro n
  exact (by simpa using ((same n).mpr h₀ 0 (by decide)) : a n = a t).trans
    (by simpa using (h₀ 0 (by decide)).symm)

/-- A single eleven-term block taking at most two values propagates constancy
to every term when all averages up to length eleven are squares. -/
theorem constant_of_two_value_block {a : ℕ → ℤ}
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    {t : ℕ} {x y : ℤ} (block : ∀ i < 11, a (t+i) = x ∨ a (t+i) = y) :
    ∀ n, a n = a 0 :=
  flat_global (fun _ _ _ h => constant_on_two_value_block sqwin h) block

/-- A square root of the next term is bounded by the sum of the preceding three
positive terms. The difference of its square and the square from a four-term
window factors over the integers. -/
private theorem next_bound {a : ℕ → ℤ}
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    (positive : ∀ n, 0 < a n) (n : ℕ) :
    a (n+3) ≤ (a n + a (n+1) + a (n+2))^2 := by
  obtain ⟨x,hx⟩ := sqwin (n+3) 1 (by decide) (by decide)
  obtain ⟨m,hm⟩ := sqwin n 4 (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
    Nat.cast_ofNat, Nat.cast_one, one_mul] at hx hm
  let u := |x|
  let v := |2*m|
  let S := a n + a (n+1) + a (n+2)
  have hu : u^2 = a (n+3) := by simpa [u] using hx.symm
  have hv : v^2 = S + u^2 := by rw [hu]; dsimp [v,S]; rw [sq_abs]; nlinarith only [hm]
  have hS : 0 < S := by dsimp [S]; linarith [positive n, positive (n+1), positive (n+2)]
  have hu₀ : 0 ≤ u := abs_nonneg _
  have hv₀ : 0 ≤ v := abs_nonneg _
  have huv : u < v := by nlinarith only [hS, hv, hu₀, hv₀, sq_nonneg (u-v)]
  have diff : 1 ≤ v-u := by omega
  have hs : u ≤ S := by nlinarith only [hv, hu₀, hv₀, mul_nonneg (by omega : 0 ≤ v-u-1) (add_nonneg hv₀ hu₀)]
  rw [← hu]
  exact pow_le_pow_left₀ hu₀ hs 2

/-- If the three-term sum returns below a fixed bound, every coordinate in a
fixed-length window starting there has a common bound. -/
private theorem window_bound {a : ℕ → ℤ} (positive : ∀ n, 0 < a n)
    (grow : ∀ n, a (n+3) ≤ (a n+a (n+1)+a (n+2))^2) (B : ℤ) (r : ℕ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ n, a n+a (n+1)+a (n+2) ≤ B →
      ∀ i < r+3, a (n+i) ≤ M := by
  induction r with
  | zero =>
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro n hn i hi
    have b := le_max_left B 0
    have h₀ := positive n
    have h₁ := positive (n+1)
    have h₂ := positive (n+2)
    interval_cases i <;> (try simp only [Nat.add_zero]) <;> omega
  | succ r ih =>
    obtain ⟨M,hM,hold⟩ := ih
    refine ⟨max M ((3*M)^2), hM.trans (le_max_left _ _), ?_⟩
    intro n hn i hi
    by_cases h : i < r+3
    · exact (hold n hn i h).trans (le_max_left _ _)
    have heq : i = r+3 := by omega
    subst i
    have small (j : ℕ) (hj : j < 3) : a (n+r+j) ≤ M := by
      simpa [Nat.add_assoc] using hold n hn (r+j) (by omega)
    have hs : a (n+r)+a (n+r+1)+a (n+r+2) ≤ 3*M := by
      simpa only [Nat.add_zero] using (show a (n+r+0)+a (n+r+1)+a (n+r+2) ≤ 3*M by
        linarith [small 0 (by decide), small 1 (by decide), small 2 (by decide)])
    have h₀ : 0 ≤ a (n+r)+a (n+r+1)+a (n+r+2) := by
      linarith [positive (n+r),positive (n+r+1),positive (n+r+2)]
    exact (by simpa [Nat.add_assoc] using
      (grow (n+r)).trans ((pow_le_pow_left₀ h₀ hs 2).trans (le_max_right _ _)))

/-- Return times with bounded three-term sums yield two equal length-K words,
spaced at least K apart. -/
private theorem repeated_window {a : ℕ → ℤ} {B : ℤ} {K : ℕ} (hK : 0 < K)
    (positive : ∀ n, 0 < a n) (M : ℤ)
    (bound : ∀ n, a n+a (n+1)+a (n+2) ≤ B → ∀ i < K, a (n+i) ≤ M)
    (returns : ∀ N, ∃ n ≥ N, a n+a (n+1)+a (n+2) ≤ B) :
    ∃ t p : ℕ, K ≤ p ∧ ∀ i < K, a (t+p+i) = a (t+i) := by
  classical
  choose next past small using returns
  let starts : ℕ → ℕ := Nat.rec (next 0) (fun _ s => next (s+K))
  have bounded (j : ℕ) : a (starts j)+a (starts j+1)+a (starts j+2) ≤ B := by
    cases j with
    | zero => exact small 0
    | succ j => exact small (starts j+K)
  have gap (j : ℕ) : starts j + K ≤ starts (j+1) := past _
  have inc : StrictMono starts := strictMono_nat_of_lt_succ (fun j => by have := gap j; omega)
  let word (j : ℕ) (i : Fin K) : Fin (M.toNat+1) :=
    ⟨(a (starts j+i)).toNat, by
      have hj := bound (starts j) (bounded j) i i.isLt
      omega⟩
  obtain ⟨j,l,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite word
  have pick (j l : ℕ) (hj : j < l) (h : word j = word l) :
      ∃ t p : ℕ, K ≤ p ∧ ∀ i < K, a (t+p+i) = a (t+i) := by
    have hgap := (gap j).trans (inc.monotone (show j+1 ≤ l by omega))
    refine ⟨starts j, starts l - starts j, by omega, ?_⟩
    intro i hi
    have hi' := congrArg Fin.val (congrFun h ⟨i,hi⟩)
    change (a (starts j+i)).toNat = (a (starts l+i)).toNat at hi'
    rw [show starts j + (starts l - starts j) = starts l by omega]
    have := positive (starts j+i)
    have := positive (starts l+i)
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact pick j l h heq
  · exact pick l j h heq.symm


/-- Equal length-K windows at t and t+p allow the intervening word to repeat.
Every cyclic window of length at most K agrees with an actual window. -/
private theorem cycle_agrees {a : ℕ → ℤ} {t p K : ℕ} (hp : 0 < p) (hK : K ≤ p)
    (same : ∀ i < K, a (t+p+i) = a (t+i)) (s i : ℕ) (hi : i < K) :
    a (t+(s+i)%p) = a (t+s%p+i) := by
  rw [← Nat.mod_add_mod s p i]
  have hr := Nat.mod_lt s hp
  by_cases h : s%p+i < p
  · rw [Nat.mod_eq_of_lt h, Nat.add_assoc]
  · let d := s%p+i-p
    have hd : d < K := by dsimp [d]; omega
    have hdp : d < p := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt hdp,
      show t+s%p+i = t+p+d by dsimp [d]; omega]
    exact (same d hd).symm

/-- The finite cyclic problem. Some uniform window bound forces a block of
eleven terms supported on two values. Only least periods beyond the explicit
fixed-period bound require attention. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) (hp : 0 < p) (w : Fin p → ℤ),
    (∀ d : ℕ, 0 < d → (∀ s : ℕ, w ⟨(s+d)%p, Nat.mod_lt _ hp⟩ =
      w ⟨s%p, Nat.mod_lt _ hp⟩) → p ≤ d) →
    K < (p+1)*(2*p+1)*(3*p+1) →
    (∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = k*m^2) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11,
      w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = x ∨ w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = y

/-- The escaping case. The sum of three successive terms eventually exceeds
each prescribed height. It suffices to force one eleven-term block on two values. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n+i) = k*m^2) →
    (∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n+a (n+1)+a (n+2)) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s+i) = x ∨ a (s+i) = y

theorem main : H1 → H2 → type_of% @OMA.S_mo_152689.main := by
  rintro ⟨P,hP⟩ ⟨E,hE⟩
  let K := max 11 (max P E)
  have h11 : 11 ≤ K := le_max_left _ _
  have hP' : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by omega, ?_⟩
  intro a sqwin
  have short (s k : ℕ) (h : 1 ≤ k) (hk : k ≤ 11) := sqwin s k h (hk.trans h11)
  have sq₁ (n : ℕ) : ∃ m : ℤ, a n = m^2 := by
    simpa using short n 1 (by decide) (by decide)
  have pos : ∀ n, 0 ≤ a n := by
    intro n
    obtain ⟨m,hm⟩ := sq₁ n
    exact hm ▸ sq_nonneg m
  by_cases vanishes : ∃ n, a n = 0
  · obtain ⟨t,ht⟩ := vanishes
    have allZero (i : ℕ) : a (t+i) = 0 := by
      induction i with
      | zero => simpa using ht
      | succ i ih =>
        obtain ⟨x,hx⟩ := sq₁ (t+i+1)
        obtain ⟨y,hy⟩ := short (t+i) 2 (by decide) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
          Nat.cast_ofNat, ih] at hy
        exact (show a (t+i+1) = 0 by rw [hx]; exact zero_of_sq_twice_sq x y (hx.symm.trans hy))
    exact constant_of_two_value_block short (t := t) (x := 0) (y := 0) (fun i _ => Or.inl (allZero i))
  push Not at vanishes
  have positive (n : ℕ) : 0 < a n := lt_of_le_of_ne (pos n) (vanishes n).symm
  by_cases escape : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n+a (n+1)+a (n+2)
  · obtain ⟨s,x,y,block⟩ := hE a (fun n k h hk => sqwin n k h (hk.trans hE')) escape
    exact constant_of_two_value_block short block
  push Not at escape
  obtain ⟨B,returns⟩ := escape
  obtain ⟨M,_,bound⟩ := window_bound positive (next_bound short positive) B K
  obtain ⟨t,p,hp,agree⟩ := repeated_window (K := K) (by omega) positive M
    (fun n hn i hi => bound n hn i (by omega)) returns
  have hp' : 0 < p := by omega
  let b (s : ℕ) := a (t+s%p)
  have readTerm (s i : ℕ) (hi : i < K) : b (s+i) = a (t+s%p+i) :=
    cycle_agrees hp' hp agree s i hi
  have cycleSquares (s k : ℕ) (h : 1 ≤ k) (hk : k ≤ P) :
      ∃ m : ℤ, ∑ i ∈ Finset.range k, b (s+i) = k*m^2 := by
    obtain ⟨m,hm⟩ := sqwin (t+s%p) k h (hk.trans hP')
    refine ⟨m, ?_⟩
    rw [← hm]
    apply Finset.sum_congr rfl
    intro i hi
    exact readTerm s i ((Finset.mem_range.mp hi).trans_le (hk.trans hP'))
  have periods : ∃ q : ℕ, 0 < q ∧ Function.Periodic b q :=
    ⟨p, hp', fun s => by simp [b]⟩
  classical
  let q := Nat.find periods
  have spec : 0 < q ∧ Function.Periodic b q := Nat.find_spec periods
  obtain ⟨hq,per⟩ := spec
  have wrap (l : ℕ) : b (l%q) = b l := by
    have e := (per.nat_mul (l/q) (l%q)).symm
    simpa only [Nat.cast_id, Nat.mul_comm (l/q) q, Nat.mod_add_div] using e
  have hit : ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, b (s+i) = x ∨ b (s+i) = y := by
    by_cases large : P < (q+1)*(2*q+1)*(3*q+1)
    · let w (u : Fin q) := b u
      have least (d : ℕ) (hd : 0 < d) (h : ∀ s, w ⟨(s+d)%q, Nat.mod_lt _ hq⟩ =
          w ⟨s%q, Nat.mod_lt _ hq⟩) : q ≤ d := by
        apply Nat.find_min' periods
        exact ⟨hd, fun s => (wrap (s+d)).symm.trans ((h s).trans (wrap s))⟩
      obtain ⟨s,x,y,hit⟩ := hP q hq w least large (by
        intro s k hk h
        simpa only [w, wrap] using cycleSquares s k hk h)
      exact ⟨s,x,y, fun i hi => by simpa only [w, wrap] using hit i hi⟩
    · have hconst := constant_of_period_bound hq per
          (fun s k hk h => cycleSquares s k hk (h.trans (Nat.le_of_not_gt large)))
      exact ⟨0,b 0,b 0, fun i _ => Or.inl (hconst _)⟩
  obtain ⟨s,x,y,block⟩ := hit
  apply constant_of_two_value_block short (t := t+s%p) (x := x) (y := y)
  intro i hi
  simpa only [readTerm s i (hi.trans_le h11)] using block i hi

end OMA.R_mo_152689_R1
