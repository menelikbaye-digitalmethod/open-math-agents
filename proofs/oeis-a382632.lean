import OMAStatements.S_oeis_a382632
import Mathlib

namespace OMA.Proof_oeis_a382632

open OMA.S_oeis_a382632

private lemma two_mul_joint (j : ℕ) : 2 * joint j = j * (j + 1) := by
  unfold joint
  have hev : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
  exact Nat.mul_div_cancel' hev

private lemma eight_mul_joint_add_one (j : ℕ) :
    8 * joint j + 1 = (2 * j + 1) ^ 2 := by
  have h := two_mul_joint j
  nlinarith only [h]

private lemma canFold_two : ∃ n : ℕ, 0 < n ∧ canFold n 2 := by
  refine ⟨3, by omega, 0, 3, by omega, by omega, by decide, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩

private lemma canFold_three : ∃ n : ℕ, 0 < n ∧ canFold n 3 := by
  refine ⟨9, by omega, 6, 15, by omega, by omega, by decide, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨3, by omega, by decide⟩
  · exact ⟨6, by omega, by decide⟩
  · exact ⟨8, by omega, by decide⟩

/-- Factorization of `a * b = c * d` with `Nat.Coprime a b` and `Nat.Coprime c d`. -/
private lemma factor_mul_eq_mul {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (heq : a * b = c * d) :
    ∃ g1 g2 g3 g4 : ℕ,
      0 < g1 ∧ 0 < g2 ∧ 0 < g3 ∧ 0 < g4 ∧
      a = g1 * g2 ∧ b = g3 * g4 ∧ c = g1 * g3 ∧ d = g2 * g4 ∧
      Nat.Coprime g1 g2 ∧ Nat.Coprime g1 g3 ∧ Nat.Coprime g1 g4 ∧
      Nat.Coprime g2 g3 ∧ Nat.Coprime g2 g4 ∧ Nat.Coprime g3 g4 := by
  let g1 := Nat.gcd a c
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left c ha
  have hg1a : g1 ∣ a := Nat.gcd_dvd_left a c
  have hg1c : g1 ∣ c := Nat.gcd_dvd_right a c
  obtain ⟨g2, ha_eq⟩ := hg1a
  obtain ⟨g3, hc_eq⟩ := hg1c
  have hg2_pos : 0 < g2 := by nlinarith only [ha, ha_eq, hg1_pos]
  have hg3_pos : 0 < g3 := by nlinarith only [hc, hc_eq, hg1_pos]
  have hcop23 : Nat.Coprime g2 g3 := by
    have h := Nat.coprime_div_gcd_div_gcd hg1_pos (m := a) (n := c)
    have h2 : a / g1 = g2 := by rw [ha_eq, Nat.mul_div_cancel_left _ hg1_pos]
    have h3 : c / g1 = g3 := by rw [hc_eq, Nat.mul_div_cancel_left _ hg1_pos]
    rwa [h2, h3] at h
  have heq' : g2 * b = g3 * d := by
    have h1 : g1 * (g2 * b) = g1 * (g3 * d) := by
      calc g1 * (g2 * b) = (g1 * g2) * b := by ring
        _ = a * b := by rw [← ha_eq]
        _ = c * d := heq
        _ = (g1 * g3) * d := by rw [hc_eq]
        _ = g1 * (g3 * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg1_pos h1
  have hg2d : g2 ∣ d := hcop23.dvd_of_dvd_mul_left ⟨b, heq'.symm⟩
  obtain ⟨g4, hd_eq⟩ := hg2d
  have hg4_pos : 0 < g4 := by nlinarith only [hd, hd_eq, hg2_pos]
  have hb_eq : b = g3 * g4 := by
    have h1 : g2 * b = g2 * (g3 * g4) := by
      calc g2 * b = g3 * d := heq'
        _ = g3 * (g2 * g4) := by rw [hd_eq]
        _ = g2 * (g3 * g4) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos h1
  have hab' : Nat.Coprime (g1 * g2) (g3 * g4) := by rwa [← ha_eq, ← hb_eq]
  have hcd' : Nat.Coprime (g1 * g3) (g2 * g4) := by rwa [← hc_eq, ← hd_eq]
  refine ⟨g1, g2, g3, g4, hg1_pos, hg2_pos, hg3_pos, hg4_pos,
    ha_eq, hb_eq, hc_eq, hd_eq, ?_, ?_, ?_, hcop23, ?_, ?_⟩
  · exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcd').1).1
  · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hab').1).1
  · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hab').1).2
  · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hab').2).2
  · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcd').2).2

private lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hsub : p ∣ 3 * a ^ 2 := by
    have h : 4 * a ^ 2 + d ^ 2 = (a ^ 2 + d ^ 2) + 3 * a ^ 2 := by ring
    rw [h] at hp2
    exact (Nat.dvd_add_right hp1).mp hp2
  rcases hp.dvd_mul.mp hsub with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hm : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have h1 : a % 3 = 0 ∧ d % 3 = 0 := by
      have ha3 : a % 3 < 3 := Nat.mod_lt a (by omega)
      have hd3 : d % 3 < 3 := Nat.mod_lt d (by omega)
      have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
        simp [sq, Nat.add_mod, Nat.mul_mod]
      rw [hsq] at hm
      interval_cases ha' : a % 3 <;> interval_cases hd' : d % 3 <;> simp_all
    have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h1.1
    have h3d : 3 ∣ d := Nat.dvd_of_mod_eq_zero h1.2
    exact hp.not_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd h3a h3d)
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right (dvd_pow hpa two_ne_zero)).mp hp1
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    exact hp.not_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)

private lemma eq_of_coprime_sq_mul {b c x y : ℕ}
    (hbc : Nat.Coprime b c) (hxy : Nat.Coprime x y)
    (heq : b ^ 2 * x = c ^ 2 * y) : x = c ^ 2 ∧ y = b ^ 2 := by
  have h1 : c ^ 2 ∣ x := (hbc.pow 2 2).symm.dvd_of_dvd_mul_left ⟨y, by linarith only [heq]⟩
  have h2 : x ∣ c ^ 2 := hxy.dvd_of_dvd_mul_right ⟨b ^ 2, by linarith only [heq]⟩
  have hx : x = c ^ 2 := Nat.dvd_antisymm h2 h1
  have hy : y = b ^ 2 := by
    by_cases hc : c = 0
    · subst hc
      simp at hbc
      subst hbc
      simp at hx
      subst hx
      simp at hxy
      omega
    · have hc2 : 0 < c ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hc)
      rw [hx] at heq
      exact (Nat.eq_of_mul_eq_mul_left hc2 (by linarith only [heq])).symm
  exact ⟨hx, hy⟩

/-- Step from two primitive Pythagorean triples sharing an odd leg `x` and having legs `y` and `2y`. -/
private lemma descent_from_double_pythagorean {x y b c : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : Nat.Coprime x y) (hx_odd : x % 2 = 1)
    (h1 : x ^ 2 + y ^ 2 = b ^ 2) (h2 : x ^ 2 + (2 * y) ^ 2 = c ^ 2) :
    ∃ M N m n : ℕ, 0 < M ∧ 0 < N ∧ 0 < m ∧ 0 < n ∧
      Nat.Coprime M N ∧ Nat.Coprime m n ∧
      M * N = y ∧ M * N = 2 * m * n ∧
      (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  have hb_pos : 0 < (b : ℤ) := by
    have : 0 < b := by nlinarith only [hx, h1]
    omega
  have hc_pos : 0 < (c : ℤ) := by
    have : 0 < c := by nlinarith only [hx, h2]
    omega
  have hpt1 : PythagoreanTriple (x : ℤ) (y : ℤ) (b : ℤ) := by
    delta PythagoreanTriple
    have h1z : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (b : ℤ) ^ 2 := by exact_mod_cast h1
    linarith only [h1z]
  have hgcd1 : Int.gcd (x : ℤ) (y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hxy.gcd_eq_one
  have hx_mod : (x : ℤ) % 2 = 1 := by omega
  obtain ⟨m', n', hm1, hm2, _, hm4, _, hm6⟩ := hpt1.coprime_classification' hgcd1 hx_mod hb_pos
  have hpt2 : PythagoreanTriple (x : ℤ) (2 * (y : ℤ)) (c : ℤ) := by
    delta PythagoreanTriple
    have h2z : (x : ℤ) ^ 2 + (2 * (y : ℤ)) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h2
    linarith only [h2z]
  have hxy2 : Nat.Coprime x (2 * y) := by
    refine Nat.Coprime.mul_right ?_ hxy
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hx_odd)
  have hgcd2 : Int.gcd (x : ℤ) (2 * (y : ℤ)) = 1 := by
    have hcast : (2 : ℤ) * (y : ℤ) = ((2 * y : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.gcd_natCast_natCast]
    exact hxy2.gcd_eq_one
  obtain ⟨M', N', hM1, hM2, _, hM4, _, hM6⟩ := hpt2.coprime_classification' hgcd2 hx_mod hc_pos
  have hy_z : (0 : ℤ) < (y : ℤ) := by omega
  have hm'_pos : 0 < m' := by
    rcases eq_or_lt_of_le hm6 with rfl | hlt
    · exfalso; linarith only [hy_z, hm2]
    · exact hlt
  have hn'_pos : 0 < n' := by nlinarith only [hy_z, hm2, hm'_pos]
  have hM'_pos : 0 < M' := by
    rcases eq_or_lt_of_le hM6 with rfl | hlt
    · exfalso; linarith only [hy_z, hM2]
    · exact hlt
  have hN'_pos : 0 < N' := by nlinarith only [hy_z, hM2, hM'_pos]
  lift m' to ℕ using le_of_lt hm'_pos
  lift n' to ℕ using le_of_lt hn'_pos
  lift M' to ℕ using le_of_lt hM'_pos
  lift N' to ℕ using le_of_lt hN'_pos
  refine ⟨M', N', m', n', by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.coprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hM4)
  · exact Nat.coprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hm4)
  · have : (M' : ℤ) * (N' : ℤ) = (y : ℤ) := by linarith only [hM2]
    exact_mod_cast this
  · have : (M' : ℤ) * (N' : ℤ) = 2 * (m' : ℤ) * (n' : ℤ) := by linarith only [hM2, hm2]
    exact_mod_cast this
  · linarith only [hM1, hm1]

private lemma pq_uv_step_even {p' q u v : ℕ}
    (hp' : 0 < p') (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hq_odd : q % 2 = 1) (hp'q : Nat.Coprime p' q) (huv : Nat.Coprime u v)
    (hmul : p' * q = u * v)
    (hdiff : (2 * (p' : ℤ)) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2) :
    ∃ M N m n : ℕ, 0 < M ∧ 0 < N ∧ 0 < m ∧ 0 < n ∧
      Nat.Coprime M N ∧ Nat.Coprime m n ∧
      M * N < 2 * p' * q ∧ M * N = 2 * m * n ∧
      (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hp'_eq, hq_eq, hu_eq, hv_eq,
    _, _, had, hbc, _, _⟩ :=
    factor_mul_eq_mul hp' hq hu hv hp'q huv hmul
  have hrel : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
    have hrel_z : ((b ^ 2 * (4 * a ^ 2 + d ^ 2) : ℕ) : ℤ) =
        ((c ^ 2 * (a ^ 2 + d ^ 2) : ℕ) : ℤ) := by
      rw [hp'_eq, hq_eq, hu_eq, hv_eq] at hdiff
      push_cast at hdiff ⊢
      linarith only [hdiff]
    exact_mod_cast hrel_z
  have hcop_sq : Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) :=
    coprime_sq_add_four_sq had
  have ⟨h4, h1⟩ := eq_of_coprime_sq_mul hbc hcop_sq.symm hrel
  have hd_odd : d % 2 = 1 := by
    have hcd_odd : (c * d) % 2 = 1 := hq_eq ▸ hq_odd
    rw [Nat.mul_mod] at hcd_odd
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp_all
  have hpyth1 : d ^ 2 + a ^ 2 = b ^ 2 := by linarith only [h1]
  have hpyth2 : d ^ 2 + (2 * a) ^ 2 = c ^ 2 := by linarith only [h4]
  obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hMN_a, hMN_2mn, hsq_eq⟩ :=
    descent_from_double_pythagorean hd ha had.symm hd_odd hpyth1 hpyth2
  have hlt : M * N < 2 * p' * q := by
    rw [hMN_a, hp'_eq]
    have hbq : 1 ≤ b * q := Nat.mul_pos hb hq
    have hassoc : 2 * (a * b) * q = 2 * a * (b * q) := by ring
    nlinarith only [ha, hbq, hassoc]
  exact ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩

/-- Infinite descent: there are no positive coprime pairs `(p, q)` and `(u, v)` with
`p * q = 2 * u * v` and `p^2 - q^2 = u^2 - v^2`. -/
private lemma no_pq_uv :
    ∀ S : ℕ, ∀ p q u v : ℕ,
      p * q = S → 0 < p → 0 < q → 0 < u → 0 < v →
      Nat.Coprime p q → Nat.Coprime u v →
      p * q = 2 * u * v →
      (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 → False := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro p q u v hS hp hq hu hv hpq huv hmul hdiff
    have hpq_even : p % 2 = 0 ∨ q % 2 = 0 := by
      have h2 : 2 ∣ p * q := ⟨u * v, by linarith only [hmul]⟩
      rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> omega
    have hnot_both_even : ¬ (p % 2 = 0 ∧ q % 2 = 0) := by
      rintro ⟨hpe, hqe⟩
      have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpe) (Nat.dvd_of_mod_eq_zero hqe)
      rw [hpq.gcd_eq_one] at h2g
      omega
    rcases hpq_even with hpe | hqe
    · have hqo : q % 2 = 1 := by omega
      obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' := ⟨p / 2, by omega⟩
      have hp'_pos : 0 < p' := by omega
      have hp'q : Nat.Coprime p' q := (Nat.coprime_mul_iff_left.mp hpq).2
      have hmul' : p' * q = u * v := by linarith only [hmul]
      have hdiff' : (2 * (p' : ℤ)) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
        simpa using hdiff
      obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩ :=
        pq_uv_step_even hp'_pos hq hu hv hqo hp'q huv hmul' hdiff'
      exact ih (M * N) (hS ▸ hlt) M N m n rfl hM hN hm hn hMN_cop hmn_cop hMN_2mn hsq_eq
    · have hpo : p % 2 = 1 := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
      have hq'_pos : 0 < q' := by omega
      have hq'p : Nat.Coprime q' p := (Nat.coprime_mul_iff_right.mp hpq).2.symm
      have hmul' : q' * p = v * u := by linarith only [hmul]
      have hdiff' : (2 * (q' : ℤ)) ^ 2 - (p : ℤ) ^ 2 = (v : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
        have : (p : ℤ) ^ 2 - (2 * (q' : ℤ)) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
          simpa using hdiff
        linarith only [this]
      obtain ⟨M, N, m, n, hM, hN, hm, hn, hMN_cop, hmn_cop, hlt, hMN_2mn, hsq_eq⟩ :=
        pq_uv_step_even hq'_pos hp hv hu hpo hq'p huv.symm hmul' hdiff'
      have hlt' : M * N < S := by linarith only [hlt, hS]
      exact ih (M * N) hlt' M N m n rfl hM hN hm hn hMN_cop hmn_cop hMN_2mn hsq_eq

private lemma no_r_s_p_q {r s p q : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hrs : Nat.Coprime r s) (hpq : Nat.Coprime p q)
    (h1 : (r : ℤ) ^ 2 - (s : ℤ) ^ 2 = 2 * (p : ℤ) * (q : ℤ))
    (h2 : (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (r : ℤ) * (s : ℤ)) : False := by
  have hrs_lt : s < r := by
    have : (s : ℤ) ^ 2 < (r : ℤ) ^ 2 := by nlinarith only [h1, hp, hq]
    nlinarith only [this, hr, hs]
  have hparity : (r - s) % 2 = 0 := by
    have h2dvd : (2 : ℤ) ∣ (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := ⟨(p : ℤ) * (q : ℤ), by linarith only [h1]⟩
    have hsq : ((r : ℤ) ^ 2 - (s : ℤ) ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2 <;>
      rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2
    · omega
    · obtain ⟨r1, rfl⟩ : ∃ r1, r = 2 * r1 := ⟨r / 2, by omega⟩
      obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 + 1 := ⟨s / 2, by omega⟩
      have hcalc : ((2 * r1 : ℕ) : ℤ) ^ 2 - ((2 * s1 + 1 : ℕ) : ℤ) ^ 2 =
          2 * (2 * (r1 : ℤ) ^ 2 - 2 * (s1 : ℤ) ^ 2 - 2 * (s1 : ℤ) - 1) + 1 := by push_cast; ring
      rw [hcalc] at hsq; omega
    · obtain ⟨r1, rfl⟩ : ∃ r1, r = 2 * r1 + 1 := ⟨r / 2, by omega⟩
      obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
      have hcalc : ((2 * r1 + 1 : ℕ) : ℤ) ^ 2 - ((2 * s1 : ℕ) : ℤ) ^ 2 =
          2 * (2 * (r1 : ℤ) ^ 2 + 2 * (r1 : ℤ) - 2 * (s1 : ℤ) ^ 2) + 1 := by push_cast; ring
      rw [hcalc] at hsq; omega
    · omega
  let u := (r + s) / 2
  let v := (r - s) / 2
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hr_eq : r = u + v := by omega
  have hs_eq : s = u - v := by omega
  have huv_cop : Nat.Coprime u v := by
    refine Nat.coprime_of_dvd fun t ht htu htv => ?_
    have htr : t ∣ r := hr_eq ▸ dvd_add htu htv
    have hts : t ∣ s := hs_eq ▸ Nat.dvd_sub htu htv
    exact ht.not_dvd_one (hrs.gcd_eq_one ▸ Nat.dvd_gcd htr hts)
  have hr' : (r : ℤ) = (u : ℤ) + (v : ℤ) := by omega
  have hs' : (s : ℤ) = (u : ℤ) - (v : ℤ) := by omega
  have hmul : p * q = 2 * u * v := by
    have hz : (p : ℤ) * (q : ℤ) = 2 * (u : ℤ) * (v : ℤ) := by nlinarith only [h1, hr', hs']
    exact_mod_cast hz
  have hdiff : (p : ℤ) ^ 2 - (q : ℤ) ^ 2 = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
    nlinarith only [h2, hr', hs']
  exact no_pq_uv (p * q) p q u v rfl hp hq hu_pos hv_pos hpq huv_cop hmul hdiff

private lemma no_g_system {g1 g2 g3 g4 : ℕ}
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3) (hg4 : 0 < g4)
    (h14 : Nat.Coprime g1 g4) (h23 : Nat.Coprime g2 g3)
    (heq : ((g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2) * ((g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2) =
      2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ))
    (hpos1 : g4 < g1) (hpos2 : g2 < g3) : False := by
  let A : ℕ := g1 ^ 2 - g4 ^ 2
  let B : ℕ := g3 ^ 2 - g2 ^ 2
  have hle1 : g4 ^ 2 ≤ g1 ^ 2 := by nlinarith only [hpos1]
  have hle2 : g2 ^ 2 ≤ g3 ^ 2 := by nlinarith only [hpos2]
  have hA_z : (A : ℤ) = (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 := by
    dsimp [A]; rw [Nat.cast_sub hle1]; push_cast; rfl
  have hB_z : (B : ℤ) = (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 := by
    dsimp [B]; rw [Nat.cast_sub hle2]; push_cast; rfl
  have hAB : A * B = 2 * (g1 * g4) * (g2 * g3) := by
    have hz : ((A * B : ℕ) : ℤ) = ((2 * (g1 * g4) * (g2 * g3) : ℕ) : ℤ) := by
      push_cast; rw [hA_z, hB_z]; linarith only [heq]
    exact_mod_cast hz
  have hcopA : Nat.Coprime A (g1 * g4) := by
    refine Nat.coprime_of_dvd fun p hp hpA hp14 => ?_
    rcases hp.dvd_mul.mp hp14 with hp1 | hp4
    · have hp1sq : p ∣ g1 ^ 2 := dvd_pow hp1 two_ne_zero
      have hsum : g4 ^ 2 + A = g1 ^ 2 := Nat.add_sub_of_le hle1
      have hp4sq : p ∣ g4 ^ 2 := (Nat.dvd_add_left hpA).mp (hsum.symm ▸ hp1sq)
      exact hp.not_dvd_one (h14.gcd_eq_one ▸ Nat.dvd_gcd hp1 (hp.dvd_of_dvd_pow hp4sq))
    · have hp4sq : p ∣ g4 ^ 2 := dvd_pow hp4 two_ne_zero
      have hsum : g4 ^ 2 + A = g1 ^ 2 := Nat.add_sub_of_le hle1
      have hp1sq : p ∣ g1 ^ 2 := hsum ▸ dvd_add hp4sq hpA
      exact hp.not_dvd_one (h14.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hp1sq) hp4)
  have hcopB : Nat.Coprime B (g2 * g3) := by
    refine Nat.coprime_of_dvd fun p hp hpB hp23 => ?_
    rcases hp.dvd_mul.mp hp23 with hp2 | hp3
    · have hp2sq : p ∣ g2 ^ 2 := dvd_pow hp2 two_ne_zero
      have hsum : g2 ^ 2 + B = g3 ^ 2 := Nat.add_sub_of_le hle2
      have hp3sq : p ∣ g3 ^ 2 := hsum ▸ dvd_add hp2sq hpB
      exact hp.not_dvd_one (h23.gcd_eq_one ▸ Nat.dvd_gcd hp2 (hp.dvd_of_dvd_pow hp3sq))
    · have hp3sq : p ∣ g3 ^ 2 := dvd_pow hp3 two_ne_zero
      have hsum : g2 ^ 2 + B = g3 ^ 2 := Nat.add_sub_of_le hle2
      have hp2sq : p ∣ g2 ^ 2 := (Nat.dvd_add_left hpB).mp (hsum.symm ▸ hp3sq)
      exact hp.not_dvd_one (h23.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hp2sq) hp3)
  have hdivA : g2 * g3 ∣ A := hcopB.symm.dvd_of_dvd_mul_right ⟨2 * (g1 * g4), by linarith only [hAB]⟩
  have hdivB : g1 * g4 ∣ B := hcopA.symm.dvd_of_dvd_mul_left ⟨2 * (g2 * g3), by linarith only [hAB]⟩
  obtain ⟨k1, hk1⟩ := hdivA
  obtain ⟨k2, hk2⟩ := hdivB
  have hk_mul : k1 * k2 = 2 := by
    have hpos : 0 < (g1 * g4) * (g2 * g3) := by positivity
    have h1 : (g1 * g4) * (g2 * g3) * (k1 * k2) = (g1 * g4) * (g2 * g3) * 2 := by
      calc (g1 * g4) * (g2 * g3) * (k1 * k2)
          = (g2 * g3 * k1) * (g1 * g4 * k2) := by ring
        _ = A * B := by rw [← hk1, ← hk2]
        _ = (g1 * g4) * (g2 * g3) * 2 := by linarith only [hAB]
    exact Nat.eq_of_mul_eq_mul_left hpos h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) := by
    have hk1_le : k1 ≤ 2 := Nat.le_of_dvd (by omega) ⟨k2, hk_mul.symm⟩
    interval_cases k1 <;> omega
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_r_s_p_q hg1 hg4 hg3 hg2 h14 h23.symm
      (by rw [← hA_z, hk1]; push_cast; ring)
      (by rw [← hB_z, hk2]; push_cast; ring)
  · exact no_r_s_p_q hg3 hg2 hg1 hg4 h23.symm h14
      (by rw [← hB_z, hk2]; push_cast; ring)
      (by rw [← hA_z, hk1]; push_cast; ring)

private lemma no_primitive_four_squares_ap {w x y z D : ℕ}
    (hw : 0 < w) (hD : 0 < D) (hwx : x ^ 2 = w ^ 2 + D) (hxy : y ^ 2 = x ^ 2 + D)
    (hyz : z ^ 2 = y ^ 2 + D) (hgcd_one : Nat.gcd w (Nat.gcd x (Nat.gcd y z)) = 1) : False := by
  have h4D : D % 4 = 0 := by
    have hsq_mod4 : ∀ k : ℕ, k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
      intro k
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · left; obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩; ring_nf; omega
      · right; obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
        have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
        omega
    rcases hsq_mod4 w with h1 | h1 <;> rcases hsq_mod4 x with h2 | h2 <;>
      rcases hsq_mod4 y with h3 | h3 <;> omega
  have hsame_par : w % 2 = x % 2 ∧ x % 2 = y % 2 ∧ y % 2 = z % 2 := by
    have hmod2 : ∀ k : ℕ, k ^ 2 % 2 = k % 2 := by
      intro k; rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hw2 := hmod2 w; have hx2 := hmod2 x; have hy2 := hmod2 y; have hz2 := hmod2 z
    omega
  have hall_odd : w % 2 = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
    by_contra h
    have hwe : w % 2 = 0 := by omega
    have h2 : 2 ∣ Nat.gcd w (Nat.gcd x (Nat.gcd y z)) :=
      Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (by omega)))
    rw [hgcd_one] at h2
    omega
  have hcop_xy : Nat.Coprime x y := by
    refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
    have hpD : p ∣ D := (Nat.dvd_add_right (dvd_pow hpx two_ne_zero)).mp (hxy ▸ dvd_pow hpy two_ne_zero)
    have hpw : p ∣ w := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpD).mp (hwx ▸ dvd_pow hpx two_ne_zero))
    have hpz : p ∣ z := hp.dvd_of_dvd_pow (hyz ▸ dvd_add (dvd_pow hpy two_ne_zero) hpD)
    have hpg : p ∣ Nat.gcd w (Nat.gcd x (Nat.gcd y z)) :=
      Nat.dvd_gcd hpw (Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
    rw [hgcd_one] at hpg
    exact hp.not_dvd_one hpg
  have hcop_wy : Nat.Coprime w y := by
    refine Nat.coprime_of_dvd fun p hp hpw hpy => ?_
    have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpw; omega
    have h2x2 : p ∣ 2 * x ^ 2 := by
      have : 2 * x ^ 2 = w ^ 2 + y ^ 2 := by linarith only [hwx, hxy]
      rw [this]; exact dvd_add (dvd_pow hpw two_ne_zero) (dvd_pow hpy two_ne_zero)
    have hpx2 : p ∣ x ^ 2 := (hp.dvd_mul.mp h2x2).resolve_left fun h2 =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpx2) hpy)
  have hcop_xz : Nat.Coprime x z := by
    refine Nat.coprime_of_dvd fun p hp hpx hpz => ?_
    have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpx; omega
    have h2y2 : p ∣ 2 * y ^ 2 := by
      have : 2 * y ^ 2 = x ^ 2 + z ^ 2 := by linarith only [hxy, hyz]
      rw [this]; exact dvd_add (dvd_pow hpx two_ne_zero) (dvd_pow hpz two_ne_zero)
    have hpy2 : p ∣ y ^ 2 := (hp.dvd_mul.mp h2y2).resolve_left fun h2 =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpy2))
  have hwlt : w < x := by nlinarith only [hwx, hD]
  have hxlt : x < y := by nlinarith only [hxy, hD]
  have hylt : y < z := by nlinarith only [hyz, hD]
  let a := (y + w) / 2
  let b := (y - w) / 2
  let c := (z + x) / 2
  let d := (z - x) / 2
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hy_eq_ab : y = a + b := by omega
  have hw_eq_ab : w = a - b := by omega
  have hz_eq_cd : z = c + d := by omega
  have hx_eq_cd : x = c - d := by omega
  have hab_cop : Nat.Coprime a b := by
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    exact hp.not_dvd_one (hcop_wy.gcd_eq_one ▸
      Nat.dvd_gcd (hw_eq_ab ▸ Nat.dvd_sub hpa hpb) (hy_eq_ab ▸ dvd_add hpa hpb))
  have hcd_cop : Nat.Coprime c d := by
    refine Nat.coprime_of_dvd fun p hp hpc hpd => ?_
    exact hp.not_dvd_one (hcop_xz.gcd_eq_one ▸
      Nat.dvd_gcd (hx_eq_cd ▸ Nat.dvd_sub hpc hpd) (hz_eq_cd ▸ dvd_add hpc hpd))
  have hab_eq_cd : a * b = c * d := by
    have hz : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) = (4 : ℤ) * ((c : ℤ) * (d : ℤ)) := by
      have hyz' : (y : ℤ) = (a : ℤ) + (b : ℤ) := by omega
      have hwz' : (w : ℤ) = (a : ℤ) - (b : ℤ) := by omega
      have hzz' : (z : ℤ) = (c : ℤ) + (d : ℤ) := by omega
      have hxz' : (x : ℤ) = (c : ℤ) - (d : ℤ) := by omega
      have hwxz : (x : ℤ) ^ 2 = (w : ℤ) ^ 2 + (D : ℤ) := by exact_mod_cast hwx
      have hxyz : (y : ℤ) ^ 2 = (x : ℤ) ^ 2 + (D : ℤ) := by exact_mod_cast hxy
      have hyzz : (z : ℤ) ^ 2 = (y : ℤ) ^ 2 + (D : ℤ) := by exact_mod_cast hyz
      nlinarith only [hyz', hwz', hzz', hxz', hwxz, hxyz, hyzz]
    have : (a : ℤ) * (b : ℤ) = (c : ℤ) * (d : ℤ) := by linarith only [hz]
    exact_mod_cast this
  have hy2_eq : y ^ 2 = c ^ 2 + d ^ 2 := by
    have hz : (2 : ℤ) * ((y : ℤ) ^ 2) = (2 : ℤ) * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
      have hzz' : (z : ℤ) = (c : ℤ) + (d : ℤ) := by omega
      have hxz' : (x : ℤ) = (c : ℤ) - (d : ℤ) := by omega
      have hxyz : (y : ℤ) ^ 2 = (x : ℤ) ^ 2 + (D : ℤ) := by exact_mod_cast hxy
      have hyzz : (z : ℤ) ^ 2 = (y : ℤ) ^ 2 + (D : ℤ) := by exact_mod_cast hyz
      nlinarith only [hzz', hxz', hxyz, hyzz]
    have : (y : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by linarith only [hz]
    exact_mod_cast this
  obtain ⟨g1, g2, g3, g4, hg1, hg2, hg3, hg4, ha_eq, hb_eq, hc_eq, hd_eq,
    _, _, h14, h23, _, _⟩ :=
    factor_mul_eq_mul ha_pos hb_pos hc_pos hd_pos hab_cop hcd_cop hab_eq_cd
  have hprod : ((g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2) * ((g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2) =
      2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ) := by
    have h1 : (g1 * g2 + g3 * g4) ^ 2 = (g1 * g3) ^ 2 + (g2 * g4) ^ 2 := by
      rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq, ← hy_eq_ab, hy2_eq]
    have h1z : ((g1 : ℤ) * (g2 : ℤ) + (g3 : ℤ) * (g4 : ℤ)) ^ 2 =
        ((g1 : ℤ) * (g3 : ℤ)) ^ 2 + ((g2 : ℤ) * (g4 : ℤ)) ^ 2 := by exact_mod_cast h1
    linarith only [h1z]
  have hpos_rhs : (0 : ℤ) < 2 * (g1 : ℤ) * (g2 : ℤ) * (g3 : ℤ) * (g4 : ℤ) := by positivity
  rcases lt_trichotomy g4 g1 with h41 | rfl | h14_lt
  · have h23_lt : g2 < g3 := by
      have hpos1 : (0 : ℤ) < (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 := by nlinarith only [h41]
      have hpos2 : (0 : ℤ) < (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 := by nlinarith only [hpos1, hprod, hpos_rhs]
      nlinarith only [hpos2]
    exact no_g_system hg1 hg2 hg3 hg4 h14 h23 hprod h41 h23_lt
  · simp at hprod; omega
  · have h32_lt : g3 < g2 := by
      have hneg1 : (g1 : ℤ) ^ 2 - (g4 : ℤ) ^ 2 < 0 := by nlinarith only [h14_lt]
      have hneg2 : (g3 : ℤ) ^ 2 - (g2 : ℤ) ^ 2 < 0 := by nlinarith only [hneg1, hprod, hpos_rhs]
      nlinarith only [hneg2]
    have hprod' : ((g4 : ℤ) ^ 2 - (g1 : ℤ) ^ 2) * ((g2 : ℤ) ^ 2 - (g3 : ℤ) ^ 2) =
        2 * (g4 : ℤ) * (g3 : ℤ) * (g2 : ℤ) * (g1 : ℤ) := by linarith only [hprod]
    exact no_g_system hg4 hg3 hg2 hg1 h14.symm h23.symm hprod' h14_lt h32_lt

/-- Fermat–Euler theorem: no four distinct positive squares form an arithmetic progression. -/
private lemma no_four_squares_ap {W X Y Z D0 : ℕ}
    (hD0 : 0 < D0) (hWX : X ^ 2 = W ^ 2 + D0) (hXY : Y ^ 2 = X ^ 2 + D0)
    (hYZ : Z ^ 2 = Y ^ 2 + D0) (hW : 0 < W) : False := by
  let g := Nat.gcd W (Nat.gcd X (Nat.gcd Y Z))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hW
  have hgw : g ∣ W := Nat.gcd_dvd_left _ _
  have hgx : g ∣ X := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgy : g ∣ Y :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgz : g ∣ Z :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  obtain ⟨w, hw_eq⟩ := hgw
  obtain ⟨x, hx_eq⟩ := hgx
  obtain ⟨y, hy_eq⟩ := hgy
  obtain ⟨z, hz_eq⟩ := hgz
  have hw_pos : 0 < w := by nlinarith only [hW, hw_eq, hg_pos]
  have hg2_dvd : g ^ 2 ∣ D0 := by
    have hX2 : X ^ 2 = g ^ 2 * x ^ 2 := by rw [hx_eq]; ring
    have hW2 : W ^ 2 = g ^ 2 * w ^ 2 := by rw [hw_eq]; ring
    have hle : g ^ 2 * w ^ 2 ≤ g ^ 2 * x ^ 2 := by linarith only [hWX, hX2, hW2]
    refine ⟨x ^ 2 - w ^ 2, ?_⟩
    have hmul : g ^ 2 * (x ^ 2 - w ^ 2) = g ^ 2 * x ^ 2 - g ^ 2 * w ^ 2 :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  obtain ⟨D, hD_eq⟩ := hg2_dvd
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hD_pos : 0 < D := by nlinarith only [hD0, hD_eq, hg2_pos]
  have hwx : x ^ 2 = w ^ 2 + D := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * x ^ 2 = X ^ 2 := by rw [hx_eq]; ring
      _ = W ^ 2 + D0 := hWX
      _ = g ^ 2 * w ^ 2 + g ^ 2 * D := by rw [hw_eq, hD_eq]; ring
      _ = g ^ 2 * (w ^ 2 + D) := by ring
  have hxy : y ^ 2 = x ^ 2 + D := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * y ^ 2 = Y ^ 2 := by rw [hy_eq]; ring
      _ = X ^ 2 + D0 := hXY
      _ = g ^ 2 * x ^ 2 + g ^ 2 * D := by rw [hx_eq, hD_eq]; ring
      _ = g ^ 2 * (x ^ 2 + D) := by ring
  have hyz : z ^ 2 = y ^ 2 + D := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * z ^ 2 = Z ^ 2 := by rw [hz_eq]; ring
      _ = Y ^ 2 + D0 := hYZ
      _ = g ^ 2 * y ^ 2 + g ^ 2 * D := by rw [hy_eq, hD_eq]; ring
      _ = g ^ 2 * (y ^ 2 + D) := by ring
  have hgcd_one : Nat.gcd w (Nat.gcd x (Nat.gcd y z)) = 1 := by
    have h : g * Nat.gcd w (Nat.gcd x (Nat.gcd y z)) = g := by
      calc g * Nat.gcd w (Nat.gcd x (Nat.gcd y z))
          = Nat.gcd (g * w) (g * Nat.gcd x (Nat.gcd y z)) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd (g * w) (Nat.gcd (g * x) (g * Nat.gcd y z)) := by rw [← Nat.gcd_mul_left]
        _ = Nat.gcd (g * w) (Nat.gcd (g * x) (Nat.gcd (g * y) (g * z))) := by rw [← Nat.gcd_mul_left]
        _ = g := by rw [← hw_eq, ← hx_eq, ← hy_eq, ← hz_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h)
  exact no_primitive_four_squares_ap hw_pos hD_pos hwx hxy hyz hgcd_one

lemma main_proof : ∀ sides : ℕ, 2 ≤ sides →
    ((∃ n : ℕ, 0 < n ∧ canFold n sides) ↔ sides = 2 ∨ sides = 3) := by
  intro sides hsides
  constructor
  · rintro ⟨n, _, first, step, hstep, _, _, hjoints⟩
    by_contra hne
    have h4 : 4 ≤ sides := by omega
    obtain ⟨j0, _, hj0⟩ := hjoints 0 (by omega)
    obtain ⟨j1, _, hj1⟩ := hjoints 1 (by omega)
    obtain ⟨j2, _, hj2⟩ := hjoints 2 (by omega)
    obtain ⟨j3, _, hj3⟩ := hjoints 3 (by omega)
    have hW := eight_mul_joint_add_one j0
    have hX := eight_mul_joint_add_one j1
    have hY := eight_mul_joint_add_one j2
    have hZ := eight_mul_joint_add_one j3
    exact no_four_squares_ap (W := 2 * j0 + 1) (X := 2 * j1 + 1)
      (Y := 2 * j2 + 1) (Z := 2 * j3 + 1) (D0 := 8 * step) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · rintro (rfl | rfl)
    · exact canFold_two
    · exact canFold_three

end OMA.Proof_oeis_a382632

theorem OMA.solution : type_of% @OMA.S_oeis_a382632.main :=
  OMA.Proof_oeis_a382632.main_proof
