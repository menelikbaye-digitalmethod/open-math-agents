import OMAReductions.R_oeis_a192993_R1_H2_R1

-- Step oeis-a192993.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a192993.R1.H2.R1
-- Exclude three consecutive decimal cuts in a square concatenation.

namespace OMA.Proof_oeis_a192993_R1_H2_R1_H1

private def isQR13 (n : ℕ) : Bool :=
  let r := n % 13
  r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12

private def isQR29 (n : ℕ) : Bool :=
  let r := n % 29
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 ||
    r == 13 || r == 16 || r == 20 || r == 22 || r == 23 || r == 24 ||
    r == 25 || r == 28

private lemma isQR13_sq (z : ℕ) : isQR13 (z ^ 2) = true := by
  have hmod : (z ^ 2) % 13 = ((z % 13) ^ 2) % 13 := by
    rw [Nat.pow_mod]
  have hfin : ∀ r : Fin 13, isQR13 (r.val ^ 2) = true := by decide
  have hr := hfin ⟨z % 13, Nat.mod_lt z (by decide)⟩
  simpa only [isQR13, hmod] using hr

private lemma isQR29_sq (z : ℕ) : isQR29 (z ^ 2) = true := by
  have hmod : (z ^ 2) % 29 = ((z % 29) ^ 2) % 29 := by
    rw [Nat.pow_mod]
  have hfin : ∀ r : Fin 29, isQR29 (r.val ^ 2) = true := by decide
  have hr := hfin ⟨z % 29, Nat.mod_lt z (by decide)⟩
  simpa only [isQR29, hmod] using hr

private def badCandidate (L i j m : ℕ) : Bool :=
  let d := 2 ^ i * 3 ^ j * 5 ^ m
  let e := 2 ^ (L - i) * 3 ^ (2 - j) * 5 ^ (L - m)
  !(d < e && (e - d) % 2 == 0 &&
    (let x := (e - d) / 2
     let x2 := x * x
     let p10 := 10 ^ L
     x % 10 != 0 && 10 ^ (L - 1) ≤ x2 && x2 < p10 &&
     isQR13 (x2 + 69 * p10) && isQR29 (x2 + 69 * p10)))

private def allBadForL (L : ℕ) : Bool :=
  if L == 0 then true
  else
    (List.range (L + 1)).all fun i =>
      (List.range 3).all fun j =>
        (List.range (L + 1)).all fun m =>
          badCandidate L i j m

private lemma allBad_range : (List.range 14).all allBadForL = true := by
  decide

private lemma badCandidate_of_bounds {L i j m : ℕ}
    (hL1 : 1 ≤ L) (hL13 : L ≤ 13) (hi : i ≤ L) (hj : j ≤ 2) (hm : m ≤ L) :
    badCandidate L i j m = true := by
  have h1 : allBadForL L = true :=
    List.all_eq_true.mp allBad_range L (List.mem_range.mpr (by omega))
  have hL0 : (L == 0) = false := beq_false_of_ne (by omega)
  simp only [allBadForL, hL0, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp h3 m (List.mem_range.mpr (by omega))

private lemma badCandidate_false {L i j m d e x : ℕ}
    (hbad : badCandidate L i j m = true)
    (hd : d = 2 ^ i * 3 ^ j * 5 ^ m)
    (he : e = 2 ^ (L - i) * 3 ^ (2 - j) * 5 ^ (L - m))
    (hde : d < e) (heven : (e - d) % 2 = 0) (hx : (e - d) / 2 = x)
    (hx10 : x % 10 ≠ 0) (hlo : 10 ^ (L - 1) ≤ x * x) (hhi : x * x < 10 ^ L)
    (h13 : isQR13 (x * x + 69 * 10 ^ L) = true)
    (h29 : isQR29 (x * x + 69 * 10 ^ L) = true) : False := by
  unfold badCandidate at hbad
  dsimp only at hbad
  rw [← hd, ← he, hx] at hbad
  have h1 : decide (d < e) = true := decide_eq_true hde
  have h2 : ((e - d) % 2 == 0) = true := beq_iff_eq.mpr heven
  have h3 : (x % 10 != 0) = true := bne_iff_ne.mpr hx10
  have h4 : decide (10 ^ (L - 1) ≤ x * x) = true := decide_eq_true hlo
  have h5 : decide (x * x < 10 ^ L) = true := decide_eq_true hhi
  rw [h1, h2, h3, h4, h5, h13, h29] at hbad
  exact Bool.noConfusion hbad

private lemma digits_len_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ (Nat.digits 10 n).length ∧
      10 ^ ((Nat.digits 10 n).length - 1) ≤ n ∧
      n < 10 ^ (Nat.digits 10 n).length := by
  have hlen : (Nat.digits 10 n).length = Nat.log 10 n + 1 :=
    Nat.length_digits 10 n (by decide) hn.ne'
  rw [hlen]
  refine ⟨by omega, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 10 hn.ne'
  · exact Nat.lt_pow_succ_log_self (by decide) n

private lemma prefix_step {a b x y L : ℕ}
    (hx : x < 10 ^ L) (hy1 : 10 ^ L ≤ y) (hy2 : y < 10 ^ (L + 1))
    (hN : a ^ 2 * 10 ^ L + x = b ^ 2 * 10 ^ (L + 1) + y) :
    10 * b ^ 2 + 1 ≤ a ^ 2 ∧ a ^ 2 ≤ 10 * b ^ 2 + 9 := by
  have hp : 0 < 10 ^ L := by positivity
  have h10 : 10 ^ (L + 1) = 10 * 10 ^ L := by ring
  rw [h10] at hy2 hN
  constructor
  · have hlt : (10 * b ^ 2) * 10 ^ L < a ^ 2 * 10 ^ L := by nlinarith
    have hlt' : 10 * b ^ 2 < a ^ 2 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · have hlt : a ^ 2 * 10 ^ L < (10 * b ^ 2 + 10) * 10 ^ L := by nlinarith
    have hlt' : a ^ 2 < 10 * b ^ 2 + 10 := Nat.lt_of_mul_lt_mul_right hlt
    omega

private lemma prefix_unique {a b c : ℕ} (hc : 0 < c)
    (hab1 : 10 * b ^ 2 + 1 ≤ a ^ 2) (hab2 : a ^ 2 ≤ 10 * b ^ 2 + 9)
    (hbc1 : 10 * c ^ 2 + 1 ≤ b ^ 2) (hbc2 : b ^ 2 ≤ 10 * c ^ 2 + 9) :
    a = 13 ∧ b = 4 ∧ c = 1 := by
  have ha_lo : 100 * c ^ 2 + 11 ≤ a ^ 2 := by nlinarith
  have ha_hi : a ^ 2 ≤ 100 * c ^ 2 + 99 := by nlinarith
  have hca : 10 * c + 1 ≤ a := by nlinarith
  have hc4 : c ≤ 4 := by nlinarith
  interval_cases c
  · have hb4 : b = 4 := by nlinarith
    subst hb4
    have ha13 : a = 13 := by nlinarith
    exact ⟨ha13, rfl, rfl⟩
  · have hb7 : b = 7 := by nlinarith
    subst hb7
    have : a ≤ 22 ∨ 23 ≤ a := by omega
    rcases this with h | h <;> nlinarith
  · have : b ≤ 9 ∨ 10 ≤ b := by omega
    rcases this with h | h <;> nlinarith
  · have hb13 : b = 13 := by nlinarith
    subst hb13
    have : a ≤ 41 ∨ 42 ≤ a := by omega
    rcases this with h | h <;> nlinarith

private lemma length_le_13 {x z L : ℕ}
    (hz : z ^ 2 < 10 ^ (L + 2))
    (hbound : ∀ k : ℕ, 2 * k + 2 ≤ L →
      if 5 ∣ x then 2 ^ (2 * k + 1) * 5 ^ (k + 1) ≤ 2 * z else 5 ^ (2 * k + 2) ≤ 2 * z) :
    L ≤ 13 := by
  by_contra hnot
  have hgt : 14 ≤ L := by omega
  set k := (L - 2) / 2
  have hk6 : 6 ≤ k := by omega
  have h2k : 2 * k + 2 ≤ L := by omega
  have hLle : L + 2 ≤ 2 * k + 5 := by omega
  have h4z : 4 * z ^ 2 < 400000 * 100 ^ k := by
    have hpow : 10 ^ (L + 2) ≤ 10 ^ (2 * k + 5) :=
      Nat.pow_le_pow_right (by decide) hLle
    have heq : 4 * 10 ^ (2 * k + 5) = 400000 * 100 ^ k := by
      have : 10 ^ (2 * k + 5) = 100000 * (10 ^ 2) ^ k := by
        rw [pow_add, pow_mul]; ring
      rw [this]; norm_num; ring
    omega
  have h4k : 4096 ≤ 4 ^ k := by
    calc 4096 = 4 ^ 6 := by decide
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk6
  have hspec := hbound k h2k
  split_ifs at hspec with h5
  · have hsq : (2 ^ (2 * k + 1) * 5 ^ (k + 1)) ^ 2 ≤ (2 * z) ^ 2 :=
      Nat.pow_le_pow_left hspec 2
    have hLHS : (2 ^ (2 * k + 1) * 5 ^ (k + 1)) ^ 2 = 100 * 4 ^ k * 100 ^ k := by
      have h1 : (2 ^ (2 * k + 1)) ^ 2 = 4 * 16 ^ k := by
        rw [← pow_mul, show (2 * k + 1) * 2 = 2 + 4 * k by ring, pow_add, pow_mul]
        norm_num
      have h2 : (5 ^ (k + 1)) ^ 2 = 25 * 25 ^ k := by
        rw [← pow_mul, show (k + 1) * 2 = 2 + 2 * k by ring, pow_add, pow_mul]
        norm_num
      rw [mul_pow, h1, h2]
      calc 4 * 16 ^ k * (25 * 25 ^ k)
          = 100 * (16 * 25) ^ k := by rw [mul_pow]; ring
        _ = 100 * (4 * 100) ^ k := by norm_num
        _ = 100 * 4 ^ k * 100 ^ k := by rw [mul_pow]; ring
    have hRHS : (2 * z) ^ 2 = 4 * z ^ 2 := by ring
    have hbig : 409600 * 100 ^ k ≤ 100 * 4 ^ k * 100 ^ k := by
      have : 100 * 4096 ≤ 100 * 4 ^ k := Nat.mul_le_mul_left 100 h4k
      exact Nat.mul_le_mul_right (100 ^ k) this
    have hp100 : 1 ≤ 100 ^ k := Nat.one_le_pow k 100 (by decide)
    omega
  · have hsq : (5 ^ (2 * k + 2)) ^ 2 ≤ (2 * z) ^ 2 :=
      Nat.pow_le_pow_left hspec 2
    have hLHS : (5 ^ (2 * k + 2)) ^ 2 = 625 * 625 ^ k := by
      rw [← pow_mul, show (2 * k + 2) * 2 = 4 + 4 * k by ring, pow_add, pow_mul]
      norm_num
    have h400 : 400 ^ k ≤ 625 ^ k := Nat.pow_le_pow_left (by decide) k
    have h400eq : 400 ^ k = 4 ^ k * 100 ^ k := by
      rw [show (400 : ℕ) = 4 * 100 by decide, mul_pow]
    have hbig : 625 * (4096 * 100 ^ k) ≤ 625 * 625 ^ k := by
      apply Nat.mul_le_mul_left 625
      calc 4096 * 100 ^ k ≤ 4 ^ k * 100 ^ k := Nat.mul_le_mul_right (100 ^ k) h4k
        _ = 400 ^ k := h400eq.symm
        _ ≤ 625 ^ k := h400
    have hRHS : (2 * z) ^ 2 = 4 * z ^ 2 := by ring
    have hp100 : 1 ≤ 100 ^ k := Nat.one_le_pow k 100 (by decide)
    omega

private lemma dvd_two_three_five {a b c d : ℕ} (hd : d ∣ 2 ^ a * 3 ^ b * 5 ^ c) :
    ∃ i ≤ a, ∃ j ≤ b, ∃ m ≤ c, d = 2 ^ i * 3 ^ j * 5 ^ m := by
  obtain ⟨d12, d3, hd12, hd3, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd12
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd2
  obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd3
  exact ⟨i, hi, j, hj, m, hm, rfl⟩

end OMA.Proof_oeis_a192993_R1_H2_R1_H1

open OMA.Proof_oeis_a192993_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a192993_R1_H2_R1.H1 := by
  intro N x y z ⟨hx, a, ha, hNa⟩ ⟨hy, b, hb, hNb⟩ ⟨hz, c, hc, hNc⟩ hxy hyz hx10 hbound hLy hLz
  set L := (Nat.digits 10 (x ^ 2)).length
  have hx2pos : 0 < x ^ 2 := by positivity
  have hy2pos : 0 < y ^ 2 := by positivity
  have hz2pos : 0 < z ^ 2 := by positivity
  obtain ⟨hL1, hx_lo, hx_hi⟩ := digits_len_bounds hx2pos
  obtain ⟨_, hy_lo, hy_hi⟩ := digits_len_bounds hy2pos
  obtain ⟨_, hz_lo, hz_hi⟩ := digits_len_bounds hz2pos
  rw [hLy] at hy_lo hy_hi hNb
  rw [hLz] at hz_lo hz_hi hNc
  simp only [Nat.add_sub_cancel] at hy_lo
  have hNab : a ^ 2 * 10 ^ L + x ^ 2 = b ^ 2 * 10 ^ (L + 1) + y ^ 2 := hNa.trans hNb.symm
  have hNbc : b ^ 2 * 10 ^ (L + 1) + y ^ 2 = c ^ 2 * 10 ^ (L + 2) + z ^ 2 := hNb.trans hNc.symm
  obtain ⟨hab1, hab2⟩ := prefix_step hx_hi hy_lo hy_hi hNab
  have hz_lo' : 10 ^ (L + 1) ≤ z ^ 2 := by
    have : L + 2 - 1 = L + 1 := by omega
    rwa [this] at hz_lo
  obtain ⟨hbc1, hbc2⟩ := prefix_step hy_hi hz_lo' hz_hi hNbc
  obtain ⟨rfl, rfl, rfl⟩ := prefix_unique hc hab1 hab2 hbc1 hbc2
  have hL13 : L ≤ 13 := length_le_13 hz_hi hbound
  have hyx : x ^ 2 + 9 * 10 ^ L = y ^ 2 := by
    have h1 : 10 ^ (L + 1) = 10 * 10 ^ L := by ring
    rw [h1] at hNab
    omega
  have hzx : x ^ 2 + 69 * 10 ^ L = z ^ 2 := by
    have h1 : 10 ^ (L + 2) = 100 * 10 ^ L := by ring
    have hNac : 13 ^ 2 * 10 ^ L + x ^ 2 = 1 ^ 2 * 10 ^ (L + 2) + z ^ 2 := hNa.trans hNc.symm
    rw [h1] at hNac
    omega
  set d := y - x
  set e := y + x
  have hde : d * e = 2 ^ L * 3 ^ 2 * 5 ^ L := by
    have h1 : d * e + x ^ 2 = y ^ 2 := by
      have : (y - x) * (y + x) + x ^ 2 = y ^ 2 := by
        zify [hxy.le]
        ring
      exact this
    have h2 : d * e = 9 * 10 ^ L := by omega
    rw [h2, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    ring
  obtain ⟨i, hi, j, hj, m, hm, hd_eq⟩ := dvd_two_three_five ⟨e, hde.symm⟩
  have he_eq : e = 2 ^ (L - i) * 3 ^ (2 - j) * 5 ^ (L - m) := by
    have hd_pos : 0 < 2 ^ i * 3 ^ j * 5 ^ m := by positivity
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    have h2 : 2 ^ i * 2 ^ (L - i) = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hi]
    have h3 : 3 ^ j * 3 ^ (2 - j) = 3 ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hj]
    have h5 : 5 ^ m * 5 ^ (L - m) = 5 ^ L := by rw [← pow_add, Nat.add_sub_of_le hm]
    calc 2 ^ i * 3 ^ j * 5 ^ m * e
        = d * e := by rw [← hd_eq]
      _ = 2 ^ L * 3 ^ 2 * 5 ^ L := hde
      _ = (2 ^ i * 2 ^ (L - i)) * (3 ^ j * 3 ^ (2 - j)) * (5 ^ m * 5 ^ (L - m)) := by rw [h2, h3, h5]
      _ = 2 ^ i * 3 ^ j * 5 ^ m * (2 ^ (L - i) * 3 ^ (2 - j) * 5 ^ (L - m)) := by ring
  have hbad := badCandidate_of_bounds hL1 hL13 hi hj hm
  have hde_lt : d < e := by omega
  have hed_even : (e - d) % 2 = 0 := by omega
  have hx_eq : (e - d) / 2 = x := by omega
  have hx10' : x % 10 ≠ 0 := fun h => hx10 (Nat.dvd_of_mod_eq_zero h)
  have hqr13 : isQR13 (x * x + 69 * 10 ^ L) = true := by
    rw [show x * x + 69 * 10 ^ L = z ^ 2 by rw [← hzx]; ring]
    exact isQR13_sq z
  have hqr29 : isQR29 (x * x + 69 * 10 ^ L) = true := by
    rw [show x * x + 69 * 10 ^ L = z ^ 2 by rw [← hzx]; ring]
    exact isQR29_sq z
  have hx_lo' : 10 ^ (L - 1) ≤ x * x := by rw [← sq]; exact hx_lo
  have hx_hi' : x * x < 10 ^ L := by rw [← sq]; exact hx_hi
  exact badCandidate_false hbad hd_eq he_eq hde_lt hed_even hx_eq hx10' hx_lo' hx_hi' hqr13 hqr29
