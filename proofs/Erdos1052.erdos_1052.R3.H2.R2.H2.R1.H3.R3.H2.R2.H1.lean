import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2

/-
A unitary perfect number whose odd part has at most two distinct prime factors has at most three
distinct prime factors, so by the Subbarao-Warren classification it is 6, 60 or 90, and none of
these is divisible by 8.
-/

namespace OMA.S1052two

theorem three_sorted (a b c : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hab' : Nat.Coprime a b) (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have ha3 : a ≤ 3 := by
    by_contra hlt
    push_neg at hlt
    have h1 : 4 * (1 + a) ≤ 5 * a := by omega
    have h2 : 5 * (1 + b) ≤ 6 * b := by omega
    have h3 : 6 * (1 + c) ≤ 7 * c := by omega
    have key := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < a * b * c := by positivity
    have e1 : 4 * (1 + a) * (5 * (1 + b)) * (6 * (1 + c)) = 240 * (a * b * c) := by
      calc 4 * (1 + a) * (5 * (1 + b)) * (6 * (1 + c))
          = 120 * ((1 + a) * (1 + b) * (1 + c)) := by ring
        _ = 240 * (a * b * c) := by rw [h]; ring
    have e2 : 5 * a * (6 * b) * (7 * c) = 210 * (a * b * c) := by ring
    rw [e1, e2] at key
    linarith
  interval_cases a
  · -- a = 2
    have hb6 : b ≤ 6 := by
      by_contra hlt
      push_neg at hlt
      have h2 : 7 * (1 + b) ≤ 8 * b := by omega
      have h3 : 8 * (1 + c) ≤ 9 * c := by omega
      have key := Nat.mul_le_mul h2 h3
      have hpos : 0 < b * c := by positivity
      have e1 : 7 * (1 + b) * (8 * (1 + c)) * 3 = 224 * (b * c) := by
        calc 7 * (1 + b) * (8 * (1 + c)) * 3 = 56 * ((1 + 2) * (1 + b) * (1 + c)) := by ring
          _ = 224 * (b * c) := by rw [h]; ring
      have e2 : 8 * b * (9 * c) * 3 = 216 * (b * c) := by ring
      have key3 := Nat.mul_le_mul_right 3 key
      rw [e1, e2] at key3
      linarith
    interval_cases b
    · ring_nf at h
      omega
    · exact absurd hab' (by decide)
    · right
      ring_nf at h
      have hc : c = 9 := by omega
      subst hc
      norm_num
    · exact absurd hab' (by decide)
  · -- a = 3
    have hb4 : b ≤ 4 := by
      by_contra hlt
      push_neg at hlt
      have h2 : 5 * (1 + b) ≤ 6 * b := by omega
      have h3 : 6 * (1 + c) ≤ 7 * c := by omega
      have key := Nat.mul_le_mul h2 h3
      have hpos : 0 < b * c := by positivity
      have e1 : 5 * (1 + b) * (6 * (1 + c)) * 4 = 180 * (b * c) := by
        calc 5 * (1 + b) * (6 * (1 + c)) * 4 = 30 * ((1 + 3) * (1 + b) * (1 + c)) := by ring
          _ = 180 * (b * c) := by rw [h]; ring
      have e2 : 6 * b * (7 * c) * 4 = 168 * (b * c) := by ring
      have key4 := Nat.mul_le_mul_right 4 key
      rw [e1, e2] at key4
      linarith
    interval_cases b
    left
    ring_nf at h
    have hc : c = 5 := by omega
    subst hc
    norm_num

theorem ne_of_coprime {x y : ℕ} (hx : 2 ≤ x) (h : Nat.Coprime x y) : x ≠ y := by
  rintro rfl
  rw [Nat.coprime_self] at h
  omega

theorem three_any (x y z : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (h : (1 + x) * (1 + y) * (1 + z) = 2 * (x * y * z)) :
    x * y * z = 60 ∨ x * y * z = 90 := by
  have nxy := ne_of_coprime hx hxy
  have nxz := ne_of_coprime hx hxz
  have nyz := ne_of_coprime hy hyz
  rcases Nat.lt_or_gt_of_ne nxy with lxy | lxy <;>
    rcases Nat.lt_or_gt_of_ne nxz with lxz | lxz <;>
    rcases Nat.lt_or_gt_of_ne nyz with lyz | lyz
  · -- x < y < z
    exact three_sorted x y z hx lxy lyz hxy h
  · -- x < z < y
    have r := three_sorted x z y hx lxz lyz hxz (by
      calc (1 + x) * (1 + z) * (1 + y) = (1 + x) * (1 + y) * (1 + z) := by ring
        _ = 2 * (x * y * z) := h
        _ = 2 * (x * z * y) := by ring)
    rw [show x * z * y = x * y * z by ring] at r
    exact r
  · omega
  · -- z < x < y
    have r := three_sorted z x y hz lxz lxy hxz.symm (by
      calc (1 + z) * (1 + x) * (1 + y) = (1 + x) * (1 + y) * (1 + z) := by ring
        _ = 2 * (x * y * z) := h
        _ = 2 * (z * x * y) := by ring)
    rw [show z * x * y = x * y * z by ring] at r
    exact r
  · -- y < x < z
    have r := three_sorted y x z hy lxy lxz hxy.symm (by
      calc (1 + y) * (1 + x) * (1 + z) = (1 + x) * (1 + y) * (1 + z) := by ring
        _ = 2 * (x * y * z) := h
        _ = 2 * (y * x * z) := by ring)
    rw [show y * x * z = x * y * z by ring] at r
    exact r
  · omega
  · -- y < z < x
    have r := three_sorted y z x hy lyz lxz hyz (by
      calc (1 + y) * (1 + z) * (1 + x) = (1 + x) * (1 + y) * (1 + z) := by ring
        _ = 2 * (x * y * z) := h
        _ = 2 * (y * z * x) := by ring)
    rw [show y * z * x = x * y * z by ring] at r
    exact r
  · -- z < y < x
    have r := three_sorted z y x hz lyz lxy hyz.symm (by
      calc (1 + z) * (1 + y) * (1 + x) = (1 + x) * (1 + y) * (1 + z) := by ring
        _ = 2 * (x * y * z) := h
        _ = 2 * (z * y * x) := by ring)
    rw [show z * y * x = x * y * z by ring] at r
    exact r

theorem two_sorted (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (h : (1 + a) * (1 + b) = 2 * (a * b)) : a * b = 6 := by
  have ha2 : a ≤ 2 := by
    by_contra hlt
    push_neg at hlt
    have h1 : 3 * (1 + a) ≤ 4 * a := by omega
    have h2 : 4 * (1 + b) ≤ 5 * b := by omega
    have key := Nat.mul_le_mul h1 h2
    have hpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    have e1 : 3 * (1 + a) * (4 * (1 + b)) = 24 * (a * b) := by
      calc 3 * (1 + a) * (4 * (1 + b)) = 12 * ((1 + a) * (1 + b)) := by ring
        _ = 24 * (a * b) := by rw [h]; ring
    have e2 : 4 * a * (5 * b) = 20 * (a * b) := by ring
    rw [e1, e2] at key
    linarith
  have ha' : a = 2 := by omega
  subst ha'
  ring_nf at h
  have hb : b = 3 := by omega
  subst hb
  norm_num

theorem two_any (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : Nat.Coprime x y)
    (h : (1 + x) * (1 + y) = 2 * (x * y)) : x * y = 6 := by
  rcases Nat.lt_or_gt_of_ne (ne_of_coprime hx hxy) with l | l
  · exact two_sorted x y hx l h
  · have r := two_sorted y x hy l (by
      calc (1 + y) * (1 + x) = (1 + x) * (1 + y) := by ring
        _ = 2 * (x * y) := h
        _ = 2 * (y * x) := by ring)
    rw [show y * x = x * y by ring] at r
    exact r

end OMA.S1052two

open OMA.S1052two in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro n hn hodd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm0 : n / 2 ^ n.factorization 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hn0 hmul.symm
  have hsub : n.primeFactors ⊆ insert 2 (n / 2 ^ n.factorization 2).primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · rw [h2]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Nat.mem_primeFactors]
      refine ⟨hpp, ?_, hm0⟩
      have hd : p ∣ 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
        rw [hmul]
        exact hpd
      rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h)) h2
      · exact h
  have hcard : n.primeFactors.card ≤ 3 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hq2 : ∀ p ∈ n.primeFactors, 2 ≤ p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he
  have hcop : ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      Nat.Coprime (p ^ n.factorization p) (r ^ n.factorization r) := by
    intro p hp r hr hpr
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hpr)
  have hcls : n = 6 ∨ n = 60 ∨ n = 90 := by
    have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hbal
      omega
    · obtain ⟨x, hs⟩ := Finset.card_eq_one.mp h1
      have hxm : x ∈ n.primeFactors := by rw [hs]; exact Finset.mem_singleton_self x
      have hx2 := hq2 x hxm
      rw [hs, Finset.prod_singleton] at hbal hprod
      omega
    · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
      have hxm : x ∈ n.primeFactors := by rw [hs]; simp
      have hym : y ∈ n.primeFactors := by rw [hs]; simp
      have hc := hcop x hxm y hym hxy
      have hx2 := hq2 x hxm
      have hy2 := hq2 y hym
      rw [hs, Finset.prod_pair hxy] at hbal hprod
      left
      rw [← hprod]
      apply two_any _ _ hx2 hy2 hc
      rw [hbal, hprod]
    · obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp h3
      have hxm : x ∈ n.primeFactors := by rw [hs]; simp
      have hym : y ∈ n.primeFactors := by rw [hs]; simp
      have hzm : z ∈ n.primeFactors := by rw [hs]; simp
      have hx2 := hq2 x hxm
      have hy2 := hq2 y hym
      have hz2 := hq2 z hzm
      have hxyc := hcop x hxm y hym hxy
      have hxzc := hcop x hxm z hzm hxz
      have hyzc := hcop y hym z hzm hyz
      have hnot : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
      rw [hs, Finset.prod_insert hnot, Finset.prod_pair hyz] at hbal hprod
      have r := three_any _ _ _ hx2 hy2 hz2 hxyc hxzc hyzc (by
        rw [mul_assoc (1 + x ^ n.factorization x), hbal, mul_assoc (x ^ n.factorization x), hprod])
      rw [mul_assoc, hprod] at r
      right
      exact r
  by_contra hlt
  have h3 : 3 ≤ n.factorization 2 := by omega
  have h8 : 2 ^ 3 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h3
  rcases hcls with r | r | r
  · rw [r] at h8
    exact absurd h8 (by norm_num)
  · rw [r] at h8
    exact absurd h8 (by norm_num)
  · rw [r] at h8
    exact absurd h8 (by norm_num)
