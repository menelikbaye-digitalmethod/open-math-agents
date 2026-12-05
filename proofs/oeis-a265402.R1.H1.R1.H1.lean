import OMAReductions.R_oeis_a265402_R1_H1_R1

-- Step oeis-a265402.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a265402.R1.H1.R1
-- Credit: @ehsanmok
--
-- n = p*q*r (odd, squarefree), p < q < r. Each prime x gives x^e = 2(n/x) - 1. For r: r^g = 2pq - 1 < 2r^2,
-- so g is 1 or 2. g = 1 forces q = 2p + 1, p = 3, then 3^k = 573, impossible. g = 2 kills every exponent
-- for q (e = 1: q > r; e = 2: q^2 - r^2 = 2p(r - q); e >= 3: q^6 < 8 q^4). So the hypothesis is unsatisfiable.

namespace OMA.A265402_R1_H1_R1_H1

lemma cancel1 {x m e : ℕ} (hx : 0 < x) (h : 2 * (x * m) = x + x ^ (e + 1)) :
    2 * m = 1 + x ^ e := by
  apply Nat.eq_of_mul_eq_mul_left hx
  rw [pow_succ] at h
  linarith

set_option maxHeartbeats 1000000 in
lemma key {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hn : n = p * q * r)
    (h : ∀ x : ℕ, x.Prime → x ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = x + x ^ s) : False := by
  have hp2 := hp.two_le
  obtain ⟨s1, hs1, hP⟩ := h p hp ⟨q * r, by rw [hn]; ring⟩
  obtain ⟨s2, hs2, hQ⟩ := h q hq ⟨p * r, by rw [hn]; ring⟩
  obtain ⟨s3, hs3, hR⟩ := h r hr ⟨p * q, by rw [hn]; ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, s1 = k + 1 := ⟨s1 - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, s2 = e + 1 := ⟨s2 - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, s3 = g + 1 := ⟨s3 - 1, by omega⟩
  have hA : 2 * (q * r) = 1 + p ^ k :=
    cancel1 hp.pos (by rw [hn] at hP; rw [← hP]; ring)
  have hB : 2 * (p * r) = 1 + q ^ e :=
    cancel1 hq.pos (by rw [hn] at hQ; rw [← hQ]; ring)
  have hC : 2 * (p * q) = 1 + r ^ g :=
    cancel1 hr.pos (by rw [hn] at hR; rw [← hR]; ring)
  have hg : g ≤ 2 := by
    by_contra hg
    have h1 : r ^ 3 ≤ r ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 3 = r * r * r := by ring
    nlinarith
  interval_cases g
  · -- g = 0
    simp at hC
    nlinarith
  · -- g = 1
    rw [pow_one] at hC
    have h1 : 2 * p + 1 + q ^ e = 4 * p * p * q := by
      have hA' : (2 * (p * q) : ℤ) = 1 + r := by exact_mod_cast hC
      have hB' : (2 * (p * r) : ℤ) = 1 + q ^ e := by exact_mod_cast hB
      have : (2 * p + 1 + q ^ e : ℤ) = 4 * p * p * q := by linear_combination (-2 * (p:ℤ)) * hA' - hB'
      exact_mod_cast this
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp at hB; nlinarith
      · exact he
    have hd1 : q ∣ q ^ e := dvd_pow_self q (by omega)
    have hd2 : q ∣ 2 * p + 1 + q ^ e := ⟨4 * p * p, by rw [h1]; ring⟩
    have hd3 : q ∣ 2 * p + 1 := (Nat.dvd_add_left hd1).mp hd2
    obtain ⟨m, hm⟩ := hd3
    have hq21 : q = 2 * p + 1 := by
      rcases m with _ | _ | m
      · omega
      · omega
      · nlinarith
    subst hq21
    have h2 : p ^ k + 3 = 16 * p * p * p + 16 * p * p := by
      have hA' : (2 * ((2 * p + 1) * r) : ℤ) = 1 + p ^ k := by exact_mod_cast hA
      have hC' : (2 * (p * (2 * p + 1)) : ℤ) = 1 + r := by exact_mod_cast hC
      have : (p ^ k + 3 : ℤ) = 16 * p * p * p + 16 * p * p := by
        linear_combination (-1 : ℤ) * hA' - 2 * (2 * (p:ℤ) + 1) * hC'
      exact_mod_cast this
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h2; nlinarith
      · exact hk
    have hd4 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hd5 : p ∣ p ^ k + 3 := ⟨16 * p * p + 16 * p, by rw [h2]; ring⟩
    have hd6 : p ∣ 3 := (Nat.dvd_add_right hd4).mp hd5
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd6
    subst hp3
    have hk6 : k < 6 := by
      by_contra hk6
      have : 3 ^ 6 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> omega
  · -- g = 2
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp at hB; nlinarith
      · exact he
    have hq3 : 3 ≤ q := by omega
    rcases Nat.lt_or_ge e 3 with he3 | he3
    · interval_cases e
      · rw [pow_one] at hB
        nlinarith
      · nlinarith
    · have h1 : q ^ 3 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he3
      have h2 : q ^ 3 = q * q * q := by ring
      have h1' : q * q * q ≤ q ^ e := h2 ▸ h1
      have h3 : q * q * q < 2 * (p * r) := by omega
      have h4 : r * r < 2 * (p * q) := by nlinarith
      have h5 : (q * q * q) * (q * q * q) < (2 * (p * r)) * (2 * (p * r)) := Nat.mul_self_lt_mul_self h3
      have h6 : (2 * (p * r)) * (2 * (p * r)) = 4 * p * p * (r * r) := by ring
      have h7 : 4 * p * p * (r * r) ≤ 4 * p * p * (2 * (p * q)) := Nat.mul_le_mul_left (4 * p * p) h4.le
      have h8 : p * p * p < q * q * q := by
        have := Nat.mul_lt_mul'' hpq hpq
        nlinarith
      have h9 : 4 * p * p * (2 * (p * q)) = 8 * (p * p * p) * q := by ring
      have h10 : 8 * (p * p * p) * q < 8 * (q * q * q) * q := by nlinarith
      have h11 : (q * q * q) * (q * q * q) < (q * q * q) * (8 * q) := by
        have : 8 * (q * q * q) * q = (q * q * q) * (8 * q) := by ring
        omega
      have h12 : q * q * q < 8 * q := Nat.lt_of_mul_lt_mul_left h11
      have h13 : q * (q * q) < q * 8 := by
        have : q * q * q = q * (q * q) := by ring
        have : 8 * q = q * 8 := by ring
        omega
      have h14 : q * q < 8 := Nat.lt_of_mul_lt_mul_left h13
      nlinarith

end OMA.A265402_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a265402_R1_H1_R1.H1 := by
  intro n hn h
  exfalso
  have hsqf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    obtain ⟨s, hs, hps⟩ := h x hx (dvd_trans (dvd_mul_right x x) hxx)
    exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd hx hs hps
      (Dvd.dvd.mul_left (by rw [sq]; exact hxx) 2)
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ := Finset.card_eq_three.mp hn
  have hprod := Nat.prod_primeFactors_of_squarefree hsqf
  rw [hfac] at hprod
  simp [Finset.prod_insert, hab, hac, hbc] at hprod
  have ha : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  have hb : b.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  have hc : c.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact OMA.A265402_R1_H1_R1_H1.key ha hb hc h1 h3 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key ha hc hb h2 h3 (by rw [← hprod]; ring) h
  · omega
  · exact OMA.A265402_R1_H1_R1_H1.key hc ha hb h2 h1 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key hb ha hc h1 h2 (by rw [← hprod]; ring) h
  · omega
  · exact OMA.A265402_R1_H1_R1_H1.key hb hc ha h3 h2 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key hc hb ha h3 h1 (by rw [← hprod]; ring) h
