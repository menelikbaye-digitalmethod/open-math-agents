import OMAReductions.R_oeis_a265402_R1

-- Reduction oeis-a265402.R1.H1.R1 of step oeis-a265402.R1.H1
-- Credit: @theterabites
--
-- Split by the number r of distinct prime factors of n.
-- Proved here: the condition 2n = p + p^s (s >= 2) forbids p^2 | 2n, so n is odd and squarefree;
-- r = 1 is impossible, and r = 2 forces n = 15 (q^(t-1) = 2p - 1 < 2q gives q = 2p - 1, then
-- p | 4p - 3 gives p = 3), where 2n - 1 = 29 is prime.
-- H1: the case r = 3 (elementary: the largest prime s has s^g = 2pq - 1 < 2s^2, so g is 1 or 2,
--     and both cases lead to a contradiction).
-- H2: the case r >= 4 (the open Diophantine core; only n = 15 is known overall).

namespace OMA.R_oeis_a265402_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

lemma sq_not_dvd {n p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (h : 2 * n = p + p ^ s)
    (h2 : p ^ 2 ∣ 2 * n) : False := by
  have h3 : p ^ 2 ∣ p ^ s := pow_dvd_pow p hs
  have h4 : p ^ 2 ∣ p := by
    have h5 : p ^ 2 ∣ 2 * n - p ^ s := Nat.dvd_sub h2 h3
    rwa [h, Nat.add_sub_cancel] at h5
  have h6 := Nat.le_of_dvd hp.pos h4
  have h7 : p ^ 2 = p * p := sq p
  have h8 := hp.two_le
  nlinarith

lemma two_case {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hs : ∃ s : ℕ, 2 ≤ s ∧ 2 * (p * q) = p + p ^ s)
    (ht : ∃ t : ℕ, 2 ≤ t ∧ 2 * (p * q) = q + q ^ t) : p * q = 15 := by
  obtain ⟨s, hs2, hs⟩ := hs
  obtain ⟨t, ht2, ht⟩ := ht
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have hA : 2 * q = 1 + p ^ a := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [pow_succ] at hs
    linarith
  have hB : 2 * p = 1 + q ^ b := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [pow_succ] at ht
    linarith
  have hq2 := hq.two_le
  have hb : b = 1 := by
    by_contra hb
    have hb2 : 2 ≤ b := by omega
    have h1 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb2
    have h2 : q ^ 2 = q * q := sq q
    nlinarith
  subst hb
  rw [pow_one] at hB
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  have h4 : p ∣ p ^ a + 3 := ⟨4, by omega⟩
  have h3 : p ∣ 3 := (Nat.dvd_add_right hdvd).mp h4
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  subst hp3
  have : q = 5 := by omega
  subst this
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a265402_R1.H1 := by
  intro h1 h2 n hn hnp h
  have hn0 : n ≠ 0 := by omega
  have hsq : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → False := by
    intro p hp hpn
    obtain ⟨s, hs, hps⟩ := h p hp (dvd_trans (dvd_pow_self p (by norm_num)) hpn)
    exact sq_not_dvd hp hs hps (Dvd.dvd.mul_left hpn 2)
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hc | hc
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k, rfl⟩ := hqm
    have hpq : p ≠ q := by
      rintro rfl
      exact hsq p hp ⟨k, by ring⟩
    have hk : k = 1 := by
      by_contra hk1
      obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨l, rfl⟩ := hrk
      have hrp : r ≠ p := by
        rintro rfl
        exact hsq r hr ⟨q * l, by ring⟩
      have hrq : r ≠ q := by
        rintro rfl
        exact hsq r hr ⟨p * l, by ring⟩
      have hsub : ({p, q, r} : Finset ℕ) ⊆ (p * (q * (r * l))).primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_primeFactors]
        refine ⟨?_, ?_, hn0⟩
        · rcases hx with rfl | rfl | rfl <;> assumption
        · rcases hx with rfl | rfl | rfl
          · exact ⟨q * (r * l), rfl⟩
          · exact ⟨p * (r * l), by ring⟩
          · exact ⟨p * q * l, by ring⟩
      have h3 : ({p, q, r} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.mpr ⟨p, q, r, hpq, hrp.symm, hrq.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega
    subst hk
    rw [mul_one] at h ⊢
    have hP := h p hp ⟨q, rfl⟩
    have hQ := h q hq ⟨p, by ring⟩
    have h15 : p * q = 15 := by
      rcases lt_or_gt_of_ne hpq with hlt | hlt
      · exact two_case hp hq hlt hP hQ
      · rw [show p * q = q * p from mul_comm p q] at hP hQ ⊢
        exact two_case hq hp hlt hQ hP
    rw [h15]
    exact (by norm_num : Nat.Prime 29).isPrimePow
  · rcases Nat.lt_or_ge n.primeFactors.card 4 with hc4 | hc4
    · exact h1 n (by omega) h
    · exact h2 n hc4 h

end OMA.R_oeis_a265402_R1_H1_R1
