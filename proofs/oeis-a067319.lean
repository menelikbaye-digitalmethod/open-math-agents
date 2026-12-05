import OMAStatements.S_oeis_a067319
import Mathlib

open OMA.S_oeis_a067319

namespace OMA.P

lemma not_prime_pow_odd (x u : ℕ) (hx : 2 ≤ x) (hu : Odd u) (hu1 : 1 < u) :
    ¬ (x ^ u + 1).Prime := by
  intro hp
  have hd : x + 1 ∣ x ^ u + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow x 1 hu
    simpa using this
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · omega
  · have h2 : x ^ 1 < x ^ u := Nat.pow_lt_pow_right (by omega) hu1
    rw [pow_one] at h2
    omega

lemma key (H : ∀ k : ℕ, (2 ^ (2 ^ k) + 1).Prime → k ≤ 4) (t : ℕ) (ht : 0 < t)
    (hp : (t ^ t + 1).Prime) : t = 1 ∨ t = 2 ∨ t = 4 := by
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.1 ht)
  by_cases hu1 : u = 1
  · subst hu1
    rw [mul_one] at hp ⊢
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · left; simp
    · obtain ⟨r, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.1 hs)
      by_cases hv1 : v = 1
      · subst hv1
        rw [mul_one] at hp ⊢
        have e : (2 ^ 2 ^ r) ^ 2 ^ 2 ^ r = 2 ^ (2 ^ (r + 2 ^ r)) := by
          rw [← pow_mul, ← pow_add]
        rw [e] at hp
        have hr := H _ hp
        have hr1 : r ≤ 1 := by
          by_contra hc
          push_neg at hc
          have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hc
          omega
        interval_cases r
        · right; left; norm_num
        · right; right; norm_num
      · exfalso
        have hv3 : 1 < v := by
          rcases hv with ⟨w, rfl⟩
          omega
        have e : (2 ^ (2 ^ r * v)) ^ 2 ^ (2 ^ r * v) = (2 ^ (2 ^ r * 2 ^ (2 ^ r * v))) ^ v := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
        rw [e] at hp
        exact not_prime_pow_odd _ v (Nat.le_self_pow (by positivity) 2) hv hv3 hp
  · exfalso
    have hu3 : 1 < u := by
      rcases hu with ⟨w, rfl⟩
      omega
    have e : (2 ^ s * u) ^ (2 ^ s * u) = ((2 ^ s * u) ^ 2 ^ s) ^ u := by rw [← pow_mul]
    rw [e] at hp
    have hb : 2 ≤ 2 ^ s * u := by
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      nlinarith
    exact not_prime_pow_odd _ u (le_trans hb (Nat.le_self_pow (by positivity) _)) hu hu3 hp

lemma tot_small (n : ℕ) (hn : 0 < n) (h : n.totient ≤ 4) : n ∣ 120 := by
  have hpos : 0 < n.totient := Nat.totient_pos.2 hn
  have hbig : ∀ d : ℕ, d ∣ n → d.totient ≤ 4 := fun d hd =>
    le_trans (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hd)) h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.1 hn) 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨b, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm0
  obtain ⟨c, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm'0 5 (by norm_num)
  have hq0 : q ≠ 0 := by rintro rfl; simp at hm'0
  have ha : a ≤ 3 := by
    by_contra hc
    push_neg at hc
    have h16 : 2 ^ 4 ∣ 2 ^ a * (3 ^ b * (5 ^ c * q)) :=
      Dvd.dvd.mul_right (pow_dvd_pow 2 hc) _
    have := hbig _ h16
    have e : Nat.totient (2 ^ 4) = 8 := by decide
    omega
  have hb : b ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h9 : 3 ^ 2 ∣ 2 ^ a * (3 ^ b * (5 ^ c * q)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 3 hc) _) _
    have := hbig _ h9
    have e : Nat.totient (3 ^ 2) = 6 := by decide
    omega
  have hc5 : c ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h25 : 5 ^ 2 ∣ 2 ^ a * (3 ^ b * (5 ^ c * q)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 5 hc) _) _) _
    have := hbig _ h25
    have e : Nat.totient (5 ^ 2) = 20 := by decide
    omega
  have hq1 : q = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ 2 ^ a * (3 ^ b * (5 ^ c * q)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpq _) _) _
    have h1 := hbig _ hpn
    rw [Nat.totient_prime hp] at h1
    have hp2 := hp.two_le
    have hp5 : p ≤ 5 := by omega
    have n2 : ¬ 2 ∣ q := fun hd =>
      hm (Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _)
    have n3 : ¬ 3 ∣ q := fun hd => hm' (Dvd.dvd.mul_left hd _)
    interval_cases p
    · exact n2 hpq
    · exact n3 hpq
    · exact absurd hp (by norm_num)
    · exact hq hpq
  subst hq1
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a067319.main := by
  intro H
  ext n
  constructor
  · rintro ⟨hn, hp⟩
    have ht := key H n.totient (Nat.totient_pos.2 hn) hp
    have hd := tot_small n hn (by omega)
    have hmem : n ∈ Nat.divisors 120 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 120 = {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} from by
      decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (simp; done)
        | (exfalso; revert ht; decide)
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by rw [show Nat.totient 1 = 1 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 2 = 1 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 3 = 2 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 4 = 2 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 5 = 4 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 6 = 2 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 8 = 4 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 10 = 4 from by decide]; norm_num⟩
    · exact ⟨by norm_num, by rw [show Nat.totient 12 = 4 from by decide]; norm_num⟩
