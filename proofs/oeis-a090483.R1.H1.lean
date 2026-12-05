import OMAReductions.R_oeis_a090483_R1

/-!
# Step H1 of the reduction oeis-a090483.R1

None of 1, 2, 4, 6, 9, 15, 19 equals tau(p - 1) + tau(p + 1) for a prime p.

Outline. p = 2, 3 give 3 and 5. For p >= 5, tau(p - 1) >= 3 and tau(p + 1) >= 4, so the sum is
at least 7. An odd sum makes one of p - 1, p + 1 a square (a number with an odd number of
divisors is a square, proved here by strong induction); p + 1 = k^2 is impossible, so
p - 1 = (2t)^2 and p + 1 = 2h with h = 2t^2 + 1 odd, hence tau(p + 1) = 2 tau(h). Write
2t = 2^a u with u odd. If u = 1 then a <= 7; a = 3, 5, 6, 7 give the composite numbers 65, 1025,
4097, 16385 and a = 1, 2, 4 give the sums 7, 11, 17. If u > 1, tau(u^2) >= 3 forces a <= 2; then
either tau(u^2) = 3 and h is a square q^2 = 2u^2 + 1, impossible modulo 8 as u is odd, or h has to
be a prime divisible by 3 (r^2 = 1 modulo 3 for a prime r other than 3; r = 3 gives the composite
numbers 145 and 325).
-/

namespace OMA.A090483H1

open OMA.S_oeis_a090483



lemma tau_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) : tau (q ^ k) = k + 1 := by
  unfold tau
  rw [← ArithmeticFunction.sigma_zero_apply]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow hq

lemma tau_mul {a b : ℕ} (h : a.Coprime b) : tau (a * b) = tau a * tau b :=
  Nat.Coprime.card_divisors_mul h

lemma tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < tau n := by
  unfold tau
  exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hn⟩

lemma tau_eq_one {n : ℕ} (h : tau n = 1) : n = 1 :=
  (Nat.divisors_card_eq_one_iff n).1 h

lemma eq_one_of_sq_eq_one {w : ℕ} (h : w ^ 2 = 1) : w = 1 := by
  rcases Nat.lt_or_ge w 2 with hw | hw
  · interval_cases w <;> simp_all
  · nlinarith

/-- `n` has at least two divisors when `2 ≤ n`. -/
lemma two_le_tau {n : ℕ} (hn : 2 ≤ n) : 2 ≤ tau n := by
  unfold tau
  have hs : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.card_le_card hs
  rwa [Finset.card_pair (by omega)] at h

/-- A divisor strictly between `1` and `n` gives at least three divisors. -/
lemma three_le_tau {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) : 3 ≤ tau n := by
  unfold tau
  have hs : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors.2 ⟨hd, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at h
  exact h

/-- Two divisors strictly between `1` and `n` give at least four divisors. -/
lemma four_le_tau {n d e : ℕ} (hd : d ∣ n) (he : e ∣ n) (h1 : 1 < d) (h2 : d < e) (h3 : e < n) :
    4 ≤ tau n := by
  unfold tau
  have hs : ({1, d, e, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors.2 ⟨hd, by omega⟩
    · exact Nat.mem_divisors.2 ⟨he, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)] at h
  exact h

/-- Splitting off the full power of a prime `q`. -/
lemma tau_split {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    ∃ k w, ¬ q ∣ w ∧ n = q ^ k * w ∧ tau n = (k + 1) * tau w := by
  obtain ⟨k, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  refine ⟨k, w, hw, rfl, ?_⟩
  rw [tau_mul (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hw)),
    tau_prime_pow hq]

/-- The same splitting for a square. -/
lemma tau_sq_split {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    ∃ k w, ¬ q ∣ w ∧ n = q ^ k * w ∧ tau (n ^ 2) = (2 * k + 1) * tau (w ^ 2) := by
  obtain ⟨k, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  refine ⟨k, w, hw, rfl, ?_⟩
  have hc : (q ^ (k * 2)).Coprime (w ^ 2) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hw)
  rw [mul_pow, ← pow_mul, tau_mul hc, tau_prime_pow hq]
  ring

/-- A number with an odd number of divisors is a square. -/
lemma sq_of_odd_tau : ∀ n : ℕ, n ≠ 0 → Odd (tau n) → ∃ r, n = r ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hodd
    by_cases h1 : n = 1
    · exact ⟨1, by simp [h1]⟩
    have hq : (Nat.minFac n).Prime := Nat.minFac_prime h1
    obtain ⟨k, w, hw, hnw, htau⟩ := tau_split hq hn
    have hk : k ≠ 0 := by
      rintro rfl
      apply hw
      simp only [pow_zero, one_mul] at hnw
      rw [← hnw]
      exact Nat.minFac_dvd n
    have hw0 : w ≠ 0 := by rintro rfl; simp at hnw; exact hn hnw
    have hwlt : w < n := by
      rw [hnw]
      have : 1 < Nat.minFac n ^ k := Nat.one_lt_pow hk hq.one_lt
      have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
      nlinarith
    rw [htau] at hodd
    have hk2 : Odd (k + 1) := (Nat.odd_mul.1 hodd).1
    have hwo : Odd (tau w) := (Nat.odd_mul.1 hodd).2
    obtain ⟨s, rfl⟩ := ih w hwlt hw0 hwo
    obtain ⟨j, hj⟩ := hk2
    refine ⟨Nat.minFac n ^ j * s, ?_⟩
    calc n = Nat.minFac n ^ k * s ^ 2 := hnw
      _ = (Nat.minFac n ^ j * s) ^ 2 := by
        rw [mul_pow, ← pow_mul, show k = j * 2 by omega]

/-- `tau (u^2) = 3` forces `u` to be prime. -/
lemma prime_of_tau_sq_eq_three {u : ℕ} (h : tau (u ^ 2) = 3) : u.Prime := by
  have hu0 : u ≠ 0 := by rintro rfl; simp [tau] at h
  have hu1 : u ≠ 1 := by rintro rfl; simp [tau] at h
  have hq : (Nat.minFac u).Prime := Nat.minFac_prime hu1
  obtain ⟨k, w, hw, huw, htau⟩ := tau_sq_split hq hu0
  have hw0 : w ≠ 0 := by rintro rfl; simp at huw; exact hu0 huw
  have hpos := tau_pos (pow_ne_zero 2 hw0)
  have hk : k ≠ 0 := by
    rintro rfl
    apply hw
    simp only [pow_zero, one_mul] at huw
    rw [← huw]
    exact Nat.minFac_dvd u
  rw [h] at htau
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · omega
    · nlinarith
  subst hk1
  have ht : tau (w ^ 2) = 1 := by omega
  have hw1 : w = 1 := eq_one_of_sq_eq_one (tau_eq_one ht)
  have e : u = Nat.minFac u := by rw [hw1, pow_one, mul_one] at huw; exact huw
  rw [← e] at hq
  exact hq

/-- `tau (u^2) = 5` forces `u = r^2` with `r` prime. -/
lemma sq_prime_of_tau_sq_eq_five {u : ℕ} (h : tau (u ^ 2) = 5) : ∃ r, r.Prime ∧ u = r ^ 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp [tau] at h
  have hu1 : u ≠ 1 := by rintro rfl; simp [tau] at h
  have hq : (Nat.minFac u).Prime := Nat.minFac_prime hu1
  obtain ⟨k, w, hw, huw, htau⟩ := tau_sq_split hq hu0
  have hw0 : w ≠ 0 := by rintro rfl; simp at huw; exact hu0 huw
  have hpos := tau_pos (pow_ne_zero 2 hw0)
  have hk : k ≠ 0 := by
    rintro rfl
    apply hw
    simp only [pow_zero, one_mul] at huw
    rw [← huw]
    exact Nat.minFac_dvd u
  rw [h] at htau
  have hk2 : k = 2 ∧ tau (w ^ 2) = 1 := by
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · interval_cases k <;> omega
    · nlinarith
  obtain ⟨rfl, ht⟩ := hk2
  have hw1 : w = 1 := eq_one_of_sq_eq_one (tau_eq_one ht)
  rw [hw1, mul_one] at huw
  exact ⟨Nat.minFac u, hq, huw⟩

lemma odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hx
  have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [h]
  have he : Even (t * (t + 1)) := Nat.even_mul_succ_self t
  obtain ⟨s, hs⟩ := he
  rw [hs]
  omega

lemma sq_mod_three {r : ℕ} (hr : ¬ 3 ∣ r) : r ^ 2 % 3 = 1 := by
  have h : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h <;> rw [h]


end OMA.A090483H1

open OMA.A090483H1 OMA.S_oeis_a090483 in
/-- The half of A090483 proved here: these values are never attained. -/
theorem OMA.solution : OMA.R_oeis_a090483_R1.H1 := by
  unfold OMA.R_oeis_a090483_R1.H1
  intro p hp hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  have hp2 := hp.two_le
  -- small primes
  rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p
        · left; rfl
        · right; left; rfl
        · exact absurd hp (by norm_num)
      · right; right; exact h) with rfl | rfl | h5
  · revert hS; decide
  · revert hS; decide
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  -- lower bounds on the two divisor counts
  have hA : 3 ≤ tau (p - 1) := by
    have h2 : 2 ∣ p - 1 := by obtain ⟨t, ht⟩ := hpodd; exact ⟨t, by omega⟩
    exact three_le_tau h2 (by norm_num) (by omega)
  have hB : 4 ≤ tau (p + 1) := by
    obtain ⟨t, ht⟩ := hpodd
    exact four_le_tau (d := 2) (e := t + 1) ⟨t + 1, by omega⟩ ⟨2, by omega⟩ (by norm_num)
      (by omega) (by omega)
  have hS' : tau (p - 1) + tau (p + 1) = 9 ∨ tau (p - 1) + tau (p + 1) = 15 ∨
      tau (p - 1) + tau (p + 1) = 19 := by omega
  -- the sum is odd, so one of the two divisor counts is odd
  have hpar : Odd (tau (p - 1)) ∨ Odd (tau (p + 1)) := by
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    rw [Nat.not_odd_iff_even] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    omega
  rcases hpar with hodd | hodd
  swap
  · -- p + 1 is a square k^2: then p = (k - 1)(k + 1) is not prime
    obtain ⟨k, hk⟩ := sq_of_odd_tau (p + 1) (by omega) hodd
    have hk3 : 3 ≤ k := by
      by_contra hlt
      push_neg at hlt
      interval_cases k <;> omega
    have hfac : p = (k - 1) * (k + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    have hdvd : k - 1 ∣ p := ⟨k + 1, hfac⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · omega
    · have : (k - 1) * 1 < (k - 1) * (k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  -- p - 1 = m^2 with m even
  obtain ⟨m, hm⟩ := sq_of_odd_tau (p - 1) (by omega) hodd
  have hmeven : Even m := by
    have : Even (m ^ 2) := by rw [← hm]; obtain ⟨t, ht⟩ := hpodd; exact ⟨t, by omega⟩
    exact (Nat.even_pow.1 this).1
  obtain ⟨t, ht⟩ := hmeven
  have hm2 : m = 2 * t := by omega
  subst hm2
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at hm; omega
    · exact h0
  -- p + 1 = 2 h with h = 2 t^2 + 1 odd
  have hpval : p = (2 * t) ^ 2 + 1 := by omega
  set h := 2 * t ^ 2 + 1 with hh
  have hp1 : p + 1 = 2 * h := by rw [hpval, hh]; ring
  have hcop : (2 : ℕ).Coprime h :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by rw [hh]; omega)
  have htau2 : tau (p + 1) = 2 * tau h := by
    rw [hp1, tau_mul hcop]
    rfl
  have hh3 : 3 ≤ h := by rw [hh]; nlinarith
  have hth : 2 ≤ tau h := two_le_tau (by omega)
  -- split m = 2 t into a power of two times an odd part
  obtain ⟨a, u, hu, hmu, htm⟩ := tau_sq_split Nat.prime_two (show 2 * t ≠ 0 by omega)
  rw [← hm] at htm
  rw [htm, htau2] at hS'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hu
    simp only [pow_zero, one_mul] at hmu
    exact ⟨t, hmu.symm⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hmu; omega
  have hpu := tau_pos (pow_ne_zero 2 hu0)
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  by_cases hu1 : u = 1
  · -- m = 2^a
    subst hu1
    have ht1' : tau (1 ^ 2) = 1 := by decide
    rw [ht1'] at hS'
    have ha7 : a ≤ 7 := by omega
    rw [hmu, mul_one] at hpval
    have htt : t = 2 ^ (a - 1) := by
      have : 2 * t = 2 * 2 ^ (a - 1) := by
        rw [hmu, mul_one, ← pow_succ']
        congr 1
        omega
      omega
    interval_cases a
    · -- a = 1, p = 5, h = 3
      have : t = 1 := by simpa using htt
      subst this
      have : tau 3 = 2 := by decide
      rw [show h = 3 by rw [hh]; norm_num, this] at hS'
      omega
    · -- a = 2, p = 17, h = 9
      have : t = 2 := by simpa using htt
      subst this
      have : tau 9 = 3 := by decide
      rw [show h = 9 by rw [hh]; norm_num, this] at hS'
      omega
    · -- a = 3, p = 65
      norm_num at hpval
      rw [hpval] at hp
      norm_num at hp
    · -- a = 4, p = 257, h = 129
      have : t = 8 := by simpa using htt
      subst this
      have : tau 129 = 4 := by decide
      rw [show h = 129 by rw [hh]; norm_num, this] at hS'
      omega
    · norm_num at hpval
      rw [hpval] at hp
      norm_num at hp
    · norm_num at hpval
      rw [hpval] at hp
      norm_num at hp
    · norm_num at hpval
      rw [hpval] at hp
      norm_num at hp
  · -- u odd and u ≥ 3
    have hu3 : 3 ≤ u := by
      have : u ≠ 2 := by rintro rfl; exact hu ⟨1, rfl⟩
      omega
    have hTu : 3 ≤ tau (u ^ 2) :=
      three_le_tau (d := u) ⟨u, by ring⟩ (by omega) (by nlinarith)
    have ha2 : a ≤ 2 := by
      by_contra hlt
      push_neg at hlt
      have : 7 * 3 ≤ (2 * a + 1) * tau (u ^ 2) := Nat.mul_le_mul (by omega) hTu
      omega
    have huodd : Odd u := Nat.odd_iff.2 (by omega)
    interval_cases a
    · -- a = 1 : m = 2 u, t = u
      have htu : t = u := by omega
      subst htu
      have hT : tau (t ^ 2) = 3 ∨ tau (t ^ 2) = 5 := by
        have : 3 * tau (t ^ 2) ≤ 15 := by omega
        omega
      rcases hT with hT | hT
      · -- tau h odd, so h is a square q^2 = 2 t^2 + 1, impossible mod 8
        have hho : Odd (tau h) := by
          rw [hT] at hS'
          exact Nat.odd_iff.2 (by omega)
        obtain ⟨q, hq⟩ := sq_of_odd_tau h (by omega) hho
        have hqodd : Odd q := by
          have : Odd (q ^ 2) := by rw [← hq, hh]; exact ⟨t ^ 2, by ring⟩
          exact Nat.Odd.of_mul_right (by simpa [pow_two] using this)
        have h8 := odd_sq_mod_eight hqodd
        have h8' := odd_sq_mod_eight huodd
        rw [← hq, hh] at h8
        omega
      · -- t = r^2 with r prime, h = 2 r^4 + 1 must be prime
        obtain ⟨r, hr, rfl⟩ := sq_prime_of_tau_sq_eq_five hT
        rw [hT] at hS'
        have hth2 : tau h = 2 := by omega
        by_cases hr3 : r = 3
        · subst hr3
          norm_num at hpval
          rw [hpval] at hp
          norm_num at hp
        · have h3r : ¬ 3 ∣ r := fun hd =>
            hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 hd).symm
          have hm3 := sq_mod_three h3r
          have h3h : 3 ∣ h := by
            rw [hh]
            have : (r ^ 2) ^ 2 = r ^ 2 * r ^ 2 := by ring
            rw [this, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mul_mod (r ^ 2), hm3]
          have hh4 : 3 < h := by
            rw [hh]
            have : 2 ≤ r := hr.two_le
            nlinarith
          have := three_le_tau h3h (by norm_num) hh4
          omega
    · -- a = 2 : m = 4 u, t = 2 u
      have htu : t = 2 * u := by omega
      have hT : tau (u ^ 2) = 3 := by
        have : 5 * tau (u ^ 2) ≤ 15 := by omega
        omega
      have hr := prime_of_tau_sq_eq_three hT
      rw [hT] at hS'
      have hth2 : tau h = 2 := by omega
      by_cases hr3 : u = 3
      · subst hr3
        rw [htu] at hpval
        norm_num at hpval
        rw [hpval] at hp
        norm_num at hp
      · have h3r : ¬ 3 ∣ u := fun hd =>
          hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 hd).symm
        have hm3 := sq_mod_three h3r
        have h3h : 3 ∣ h := by
          rw [hh, htu, mul_pow, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mul_mod (2 ^ 2),
            hm3]
          norm_num
        have hh4 : 3 < h := by
          rw [hh, htu]
          nlinarith
        have := three_le_tau h3h (by norm_num) hh4
        omega

