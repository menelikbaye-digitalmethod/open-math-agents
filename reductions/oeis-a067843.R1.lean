import OMAStatements.S_oeis_a067843

-- Reduction oeis-a067843.R1 of A067843: Least solution k>n of phi(k-n)+phi(k+n)=phi(2k).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A067843 to the case k = n + 3 with n + 3 a prime power
Credit: @loopstudioapp

The cases k = n + 1 and k = n + 2 fail by parity of the totient. For k = n + 3,
write m = n + 3, so the equation is 2 + phi(2m - 3) = phi(2m). If 2m - 3 is a
prime power, phi(2m - 3) + 2 > m >= phi(2m). Otherwise 4 divides phi(2m - 3), so
phi(2m) is 2 mod 4, which forces m = q^b with q prime and q = 3 mod 4.
H1 is the case b = 1 and H2 the case b >= 2.
-/

namespace OMA.R_oeis_a067843_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 4 = 3 → Nat.totient (2 * q - 3) + 3 ≠ q

def H2 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → 2 ≤ b →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

lemma tot_two_mul_le (m : ℕ) : Nat.totient (2 * m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | hm
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simp at hj; subst hj; simp
      have h1 : Nat.totient (2 * m) = 2 * Nat.totient m :=
        Nat.totient_two_mul_of_even ⟨j, hj⟩
      have h2 : m = 2 * j := by omega
      have := ih j (by omega)
      rw [h1, h2]; omega
    · rw [Nat.totient_two_mul_of_odd hm]; exact Nat.totient_le m

lemma odd_cases (x : ℕ) (hx : Odd x) (h3 : 3 ≤ x) :
    (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ x = p ^ a) ∨ 4 ∣ Nat.totient x := by
  have hx0 : x ≠ 0 := by omega
  have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hpx : x.minFac ∣ x := Nat.minFac_dvd x
  generalize x.minFac = p at hp hpx
  obtain ⟨e, r, hr, hxr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 p hp.one_lt.ne'
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso; rw [h, pow_zero, one_mul] at hxr; exact hr (hxr ▸ hpx)
    · exact h
  by_cases hr1 : r = 1
  · left; exact ⟨p, e, hp, he, by rw [hxr, hr1, mul_one]⟩
  · right
    have hcop : Nat.Coprime (p ^ e) r :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
    have hrdvd : r ∣ x := ⟨p ^ e, by rw [hxr, mul_comm]⟩
    have hrodd : Odd r := Odd.of_dvd_nat hx hrdvd
    have hr3 : 2 < r := by rcases hrodd with ⟨t, ht⟩; omega
    have hpodd : Odd p := Odd.of_dvd_nat hx hpx
    have hp3 : 2 < p ^ e := by
      have : 3 ≤ p := by
        rcases hpodd with ⟨t, ht⟩; have := hp.two_le; omega
      calc 2 < p := by omega
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [hxr, Nat.totient_mul hcop]
    obtain ⟨a, ha⟩ := Nat.totient_even hp3
    obtain ⟨b, hb⟩ := Nat.totient_even hr3
    rw [ha, hb]; exact ⟨a * b, by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067843.main := by
  intro h1 h2 n k hn hnk heq
  by_contra hlt
  have hlt' : k < n + 4 := by omega
  have hc : k = n + 1 ∨ k = n + 2 ∨ k = n + 3 := by omega
  clear hlt
  rcases hc with rfl | rfl | rfl
  · have e1 : n + 1 - n = 1 := by omega
    have e2 : n + 1 + n = 2 * n + 1 := by ring
    rw [e1, e2, Nat.totient_one] at heq
    obtain ⟨a, ha⟩ := Nat.totient_even (show 2 < 2 * n + 1 by omega)
    obtain ⟨b, hb⟩ := Nat.totient_even (show 2 < 2 * (n + 1) by omega)
    omega
  · have e1 : n + 2 - n = 2 := by omega
    rw [e1, Nat.totient_two] at heq
    obtain ⟨a, ha⟩ := Nat.totient_even (show 2 < n + 2 + n by omega)
    obtain ⟨b, hb⟩ := Nat.totient_even (show 2 < 2 * (n + 2) by omega)
    omega
  · have heq' : 2 + Nat.totient (2 * (n + 3) - 3) = Nat.totient (2 * (n + 3)) := by
      have e1 : n + 3 - n = 3 := by omega
      have e2 : n + 3 + n = 2 * (n + 3) - 3 := by omega
      rw [e1, e2, Nat.totient_prime Nat.prime_three] at heq
      simpa using heq
    have hm4 : 4 ≤ n + 3 := by omega
    generalize hm : n + 3 = m at heq' hm4
    have hle := tot_two_mul_le m
    rcases odd_cases (2 * m - 3) ⟨m - 2, by omega⟩ (by omega) with
      ⟨p, a, hp, ha, hpa⟩ | h4
    · have hpodd : Odd p := by
        have : Odd (p ^ a) := hpa ▸ (⟨m - 2, by omega⟩ : Odd (2 * m - 3))
        exact Odd.of_dvd_nat this (dvd_pow_self p ha.ne')
      have hp3 : 3 ≤ p := by
        rcases hpodd with ⟨t, ht⟩; have := hp.two_le; omega
      have key : 2 * p ^ a ≤ 3 * (p ^ (a - 1) * (p - 1)) := by
        have hpa' : p ^ a = p ^ (a - 1) * p := by
          rw [← pow_succ]; congr 1; omega
        rw [hpa']
        have := Nat.mul_le_mul_left (p ^ (a - 1)) (show 2 * p ≤ 3 * (p - 1) by omega)
        calc 2 * (p ^ (a - 1) * p) = p ^ (a - 1) * (2 * p) := by ring
          _ ≤ p ^ (a - 1) * (3 * (p - 1)) := this
          _ = 3 * (p ^ (a - 1) * (p - 1)) := by ring
      rw [hpa, Nat.totient_prime_pow hp ha] at heq'
      generalize p ^ (a - 1) * (p - 1) = X at heq' key
      generalize p ^ a = P at hpa key
      omega
    · rcases Nat.even_or_odd m with hme | hmo
      · rw [Nat.totient_two_mul_of_even hme] at heq'
        obtain ⟨c, hc⟩ := Nat.totient_even (show 2 < m by omega)
        obtain ⟨d, hd⟩ := h4
        omega
      · rw [Nat.totient_two_mul_of_odd hmo] at heq'
        rcases odd_cases m hmo (by omega) with ⟨q, b, hq, hb, hqb⟩ | h4'
        · have hqodd : Odd q := Odd.of_dvd_nat hmo (hqb ▸ dvd_pow_self q hb.ne')
          have hq4 : q % 4 = 3 := by
            by_contra hne
            have h1mod : q % 4 = 1 := by rcases hqodd with ⟨t, ht⟩; omega
            have hdiv : 4 ∣ Nat.totient m := by
              rw [hqb, Nat.totient_prime_pow hq hb]
              exact Dvd.dvd.mul_left (by omega) _
            obtain ⟨d, hd⟩ := h4
            obtain ⟨e, he⟩ := hdiv
            omega
          subst hqb
          rcases Nat.lt_or_ge b 2 with hb1 | hb2
          · have hb1' : b = 1 := by omega
            subst hb1'
            rw [pow_one] at heq'
            rw [Nat.totient_prime hq] at heq'
            apply h1 q hq hq4
            have := hq.two_le
            omega
          · apply h2 q b hq hq4 hb2
            omega
        · obtain ⟨d, hd⟩ := h4
          obtain ⟨e, he⟩ := h4'
          omega

end OMA.R_oeis_a067843_R1
