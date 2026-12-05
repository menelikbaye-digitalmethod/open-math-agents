import OMAReductions.R_oeis_a348511_R1

/-!
For two or more shifts, an even input has already grown by a factor at
least 5/2. An odd square is impossible modulo four. A pure prime power
would give q^e = 2p^e + 1. Divisibility by (q-1)/2 rules this out for
every p ≥ 17. The residual cofactor is therefore an odd nonsquare.
The first step is an explicit equation for two prime bases. The second
treats cofactors containing at least two different prime divisors.
-/

namespace OMA.R_oeis_a348511_R1_H3_R1
open OMA.S_oeis_a348511

-- q^e=2p^e+1 with p,q prime and e>=2 forces p=2, q=3, e=2.
private theorem pure_case {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 2 ≤ e)
    (eqn : q^e = 2*p^e+1) : q=3 := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have pq : p < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h e
    omega
  have qbound : q < 2*p := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h e
    rw [mul_pow] at hh
    have ht : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    nlinarith
  have hn2 := hp.two_le
  obtain ⟨d, hd⟩ := hq.odd_of_ne_two (by omega)
  have hdpos : 0 < d := by omega
  have hdlt : d < p := by omega
  have hdvd : q-1 ∣ q^e-1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 e
  rw [show q-1=2*d by omega, show q^e-1=2*p^e by omega] at hdvd
  have hdvd' : d ∣ p^e := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd'
  have hd1 : d=1 := by
    cases j with
    | zero => simpa using hj
    | succ j =>
      have hle : p ≤ p^(j+1) := by
        exact Nat.le_self_pow (by omega) p
      omega
  omega

private theorem shift_two_lower (r : ℕ) (hr : 2 ≤ r) : 5 ≤ (primeShift^[r]) 2 := by
  have h := (strictMono_nextPrime_iterates 2).monotone hr
  have htwo : (nextPrime^[2]) 2 = 5 := by
    change nextPrime (nextPrime 2) = 5
    rw [nextPrime_two, nextPrime_three]
  have hpow := iterate_primeShift_pow_prime (p := 2) (by decide) 1 r
  simp only [pow_one] at hpow
  rw [hpow]
  simpa only [htwo] using h

/-- For a cofactor with a single prime divisor, both shifted bases are explicit. -/
def H1 : Prop := ∀ p s e r : ℕ, p.Prime → 17 ≤ p → s.Prime → s ≠ p →
    Odd s → Odd e → 0 < e → 2 ≤ r →
    ((nextPrime^[r]) p)^2 * ((nextPrime^[r]) s)^e ≠ 2*(p^2 * s^e)+1

/-- The remaining cofactor has at least two distinct prime divisors. -/
def H2 : Prop := ∀ p m r : ℕ, p.Prime → 17 ≤ p → 1 < m → Odd m →
    ¬IsSquare m → ¬IsPrimePow m → 2 ≤ r →
    ((nextPrime^[r]) p)^2 * (primeShift^[r]) m ≠ 2*(p^2*m)+1

theorem main : H1 → H2 → OMA.R_oeis_a348511_R1.H3 := by
  intro h1 h2 p m r hp hp17 hm hr
  dsimp only
  intro _ _ hd hit
  let q := (nextPrime^[r]) p
  have hq : q.Prime := iterate_nextPrime_prime hp r
  have eqn : q^2 * (primeShift^[r]) m = 2*(p^2*m)+1 := by
    rw [hit, Nat.mul_div_cancel' hd]
  have pq : p < q := (strictMono_nextPrime_iterates p) (show 0 < r by omega)
  have grow : p^2 ≤ q^2 := Nat.pow_le_pow_left pq.le _
  have hmOdd : Odd m := by
    rcases Nat.even_or_odd m with ⟨v, hv⟩ | ho
    · have mv : m = 2*v := by omega
      have vp : 0 < v := by omega
      rw [mv, iterate_primeShift_mul (by decide) vp.ne' r] at eqn
      have img := Nat.mul_le_mul (shift_two_lower r hr) (self_le_iterate_primeShift vp.ne' r)
      have hh := Nat.mul_le_mul grow img
      have hbig : 2 ≤ p^2 * v := by
        simpa using Nat.mul_le_mul (show 2 ≤ p^2 by nlinarith) vp
      nlinarith
    · exact ho
  have hnSq : ¬IsSquare m := by
    rintro ⟨v, hv⟩
    have hne : v ≠ 0 := by intro h; simp [h] at hv; omega
    rw [hv, iterate_primeShift_mul hne hne r] at eqn
    have hs : (q * (primeShift^[r]) v)^2 = 2*(p^2*m)+1 := by
      calc
        _ = q^2 * ((primeShift^[r]) v * (primeShift^[r]) v) := by ring
        _ = _ := by simpa only [hv] using eqn
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hprod : Odd (p^2*m) := hpOdd.pow.mul hmOdd
    obtain ⟨t, ht⟩ := hprod
    have hres := congrArg (fun x : ℕ => x % 4) hs
    rw [ht] at hres
    have hsq : ∀ a : ℕ, a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
      intro a
      rw [Nat.pow_mod]
      have hb := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases a % 4 <;> decide
    rcases hsq (q * (primeShift^[r]) v) with h | h <;> omega
  have hm1 : 1 < m := by
    by_contra! hc
    have : m = 1 := by omega
    exact hnSq (this ▸ ⟨1, by decide⟩)
  by_cases hpow : IsPrimePow m
  · obtain ⟨s,e,hs,he, hsm⟩ := (isPrimePow_nat_iff _).1 hpow
    subst m
    rw [iterate_primeShift_pow_prime hs e r] at eqn
    have hdiff : s ≠ p := by
      rintro rfl
      have heq : q^(2+e) = 2*s^(2+e)+1 := by simpa [pow_add, q] using eqn
      have := pure_case hs hq (by omega) heq
      omega
    have heOdd : Odd e := by
      rcases Nat.even_or_odd e with ⟨a, ha⟩ | ho
      · exact False.elim (hnSq ⟨s^a, by rw [ha, pow_add]⟩)
      · exact ho
    have hsOdd : Odd s := by
      apply hs.odd_of_ne_two
      rintro rfl
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      rw [pow_succ] at hmOdd
      obtain ⟨t,ht⟩ := hmOdd
      omega
    exact h1 p s e r hp hp17 hs hdiff hsOdd heOdd he hr eqn
  · exact h2 p m r hp hp17 hm1 hmOdd hnSq hpow hr eqn

end OMA.R_oeis_a348511_R1_H3_R1
