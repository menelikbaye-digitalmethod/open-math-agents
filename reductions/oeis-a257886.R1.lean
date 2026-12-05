import OMAStatements.S_oeis_a257886

namespace OMA.R_oeis_a257886_R1

open OMA.S_oeis_a257886

/-- A short interval containing a prime after the factorial quotient. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → ¬ (f n + 1).Prime →
  ∃ t : ℕ, 0 < t ∧ t < (n+1)^3 ∧ (f n + t).Prime

/-- A prime at a rough semiprime offset in this window is beaten by an earlier prime. -/
def H2 : Prop := ∀ n p q : ℕ, 8 ≤ n → ¬ (f n + 1).Prime →
  p.Prime → q.Prime → n < p → p ≤ q → p*q < (n+1)^3 → (f n + p*q).Prime →
  ∃ t : ℕ, 0 < t ∧ t < p*q ∧ (f n + t).Prime

lemma small_primes_dvd {n p : ℕ} (hn : 8 ≤ n) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ f n := by
  let h := n/2
  let t := n-h
  have ht : 4 ≤ t := by dsimp [t,h]; omega
  have hsplit : h.factorial*t.factorial ∣ n.factorial :=
    Nat.factorial_mul_factorial_dvd_factorial (Nat.div_le_self n 2)
  have htwo : 2 ∣ t.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hden : 2*h.factorial ∣ n.factorial := by
    rw [mul_comm 2]
    exact (Nat.mul_dvd_mul_left _ htwo).trans hsplit
  change p ∣ n.factorial / (2*h.factorial)
  by_cases hl : p ≤ t
  · have hdp : 2*p ∣ t.factorial := by
      by_cases he : p=2
      · subst p
        exact Nat.dvd_factorial (by decide) (by omega)
      · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr fun d =>
          he ((hp.eq_one_or_self_of_dvd 2 d).resolve_left (by decide)).symm)
        exact cop.mul_dvd_of_dvd_of_dvd htwo (Nat.dvd_factorial hp.pos hl)
    apply (Nat.dvd_div_iff_mul_dvd hden).mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (Nat.mul_dvd_mul_left h.factorial hdp).trans hsplit
  · have ph : ¬ p ∣ h.factorial := fun d => by
      have := hp.dvd_factorial.mp d
      dsimp [t,h] at *
      omega
    have p2 : ¬ p ∣ 2 := fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    have pd : p ∣ n.factorial / (2*h.factorial) * (2*h.factorial) := by
      rw [Nat.div_mul_cancel hden]
      exact Nat.dvd_factorial hp.pos hpn
    exact (hp.dvd_mul.mp pd).resolve_right (fun d => (hp.dvd_mul.mp d).elim p2 ph)

/-- An integer with no prime factor at most n is prime or semiprime below the cube. -/
lemma rough_composite {n m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hsize : m < (n+1)^3)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → n < p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ q ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd _
  obtain ⟨q, he⟩ := hpd
  have hq1 : q ≠ 1 := by
    rintro rfl
    simp only [mul_one] at he
    exact hc (he ▸ hp)
  have hq0 : 0 < q := by
    by_contra! hz
    have h := Nat.eq_zero_of_le_zero hz
    simp [h] at he
    omega
  have hqfac : q.minFac ∣ m := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hleast : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le hqfac
  have hnp := rough p hp (Nat.minFac_dvd _)
  have hq : q.Prime := by
    by_contra hnq
    have hs := Nat.minFac_sq_le_self hq0 hnq
    have lower : (n+1)^2 ≤ q.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    have hcub := Nat.mul_le_mul (show n+1 ≤ p by omega) (lower.trans hs)
    rw [← he] at hcub
    nlinarith only [hcub,hsize]
  exact ⟨p,q,hp,hq,hnp,hleast.trans (Nat.minFac_le hq0),he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257886.main := by
  intro gap race n m hn least
  obtain ⟨hm,hprime⟩ := least.1
  change 0 < m at hm
  change (f n+m).Prime at hprime
  by_cases hn8 : 8 ≤ n
  swap
  · have test : (f n+1).Prime ∨ (f n+2).Prime := by
      interval_cases n <;> norm_num [f,Nat.factorial]
    have bound : m ≤ 2 := by
      rcases test with ha | hb
      · exact (least.2 (show 1 ∈ _ from ⟨by decide,ha⟩)).trans (by decide)
      · exact least.2 (show 2 ∈ _ from ⟨by decide,hb⟩)
    interval_cases m <;> decide
  by_cases one : (f n+1).Prime
  · have := least.2 (show 1 ∈ _ from ⟨by decide,one⟩)
    exact Or.inl (by omega)
  obtain ⟨t,ht,htb,htp⟩ := gap n hn8 one
  have hsmall := (least.2 (show t ∈ _ from ⟨ht,htp⟩)).trans_lt htb
  by_contra! fail
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : n < p := by
    by_contra! hle
    have hf := small_primes_dvd hn8 hp hle
    have he := (hprime.eq_one_or_self_of_dvd p (dvd_add hf hd)).resolve_left hp.ne_one
    have hpos : 0 < f n := by
      let h := n/2
      have d : h.factorial*2 ∣ n.factorial :=
        (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by decide : 0<2)
          (show 2 ≤ n-h by dsimp [h]; omega))).trans
          (Nat.factorial_mul_factorial_dvd_factorial (Nat.div_le_self n 2))
      apply Nat.div_pos _ (by positivity)
      rw [mul_comm]
      exact Nat.le_of_dvd (Nat.factorial_pos _) d
    have := Nat.le_of_dvd hm hd
    omega
  obtain ⟨p,q,hp,hq,hnp,hpq,he⟩ := rough_composite (by omega) fail.2 hsmall rough
  rw [he] at hprime hsmall
  obtain ⟨u,hu,hult,hup⟩ := race n p q hn8 one hp hq hnp hpq hsmall hprime
  have := least.2 (show u ∈ _ from ⟨hu,hup⟩)
  omega

end OMA.R_oeis_a257886_R1
