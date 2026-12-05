import OMAStatements.S_oeis_a160595

/-!
# Reduction of A160595 (Ordowski's conjecture on the numerator of phi(n)/(n-1))

Write `g = gcd(phi(n), n - 1)`. The numerator of `phi(n)/(n-1)` is `phi(n)/g`, so it is at
most `2` exactly when `phi(n)` divides `2(n-1)`. We show that no composite `n > 6` with
`phi(n) ∣ 2(n-1)` is even or divisible by the square of a prime:

* a square `p^2 ∣ n` gives `p ∣ phi(n) ∣ 2(n-1)` with `p ∣ n`, so `p = 2`;
* for even `n`, `n - 1` is odd, so `4 ∤ phi(n)`; this forces `n = 2p` with `p` prime, and then
  `p - 1 ∣ 2(2p-1)` gives `p ≤ 3`.

What remains is odd squarefree composite `n`: the Lehmer case `phi(n) ∣ n - 1` (H1) and
the case `phi(n) ∣ 2(n-1)`, `phi(n) ∤ n - 1` (H2).
-/

namespace OMA.R_oeis_a160595_R1

/-- Lehmer's totient problem for odd squarefree composites. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    ¬ Nat.totient n ∣ n - 1

/-- The remaining Ordowski case for odd squarefree composites. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    ¬ Nat.totient n ∣ n - 1 → ¬ Nat.totient n ∣ 2 * (n - 1)

theorem num_eq (x y : ℕ) (hy : 0 < y) :
    ((x : ℚ) / (y : ℚ)).num = ((x / Nat.gcd x y : ℕ) : ℤ) := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hyq : 0 < y / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hq : (x : ℚ) / (y : ℚ) =
      (((x / Nat.gcd x y : ℕ) : ℤ) : ℚ) / (((y / Nat.gcd x y : ℕ) : ℤ) : ℚ) := by
    have hg' : ((Nat.gcd x y : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left x y) hg',
      Nat.cast_div (Nat.gcd_dvd_right x y) hg', div_div_div_cancel_right₀ hg']
  rw [hq]
  refine Rat.num_div_eq_of_coprime (by exact_mod_cast hyq) ?_
  rw [Int.natAbs_natCast, Int.natAbs_natCast]
  exact hcop

/-- A square factor `p^2` of `n` with `phi(n) ∣ 2(n-1)` forces `p = 2`. -/
theorem sq_case (n p : ℕ) (hn : 1 < n) (hp : p.Prime) (hpp : p * p ∣ n)
    (hd : Nat.totient n ∣ 2 * (n - 1)) : p = 2 := by
  have h1 : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd (by rwa [sq])
  rw [Nat.totient_prime_pow hp (by norm_num), show 2 - 1 = 1 from rfl, pow_one] at h1
  have hpd : p ∣ 2 * (n - 1) := (Dvd.intro _ rfl).trans (h1.trans hd)
  have hpn : p ∣ n := (Dvd.intro _ rfl).trans hpp
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
  · exfalso
    have : p ∣ n - (n - 1) := Nat.dvd_sub hpn h
    rw [show n - (n - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem even_case (n : ℕ) (hn : 6 < n) (he : Even n)
    (hd : Nat.totient n ∣ 2 * (n - 1)) : False := by
  have h4 : ¬ 4 ∣ Nat.totient n := by
    intro h
    obtain ⟨k, hk⟩ := h.trans hd
    obtain ⟨j, hj⟩ := he
    omega
  obtain ⟨j, hj⟩ := he
  by_cases h4n : 4 ∣ n
  · by_cases h8 : 8 ∣ n
    · apply h4
      have := Nat.totient_dvd_of_dvd h8
      rwa [show Nat.totient 8 = 4 by decide] at this
    · obtain ⟨m, hm⟩ := h4n
      have hmo : Odd m := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | h
        · exact absurd ⟨t, by omega⟩ h8
        · exact h
      have hm1 : m ≠ 1 := by omega
      have hp := Nat.minFac_prime hm1
      have hpm : m.minFac ∣ m := Nat.minFac_dvd m
      have hpodd : Odd m.minFac := Odd.of_dvd_nat hmo hpm
      have hcop : Nat.Coprime 4 m.minFac := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2
          ((Nat.coprime_primes Nat.prime_two hp).mpr (by rintro h; rw [← h] at hpodd; exact absurd hpodd (by decide)))
      have hdiv : 4 * m.minFac ∣ n := hm ▸ Nat.mul_dvd_mul_left 4 hpm
      have ht := Nat.totient_dvd_of_dvd hdiv
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, show Nat.totient 4 = 2 by decide] at ht
      apply h4
      obtain ⟨s, hs⟩ := hpodd
      refine dvd_trans ⟨s, ?_⟩ ht
      rw [hs]; omega
  · have hm : n = 2 * j := by omega
    have hjo : Odd j := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | h
      · exact absurd ⟨t, by omega⟩ h4n
      · exact h
    have hj1 : j ≠ 1 := by omega
    have hp := Nat.minFac_prime hj1
    have hpm : j.minFac ∣ j := Nat.minFac_dvd j
    generalize j.minFac = p at hp hpm
    have hpodd : Odd p := Odd.of_dvd_nat hjo hpm
    have hp2 : p ≠ 2 := by rintro rfl; exact absurd hpodd (by decide)
    obtain ⟨r, hr⟩ := hpm
    by_cases hr1 : r = 1
    · rw [hr1, mul_one] at hr
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
      rw [hm, hr, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_two, one_mul] at hd
      have hp3 : 3 < p := by omega
      have h2 : p - 1 ∣ 2 := by
        have e : 2 * (2 * p - 1) = 4 * (p - 1) + 2 := by omega
        rw [e] at hd
        exact (Nat.dvd_add_right (Dvd.intro_left 4 rfl)).mp hd
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hro : Odd r := Odd.of_dvd_nat hjo (Dvd.intro_left _ hr.symm)
      have hq := Nat.minFac_prime hr1
      have hqr : r.minFac ∣ r := Nat.minFac_dvd r
      generalize r.minFac = q at hq hqr
      have hqodd : Odd q := Odd.of_dvd_nat hro hqr
      have hdiv : p * q ∣ n := by
        rw [hm, hr]
        exact Dvd.dvd.mul_left (Nat.mul_dvd_mul_left p hqr) 2
      by_cases hpq : q = p
      · subst hpq
        exact hp2 (sq_case n _ (by omega) hp hdiv hd)
      · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hpq)
        have ht := Nat.totient_dvd_of_dvd hdiv
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at ht
        apply h4
        obtain ⟨s, hs⟩ := hpodd
        obtain ⟨u, hu⟩ := hqodd
        refine dvd_trans ⟨s * u, ?_⟩ ht
        rw [hs, hu]
        simp only [Nat.add_sub_cancel]
        ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160595.main := by
  intro h1 h2 n hn hnp
  have key : ¬ Nat.totient n ∣ 2 * (n - 1) := by
    intro hd
    rcases Nat.even_or_odd n with he | ho
    · exact even_case n hn he hd
    · by_cases hsq : Squarefree n
      · by_cases hl : Nat.totient n ∣ n - 1
        · exact h1 n (by omega) ho hsq hnp hl
        · exact h2 n (by omega) ho hsq hnp hl hd
      · rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        obtain ⟨p, hp, hpp⟩ := hsq
        have := sq_case n p (by omega) hp hpp hd
        subst this
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Dvd.intro _ rfl).trans hpp))
  unfold OMA.S_oeis_a160595.a
  have hcast : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast, num_eq _ _ (by omega)]
  have hg : 0 < Nat.gcd (Nat.totient n) (n - 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have htp : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  by_contra hle
  push Not at hle
  have hle' : Nat.totient n / Nat.gcd (Nat.totient n) (n - 1) ≤ 2 := by exact_mod_cast hle
  apply key
  have hfac : Nat.totient n = Nat.totient n / Nat.gcd (Nat.totient n) (n - 1) *
      Nat.gcd (Nat.totient n) (n - 1) :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hgd : Nat.gcd (Nat.totient n) (n - 1) ∣ n - 1 := Nat.gcd_dvd_right _ _
  set g := Nat.gcd (Nat.totient n) (n - 1)
  set x := Nat.totient n / g
  rw [hfac]
  interval_cases x
  · omega
  · simpa using Dvd.dvd.mul_left hgd 2
  · exact Nat.mul_dvd_mul_left 2 hgd

end OMA.R_oeis_a160595_R1
