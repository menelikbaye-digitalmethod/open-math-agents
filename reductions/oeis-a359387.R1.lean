import OMAStatements.S_oeis_a359387

-- Reduction oeis-a359387.R1 of A359387: Primes p such that the smallest prime factor of (2^(p-1)-1)/(3*p) is greater than p.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a359387_R1

private lemma prime_dvd_fermat {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) :
    r ∣ 2 ^ (r - 1) - 1 :=
  Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hr
    (hr.coprime_iff_not_dvd.mpr (fun h => Nat.not_le_of_gt hr2
      (Nat.le_of_dvd (by decide) h))).symm)

private lemma small_prime_factor {q r : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hr : r.Prime) (hrlt : r < 2 * q + 1)
    (hd : r ∣ 2 ^ (2 * q) - 1) : r = 3 := by
  have hx : 1 ≤ (2 : ℕ) ^ (2 * q) := Nat.one_le_pow _ _ (by decide)
  have hr2 : 2 < r := by
    refine lt_of_le_of_ne hr.two_le ?_
    intro he
    subst r
    have htwo : 2 ∣ (2 : ℕ) ^ (2 * q) := dvd_pow_self _ (by omega)
    have h := Nat.dvd_sub htwo hd
    rw [show 2 ^ (2 * q) - (2 ^ (2 * q) - 1) = 1 by omega] at h
    norm_num at h
  have hqnot : ¬ q ∣ r - 1 := by
    rintro ⟨k, hk⟩
    have hlt : q * k < q * 2 := by omega
    have hklt : k < 2 := by
      by_contra! h
      exact (not_le_of_gt hlt) (Nat.mul_le_mul_left q h)
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    have hrodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
    interval_cases k <;> omega
  have hg : (Nat.gcd (2 * q) (r - 1)) ∣ 2 :=
    ((hq.coprime_iff_not_dvd.mpr hqnot).coprime_dvd_right
      (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have hgd := Nat.dvd_gcd hd (prime_dvd_fermat hr hr2)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hgd
  have hd3 : r ∣ 3 := by
    have h := hgd.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hg)
    norm_num at h
    exact h
  exact le_antisymm (Nat.le_of_dvd (by decide) hd3) (by omega)

private lemma quotient_large {q : ℕ} (hq3 : 3 < q) :
    1 < (2 ^ (2 * q) - 1) / (3 * (2 * q + 1)) := by
  have hOne : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have hSixteen : 16 ≤ 2 ^ q := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
  have hLarge : 16 * (q + 1) ≤ 2 ^ (2 * q) := by
    rw [Nat.mul_comm 2 q, pow_mul, pow_two]
    exact Nat.mul_le_mul hSixteen hOne
  change 2 ≤ (2 ^ (2 * q) - 1) / (3 * (2 * q + 1))
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)

private lemma nine_not_dvd {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    ¬ 9 ∣ 2 ^ (2 * q) - 1 := by
  intro hd
  have hpos : 1 ≤ 2 ^ (2 * q) := Nat.one_le_pow _ _ (by decide)
  have hzero := (ZMod.natCast_eq_zero_iff (2 ^ (2 * q) - 1) 9).2 hd
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hzero
  have h4 : (4 : ZMod 9) ^ q = 1 := by
    simpa only [pow_mul, show (2 : ZMod 9) ^ 2 = 4 by decide] using hzero
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord : orderOf (4 : ZMod 9) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hdiv : orderOf (4 : ZMod 9) ∣ q := orderOf_dvd_iff_pow_eq_one.mpr h4
  rw [hord] at hdiv
  have he := (Nat.Prime.dvd_iff_eq hq (by decide : 3 ≠ 1)).1 hdiv
  omega

private theorem safe_non_wieferich {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hp : (2 * q + 1).Prime) (hw : ¬ (2 * q + 1) ^ 2 ∣ 2 ^ (2 * q) - 1) :
    OMA.S_oeis_a359387.T (2 * q + 1) := by
  have hsub : (2 * q + 1) - 1 = 2 * q := by omega
  refine ⟨hp, ?_⟩
  rw [hsub]
  let p := 2 * q + 1
  let m := (2 ^ (2 * q) - 1) / (3 * p)
  change p < m.minFac
  have hm : 1 < m := quotient_large hq3
  have h3 : 3 ∣ 2 ^ (2 * q) - 1 := by
    have h := Nat.pow_sub_one_dvd_pow_sub_one (x := 2)
      (show 2 ∣ 2 * q by exact dvd_mul_right _ _)
    norm_num at h
    exact h
  have hp' : p ∣ 2 ^ (2 * q) - 1 := by
    simpa only [hsub] using prime_dvd_fermat hp (by omega)
  have h3p : 3 * p ∣ 2 ^ (2 * q) - 1 :=
    (hp.coprime_iff_not_dvd.mpr (fun h => Nat.not_le_of_gt (by omega)
      (Nat.le_of_dvd (by decide) h))).symm.mul_dvd_of_dvd_of_dvd h3 hp'
  by_contra! hle
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime hm.ne'
  have hd : r * (3 * p) ∣ 2 ^ (2 * q) - 1 := by
    rw [Nat.mul_comm r (3 * p)]
    exact (Nat.dvd_div_iff_mul_dvd h3p).mp (Nat.minFac_dvd m)
  rcases lt_or_eq_of_le hle with hlt | he
  · have he3 : r = 3 := small_prime_factor hq hq3 hr hlt
      ((dvd_mul_right r (3 * p)).trans hd)
    exact nine_not_dvd hq hq3 ((show 9 ∣ r * (3 * p) by
      rw [he3]
      exact ⟨p, by ring⟩).trans hd)
  · exact hw ((show p ^ 2 ∣ r * (3 * p) by
      change r = p at he
      rw [he]
      exact ⟨3, by ring⟩).trans hd)

/-- Infinitely many primes are one more than twice a prime exceeding three. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ p = 2 * q + 1}

/-- Only finitely many safe primes are Wieferich to base two. -/
def H2 : Prop :=
  Set.Finite {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ p = 2 * q + 1 ∧
    p ^ 2 ∣ 2 ^ (p - 1) - 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359387.main := by
  intro h1 h2
  apply (h1.sdiff h2).mono
  rintro p ⟨⟨hp, q, hq, hq3, rfl⟩, hn⟩
  apply safe_non_wieferich hq hq3 hp
  intro hw
  exact hn ⟨hp, q, hq, hq3, rfl, by simpa only [Nat.add_sub_cancel] using hw⟩

end OMA.R_oeis_a359387_R1
