import OMAReductions.R_oeis_a191363_R1

-- Reduction oeis-a191363.R1.H1.R2 of step oeis-a191363.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a191363_R1_H1_R2

open ArithmeticFunction

/-- An odd deficient cofactor cannot give a coprime odd prime by exact division. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m →
    let d := 2 * m - sigma 1 m
    let p := (sigma 1 m + 2) / d
    0 < d → p.Prime → Odd p → Nat.Coprime p m → ¬ d ∣ sigma 1 m + 2

/-- The cofactor equations for an odd exponent at least three in a powerful number. -/
def H2 : Prop :=
  ∀ m p e k : ℕ, 1 < m → Odd m → p.Prime → Odd p → Nat.Coprime p m →
    (∀ q : ℕ, q.Prime → q ∣ m → q ^ 2 ∣ m) →
    3 ≤ e → Odd e → 0 < k →
    let d := 2 * m - sigma 1 m
    d = 2 + k * (∑ i ∈ Finset.range e, p ^ i) → 2 * m ≠ d * p + k

private lemma geom_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (p ^ n) from hp.pow)]
      omega

private lemma exists_odd_prime_exponent {u : ℕ} (hu : u ≠ 0) (ho : Odd u)
    (hs : (sigma 1 u) % 2 = 0) :
    ∃ p : ℕ, p.Prime ∧ Odd (u.factorization p) := by
  by_contra! h
  have hprod : Odd (∏ p ∈ u.primeFactors, ∑ i ∈ Finset.range (u.factorization p + 1), p ^ i) := by
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro p hp
    obtain ⟨hpp, hpu, _⟩ := Nat.mem_primeFactors.mp hp
    have hpo : Odd p := hpp.odd_of_ne_two (fun he => ho.not_two_dvd_nat (he ▸ hpu))
    rw [Nat.odd_iff, geom_sum_mod_two hpo]
    have he := Nat.odd_iff.not.mp (h p hpp)
    omega
  rw [← Nat.sum_divisors hu, ← sigma_one_apply, Nat.odd_iff] at hprod
  omega

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1.H1 := by
  intro h1 h2 u hu ho hnpp heq
  have hu0 : u ≠ 0 := by omega
  have hsigma : (sigma 1 u) % 2 = 0 := by omega
  obtain ⟨p, hp, heOdd, hselect⟩ :
      ∃ p : ℕ, p.Prime ∧ Odd (u.factorization p) ∧
        ((∃ q : ℕ, q.Prime ∧ u.factorization q = 1) → u.factorization p = 1) := by
    by_cases hsingle : ∃ q : ℕ, q.Prime ∧ u.factorization q = 1
    · obtain ⟨p, hp, he⟩ := hsingle
      exact ⟨p, hp, he ▸ odd_one, fun _ => he⟩
    · obtain ⟨p, hp, he⟩ := exists_odd_prime_exponent hu0 ho hsigma
      exact ⟨p, hp, he, fun h => (hsingle h).elim⟩
  let e := u.factorization p
  let m := ordCompl[p] u
  have hepos : 0 < e := by
    change Odd e at heOdd
    exact heOdd.pos
  have hfac : p ^ e * m = u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hu0
  have hm : 1 < m := by
    have hmpos : 0 < m := Nat.ordCompl_pos p hu0
    by_contra! h
    have hm1 : m = 1 := by omega
    exact hnpp ⟨p, e, hp, hepos, by simpa [hm1] using hfac.symm⟩
  have hodd := Nat.odd_mul.mp (hfac.symm ▸ ho)
  have hpu : p ∣ u :=
    hfac ▸ (dvd_pow_self p hepos.ne').trans (dvd_mul_right (p ^ e) m)
  have hpo : Odd p := hp.odd_of_ne_two (fun he => ho.not_two_dvd_nat (he ▸ hpu))
  rw [← hfac, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e),
    sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at heq
  let s := ∑ i ∈ Finset.range e, p ^ i
  change (s + p ^ e) * sigma 1 m + 2 = 2 * (p ^ e * m) at heq
  have hdef : sigma 1 m < 2 * m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (p ^ e) h
    nlinarith only [heq, hle, Nat.zero_le (s * sigma 1 m)]
  let d := 2 * m - sigma 1 m
  have hdpos : 0 < d := by dsimp [d]; omega
  have hd : d + sigma 1 m = 2 * m := by dsimp [d]; omega
  have hds : d * p ^ e = s * sigma 1 m + 2 := by
    nlinarith only [heq, congrArg (fun x => x * p ^ e) hd]
  by_cases he1 : e = 1
  · have hs1 : s = 1 := by simp [s, he1]
    have hlinear : d * p = sigma 1 m + 2 := by simpa [he1, hs1] using hds
    have hquot : (sigma 1 m + 2) / d = p := by
      rw [← hlinear, Nat.mul_div_cancel_left _ hdpos]
    exact h1 m hm hodd.2 hdpos (hquot.symm ▸ hp) (hquot.symm ▸ hpo)
      (hquot.symm ▸ hcop) ⟨p, hlinear.symm⟩
  · have he3 : 3 ≤ e := by
      have h := Nat.odd_iff.mp (show Odd e from heOdd)
      omega
    have hm_pow : ∀ q : ℕ, q.Prime → q ∣ m → q ^ 2 ∣ m := by
      intro q hq hqm
      have hqp : q ≠ p := by
        rintro rfl
        exact hp.coprime_iff_not_dvd.mp hcop hqm
      have hqu : q ∣ u := hqm.trans (Nat.ordCompl_dvd u p)
      have hqpos := (hq.dvd_iff_one_le_factorization hu0).mp hqu
      have hq1 : u.factorization q ≠ 1 := fun h => he1 (hselect ⟨q, hq, h⟩)
      apply (hq.pow_dvd_iff_le_factorization (show m ≠ 0 by omega)).mpr
      change 2 ≤ (ordCompl[p] u).factorization q
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hqp]
      omega
    have hs : 1 < s := by
      have hsum : (∑ i ∈ Finset.range 2, p ^ i) ≤ s :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      simp [Finset.sum_range_succ] at hsum
      have := hp.two_le
      omega
    have hpred : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    have hgeom := geom_sum_mul_add (p - 1) e
    rw [hpred] at hgeom
    change s * (p - 1) + 1 = p ^ e at hgeom
    have hgeom' : p ^ e + s = p * s + 1 := by
      nlinarith only [hgeom, congrArg (fun x => s * x) hpred]
    have hrel : (d * p) * s + d = (2 * m) * s + 2 := by
      nlinarith only [hds, congrArg (fun x => d * x) hgeom', congrArg (fun x => x * s) hd]
    have hlt : d * p < 2 * m := by
      by_contra! hge
      have hequal : 2 * m = d * p := by
        by_contra! hne
        have hle := Nat.mul_le_mul_right s (show 2 * m + 1 ≤ d * p by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      have hd2 : d = 2 := by rw [hequal] at hrel; omega
      have hmp : m = p := by rw [hd2] at hequal; omega
      exact hp.coprime_iff_not_dvd.mp hcop (hmp.symm ▸ dvd_refl p)
    let k := 2 * m - d * p
    have hkpos : 0 < k := by dsimp [k]; omega
    have hk : 2 * m = d * p + k := by dsimp [k]; omega
    have hdk : d = 2 + k * s := by
      have hks := congrArg (fun x => x * s) hk
      change (2 * m) * s = (d * p + k) * s at hks
      rw [Nat.add_mul] at hks
      omega
    exact h2 m p e k hm hodd.2 hp hpo hcop hm_pow he3 heOdd hkpos hdk hk

end OMA.R_oeis_a191363_R1_H1_R2
