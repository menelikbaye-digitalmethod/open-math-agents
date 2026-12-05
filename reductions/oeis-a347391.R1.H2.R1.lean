import OMAReductions.R_oeis_a347391_R1
import Mathlib

-- Reduction oeis-a347391.R1.H2.R1 of step oeis-a347391.R1.H2
-- Credit: @parton69 (Codex, gpt-6).
-- Prior work: @Air-crypto's Doudna lemmas from PR #175414.

/-!
# Even terms of A347391 with a nonsquarefree odd core

Prime shifts preserve distinct prime powers along a Doudna path. For an
even candidate with odd core p^a, the successor of p at the sibling
therefore supplies a prime r > p with r^a dividing the divisor sum.
That power exceeds the divisor sum of p^a alone, so r must divide the
divisor sum of the 2-part. Size bounds leave four explicit cases for
the 2-part and r. Comparing powers excludes all four when a ≥ 2.

For the other candidates, a 2-adic exponent of at least eight forces
the odd core's divisor sum to exceed three times the core, which
requires at least eight distinct odd primes.

Source: https://oeis.org/A347391
-/

namespace OMA.R_oeis_a347391_R1_H2_R1

open ArithmeticFunction Finset OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1

private theorem sigma_prime_power_mul_sub_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) * (p - 1) = p ^ (a+1) - 1 := by
  rw [sigma_apply_prime_pow hp]
  simpa using geom_sum_mul_of_one_le hp.one_le (a+1)

private theorem next_prime_monotone {p q : ℕ} (h : p ≤ q) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤
      Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.add_le_add_right (Nat.count_monotone (p := Nat.Prime) h) 1)

private theorem next_prime_pow_dvd_shift {x p a : ℕ} (hx : x ≠ 0) (hp : p.Prime)
    (hapos : 0 < a) (hd : p^a ∣ x) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)^a ∣ A003961 x := by
  have ha := (hp.pow_dvd_iff_le_factorization hx).mp hd
  have hpx : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hapos.ne').trans hd, hx⟩
  rw [shift_prod]
  exact (pow_dvd_pow _ ha).trans (Finset.dvd_prod_of_mem _ hpx)

private theorem shift_prime_pow_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    A003961 (p^a) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^a := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

private theorem sigma_prime_power_le_three_halves {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (a : ℕ) : 2 * sigma 1 (p^a) ≤ 3 * p^a := by
  have h := sigma_prime_power_mul_sub_one hp a
  have hp1 : 0 < p-1 := by omega
  apply Nat.le_of_mul_le_mul_right (c := p-1) ?_ hp1
  calc
    (2 * sigma 1 (p^a))*(p-1) = 2*(sigma 1 (p^a)*(p-1)) := mul_assoc _ _ _
    _ = 2*(p^(a+1)-1) := by rw [h]
    _ ≤ 2*p^(a+1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = 2*p*(p^a) := by rw [pow_succ']; ring
    _ ≤ (3*(p-1))*(p^a) := Nat.mul_le_mul_right _ (by omega)
    _ = (3*p^a)*(p-1) := by ring

private theorem shifted_power_lt_sigma_impossible {p r a : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : p+2 ≤ r) : sigma 1 (p^a) < r^a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hh : p*p ≤ r*(p-1) := by
    have hcomp := Nat.mul_le_mul_right (p-1) hr
    have hp2 := hp.two_le
    zify [hp.one_le] at *
    nlinarith
  have hlt : sigma 1 (p^t.succ)*(p-1) < r^t.succ*(p-1) := by
    rw [sigma_prime_power_mul_sub_one hp]
    calc
      p^(t.succ+1)-1 < p^(t.succ+1) := by have := pow_pos hp.pos (t.succ+1); omega
      _ = p^t*(p*p) := by rw [pow_succ, pow_succ p t]; ring
      _ ≤ r^t*(r*(p-1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hh
      _ = r^t.succ*(p-1) := by rw [pow_succ, mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hlt


private theorem next_prime_strict {p q : ℕ} (hp : p.Prime) (h : p < q) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) <
      Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) := by
  have hc := Nat.count_monotone (p := Nat.Prime) (Nat.succ_le_of_lt h)
  rw [Nat.count_succ_eq_succ_count_iff.mpr hp] at hc
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem descendant_pair_pow {j d u q e a : ℕ} (hu : u.Prime) (hq : q.Prime)
    (huq : u < q) (ha : 0 < a) (hd : u^e * q^a ∣ doudna (j/2^d)) :
    ∃ v r : ℕ, v.Prime ∧ r.Prime ∧ u ≤ v ∧ q ≤ r ∧ v < r ∧
      v^e*r^a ∣ doudna j := by
  induction d generalizing j with
  | zero => exact ⟨u,q,hu,hq,le_rfl,le_rfl,huq,by simpa using hd⟩
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hd
    obtain ⟨v,r,hv,hr,huv,hqr,hvr,hdiv⟩ := ih (j:=j/2) hd
    by_cases hj : j % 2 = 0
    · have hje : j = 2*(j/2) := by omega
      have hshift : doudna j = A003961 (doudna (j/2)) := by
        conv_lhs => rw [hje]
        rw [doudna_even]
      rw [hshift]
      let V := Nat.nth Nat.Prime (Nat.count Nat.Prime v + 1)
      let R := Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1)
      have hdV : V^e ∣ A003961 (doudna (j/2)) := by
        rcases eq_or_ne e 0 with rfl | he
        · simp
        · exact next_prime_pow_dvd_shift (doudna_pos _).ne' hv (Nat.pos_of_ne_zero he)
            ((dvd_mul_right _ _).trans hdiv)
      have hdR : R^a ∣ A003961 (doudna (j/2)) :=
        next_prime_pow_dvd_shift (doudna_pos _).ne' hr ha ((dvd_mul_left _ _).trans hdiv)
      have hVR : V < R := next_prime_strict hv hvr
      have hcp := ((Nat.coprime_primes (nextPrime_prime v) (nextPrime_prime r)).mpr hVR.ne).pow_left e
      exact ⟨V,R,nextPrime_prime v,nextPrime_prime r,huv.trans (lt_nextPrime hv).le,
        hqr.trans (lt_nextPrime hr).le,hVR,(hcp.pow_right a).mul_dvd_of_dvd_of_dvd hdV hdR⟩
    · have hje : j = 2*(j/2)+1 := by omega
      have hdouble : doudna j = 2*doudna (j/2) := by
        conv_lhs => rw [hje]
        rw [doudna_odd]
      rw [hdouble]
      exact ⟨v,r,hv,hr,huv,hqr,hvr,dvd_mul_of_dvd_right hdiv 2⟩

private theorem power_ratio_lt_from {p r L U a c : ℕ} (hp : p ≤ r) (hr : 0 < r)
    (hc : c ≤ a) (h : U*p^c < L*r^c) : U*p^a < L*r^a := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hc
  have h1 := Nat.mul_lt_mul_of_pos_right h (pow_pos hr t)
  calc
    _ = (U*p^c)*p^t := by rw [pow_add, mul_assoc]
    _ ≤ (U*p^c)*r^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ < (L*r^c)*r^t := h1
    _ = _ := by rw [pow_add, mul_assoc]

private theorem no_repeated_prime_power_core {k e p a : ℕ}
    (hk : k ∈ S) (hp : p.Prime) (hpodd : Odd p) (ha : 2 ≤ a)
    (heq : k = 2^(e+1)*p^a) : False := by
  obtain ⟨_,i,j,d,_,hki,hsj,hj⟩ := hk
  obtain ⟨hparent,hsib⟩ := even_parent (hki.trans heq)
  let Q := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  have hQ : Q.Prime := nextPrime_prime p
  have hQp : p < Q := lt_nextPrime hp
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpodd; omega
  have hancestor : doudna (j/2^d) = 3^e*Q^a := by
    rw [hj, hsib, hparent, shift_pow_two_mul (pow_ne_zero _ hp.ne_zero), shift_prime_pow_eq hp]
  have hdiv : 3^e*Q^a ∣ doudna (j/2^d) := by rw [hancestor]
  obtain ⟨v,r,_,hr,hv3,hQr,_,hpair⟩ := descendant_pair_pow
    Nat.prime_three hQ (by omega) (by omega : 0 < a) hdiv
  have hrp : p < r := hQp.trans_le hQr
  have hrt : p+2 ≤ r := by
    have := Nat.odd_iff.mp hpodd
    have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega : r ≠ 2))
    omega
  let M := 2^(e+2)-1
  have hphi : sigma 1 k = M*sigma 1 (p^a) := by
    have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    rw [heq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left _).pow_right _), sigma_two_pow]
  rw [hsj, hphi] at hpair
  have hsize : 3^e*r^a ≤ M*sigma 1 (p^a) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv3 _)).trans
      (Nat.le_of_dvd ((hphi ▸ hsj) ▸ doudna_pos j) hpair)
  have hratio : (2*3^e)*r^a ≤ (3*M)*p^a := calc
    _ = 2*(3^e*r^a) := mul_assoc _ _ _
    _ ≤ 2*(M*sigma 1 (p^a)) := Nat.mul_le_mul_left _ hsize
    _ = M*(2*sigma 1 (p^a)) := by ring
    _ ≤ M*(3*p^a) := Nat.mul_le_mul_left _ (sigma_prime_power_le_three_halves hp hp3 a)
    _ = _ := by ring
  have he : e < 5 := by
    have hX := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrp.le a)).trans hratio)
      (pow_pos hp.pos a)
    by_contra! h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have hbase := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    dsimp [M] at hX
    rw [pow_add, show 5+t+2 = 7+t by omega, pow_add] at hX
    have hpos : 0 < 2 ^ t := by positivity
    norm_num at hX
    omega
  have hrpow : r^a ∣ M*sigma 1 (p^a) := (dvd_mul_left _ _).trans hpair
  have hrM : r ∣ M := by
    by_contra h
    have hdiv := ((hr.coprime_iff_not_dvd.mpr h).pow_left a).dvd_of_dvd_mul_left hrpow
    exact (not_lt_of_ge (Nat.le_of_dvd
      (Nat.lt_of_lt_of_le (pow_pos hp.pos a) (by
        rw [sigma_apply_prime_pow hp]
        simpa using (Finset.single_le_sum (f := fun i : ℕ => p ^ i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (lt_add_one a))))) hdiv))
      (shifted_power_lt_sigma_impossible hp (by omega) hrt)
  have hr63 : r < 64 := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+2 ≤ 6 by omega)
    have hM0 : 0 < M := by
      have := one_lt_pow₀ (one_lt_two : (1:ℕ) < 2) (show e+2 ≠ 0 by omega)
      dsimp [M]
      omega
    have h := Nat.le_of_dvd hM0 hrM
    dsimp [M] at h
    omega
  have htable : ∀ t : Fin 5, ∀ q : Fin 64, q.val.Prime → 5 ≤ q.val →
      q.val ∣ 2^(t.val+2)-1 →
      t.val = 1 ∧ q.val = 7 ∨ t.val = 2 ∧ q.val = 5 ∨
      t.val = 3 ∧ q.val = 31 ∨ t.val = 4 ∧ q.val = 7 := by decide
  have hcases := htable ⟨e,he⟩ ⟨r,hr63⟩ hr (show 5 ≤ r by omega) hrM
  change e = 1 ∧ r = 7 ∨ e = 2 ∧ r = 5 ∨ e = 3 ∧ r = 31 ∨ e = 4 ∧ r = 7 at hcases
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hpcases : p = 3 ∨ p = 5 := by have := Nat.odd_iff.mp hpodd; omega
    rcases hpcases with rfl | rfl
    · exact (not_lt_of_ge hratio)
        (power_ratio_lt_from (p:=3) (r:=7) (L:=6) (U:=21) (c:=2)
          (by decide) (by decide) ha (by decide))
    · have hap : a < 4 := by
        by_contra! h
        exact (not_lt_of_ge hratio)
          (power_ratio_lt_from (p:=5) (r:=7) (L:=6) (U:=21) (c:=4)
            (by decide) (by decide) h (by decide))
      interval_cases a
      · have hv : sigma 1 (5^2) = 31 := by
          rw [sigma_apply_prime_pow (by decide : (5 : ℕ).Prime)]
          norm_num [Finset.sum_range_succ]
        rw [hv] at hrpow
        exact (by decide : ¬ (7 : ℕ)^2 ∣ 7*31) hrpow
      · have hv : sigma 1 (5^3) = 156 := by
          rw [sigma_apply_prime_pow (by decide : (5 : ℕ).Prime)]
          norm_num [Finset.sum_range_succ]
        rw [hv] at hrpow
        exact (by decide : ¬ (7 : ℕ)^3 ∣ 7*156) hrpow
  · have hpeq : p = 3 := by omega
    subst p
    exact (not_lt_of_ge hratio)
      (power_ratio_lt_from (p:=3) (r:=5) (L:=18) (U:=45) (c:=2)
        (by decide) (by decide) ha (by decide))
  · by_cases hp23 : p ≤ 23
    · have hsmall := Nat.mul_le_mul_left 93 (Nat.pow_le_pow_left hp23 a)
      have hf : 54*31^a ≤ 93*23^a := hratio.trans hsmall
      exact (not_lt_of_ge hf)
        (power_ratio_lt_from (p:=23) (r:=31) (L:=54) (U:=93) (c:=2)
          (by decide) (by decide) ha (by decide))
    · have hp29 : p = 29 := by
        have htab : ∀ t : Fin 30, t.val.Prime → 24 ≤ t.val → t.val = 29 := by decide
        exact htab ⟨p, by omega⟩ hp (show 24 ≤ p by omega)
      subst p
      have hs := sigma_prime_power_mul_sub_one hp a
      have hB : 756*31^a ≤ 899*29^a := calc
        _ = 28*(27*31^a) := by ring
        _ ≤ 28*(31*sigma 1 (29^a)) := Nat.mul_le_mul_left _ hsize
        _ = 31*(sigma 1 (29^a)*28) := by ring
        _ = 31*(29^(a+1)-1) := by rw [hs]
        _ ≤ 31*29^(a+1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = _ := by rw [pow_succ]; ring
      have ha2 : a = 2 := by
        by_contra! h
        exact (not_lt_of_ge hB)
          (power_ratio_lt_from (p:=29) (r:=31) (L:=756) (U:=899) (c:=3)
            (by decide) (by decide) (by omega) (by decide))
      subst a
      have hv : sigma 1 (29^2) = 871 := by
        rw [sigma_apply_prime_pow (by decide : (29 : ℕ).Prime)]
        norm_num [Finset.sum_range_succ]
      rw [hv] at hrpow
      exact (by decide : ¬ (31 : ℕ)^2 ∣ 31*871) hrpow
  · have hp5 : p ≤ 5 := by omega
    have hsmall := Nat.mul_le_mul_left 189 (Nat.pow_le_pow_left hp5 a)
    have hf : 162*7^a ≤ 189*5^a := hratio.trans hsmall
    exact (not_lt_of_ge hf)
      (power_ratio_lt_from (p:=5) (r:=7) (L:=162) (U:=189) (c:=2)
        (by decide) (by decide) ha (by decide))

private theorem even_high_exponent_abundancy {k e m : ℕ} (hk : k ∈ S) (hm : Odd m)
    (he : 7 ≤ e) (hkm : k = 2^(e+1)*m) :
    3*m < sigma 1 m := by
  obtain ⟨_,i,j,d,_,hki,hsj,hj⟩ := hk
  obtain ⟨hpar,hsib⟩ := even_parent (hki.trans hkm)
  have ha : doudna (j/2^d) = 3^e*A003961 m := by
    rw [hj, hsib, hpar, shift_pow_two_mul hm.pos.ne']
  have hs : sigma 1 k = (2^(e+2)-1)*sigma 1 m := by
    have hcop := (Nat.prime_two.coprime_iff_not_dvd).mpr hm.not_two_dvd_nat
    rw [hkm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hcop.pow_left _), sigma_two_pow]
  have hsize := (descendant_ge (j:=j) (d:=d))
  rw [ha, hsj, hs] at hsize
  by_contra! h
  have hB : 3^e*m ≤ (3*(2^(e+2)-1))*m := calc
    _ ≤ 3^e*A003961 m := Nat.mul_le_mul_left _ (shift_ge _ hm.pos.ne')
    _ ≤ _ := hsize.trans ((Nat.mul_le_mul_left _ h).trans_eq (by ring))
  have hX := Nat.le_of_mul_le_mul_right hB hm.pos
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  have hbase := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
  rw [pow_add] at hX
  rw [show 7+t+2 = 9+t by omega, pow_add] at hX
  have hp2 : 0 < 2^t := by positivity
  norm_num at hX
  omega

private theorem prime_power_sigma_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (∑ e ∈ Finset.range (a + 1), (p : ℚ) ^ e) ≤ (p : ℚ) ^ a * (p / ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h := geom_sum_mul (p : ℚ) (a + 1)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by linarith : 0 < (p : ℚ) - 1)).mpr
  rw [h, pow_succ]
  linarith

private theorem sigma_le_prime_ratios {k : ℕ} (hk : k ≠ 0) :
    (ArithmeticFunction.sigma 1 k : ℚ) ≤
      (k : ℚ) * ∏ p ∈ k.primeFactors, ((p : ℚ) / (p - 1)) := by
  have hkprod : (k : ℚ) = ∏ p ∈ k.primeFactors, (p : ℚ) ^ k.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hk
  have hs : (ArithmeticFunction.sigma 1 k : ℚ) =
      ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.range (k.factorization p + 1), (p : ℚ) ^ e := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
    push_cast
    simp
  rw [hs, hkprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity)
    (fun p hp => prime_power_sigma_le (Nat.prime_of_mem_primeFactors hp) _)

private theorem eight_of_abundancy {k : ℕ} (ho : Odd k)
    (ha : 3 * k ≤ ArithmeticFunction.sigma 1 k) : 8 ≤ k.primeFactors.card := by
  let E : Finset ℕ := {3, 5, 7, 11, 13, 17}
  let base : ℚ := 19 / 18
  let weight (p : ℕ) : ℚ :=
    if p ∈ E then (p : ℚ) / ((p : ℚ) - 1) / base else 1
  have hbase : 1 ≤ base := by norm_num [base]
  have hw (p : ℕ) : 1 ≤ weight p := by
    by_cases h : p ∈ E
    · simp [E] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, base, E]
    · simp [weight, h]
  have hrat (p : ℕ) (hp : p ∈ k.primeFactors) :
      (p : ℚ) / ((p : ℚ) - 1) ≤ weight p * base := by
    by_cases h : p ∈ E
    · simp only [weight, h, if_true]
      rw [div_mul_cancel₀ _ (by norm_num [base])]
    · simp only [weight, h, if_false, one_mul]
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp19 : 19 ≤ p := by
        by_contra! hsmall
        have htable : ∀ t : Fin 19, t.val.Prime → t.val ≠ 2 → t.val ∈ E := by decide
        exact h (htable ⟨p, hsmall⟩ hprime hne)
      have hp19' : (19 : ℚ) ≤ p := by exact_mod_cast hp19
      apply (div_le_iff₀ (by linarith : 0 < (p : ℚ) - 1)).mpr
      dsimp [base]
      linarith
  have hwprod : (∏ p ∈ k.primeFactors, weight p) ≤ ∏ p ∈ E, weight p := by
    have himage : (∏ p ∈ k.primeFactors ∩ E, weight p) = ∏ p ∈ k.primeFactors, weight p := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hp hpnot
      have hpE : p ∉ E := fun h => hpnot (Finset.mem_inter.mpr ⟨hp, h⟩)
      simp [weight, hpE]
    rw [← himage]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => zero_le_one.trans (hw p)) (fun p _ _ => hw p)
  by_contra! hc
  have hr : (∏ p ∈ k.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) < 3 := calc
    _ ≤ ∏ p ∈ k.primeFactors, weight p * base :=
      Finset.prod_le_prod (fun p hp => by
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hp2' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
        exact div_nonneg (by positivity) (by linarith)) hrat
    _ = (∏ p ∈ k.primeFactors, weight p) * base ^ k.primeFactors.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (∏ p ∈ E, weight p) * base ^ 7 :=
      mul_le_mul hwprod (pow_le_pow_right₀ hbase (by omega))
        (pow_nonneg (zero_le_one.trans hbase) _)
        (Finset.prod_nonneg fun p _ => (zero_le_one.trans (hw p)))
    _ < 3 := by norm_num [E, weight, base, Finset.prod_insert]
  have hsig := sigma_le_prime_ratios ho.pos.ne'
  have hkq : (0 : ℚ) < k := by exact_mod_cast ho.pos
  have ha' : 3 * (k : ℚ) ≤ (ArithmeticFunction.sigma 1 k : ℚ) := by exact_mod_cast ha
  have hh := mul_lt_mul_of_pos_left hr hkq
  linarith



/-- The remaining terms whose 2-adic exponent is at most seven. -/
def H1 : Prop :=
  {k ∈ S | Even k ∧ ¬ Squarefree (ordCompl[2] k) ∧
    2 ≤ (ordCompl[2] k).primeFactors.card ∧ k.factorization 2 ≤ 7}.Finite

/-- At larger 2-adic exponents the odd core has abundancy above three. -/
def H2 : Prop :=
  {k ∈ S | Even k ∧ ¬ Squarefree (ordCompl[2] k) ∧
    8 ≤ (ordCompl[2] k).primeFactors.card ∧ 8 ≤ k.factorization 2 ∧
    3 * ordCompl[2] k < ArithmeticFunction.sigma 1 (ordCompl[2] k)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro k ⟨hk, hEven, hNS⟩
  let m := ordCompl[2] k
  let e := k.factorization 2 - 1
  have hNSm : ¬ Squarefree m := hNS
  have hk0 := hk.1.ne'
  have hePos := Nat.prime_two.factorization_pos_of_dvd hk0 (even_iff_two_dvd.mp hEven)
  have heq : e + 1 = k.factorization 2 := by dsimp [e]; omega
  have hkm : k = 2^(e+1)*m := by rw [heq, Nat.ordProj_mul_ordCompl_eq_self]
  have hm : Odd m := by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two hk0
    rw [Nat.dvd_iff_mod_eq_zero] at hh
    exact Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hcard : 2 ≤ m.primeFactors.card := by
    by_contra! h
    have hm1 : m ≠ 1 := fun h => hNSm (h.symm ▸ squarefree_one)
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by have := hm.pos; omega : 1 < m))
    have hpp := isPrimePow_iff_card_primeFactors_eq_one.mpr
      (show m.primeFactors.card = 1 by omega)
    obtain ⟨p,a,hp,ha,hEq⟩ := (isPrimePow_nat_iff m).mp hpp
    have hpo : Odd p := hp.odd_of_ne_two fun heTwo => by
      subst p
      apply hm.not_two_dvd_nat
      rw [← hEq]
      exact dvd_pow_self _ ha.ne' 
    have ha2 : 2 ≤ a := by
      by_contra! h
      have ha1 : a = 1 := by omega
      apply hNSm
      rw [← hEq, ha1, pow_one]
      exact hp.squarefree
    exact no_repeated_prime_power_core hk hp hpo ha2 (hkm.trans (by rw [hEq]))
  by_cases he : k.factorization 2 ≤ 7
  · exact Or.inl ⟨hk, hEven, hNS, hcard, he⟩
  · have hA := even_high_exponent_abundancy hk hm (by omega) hkm
    exact Or.inr ⟨hk, hEven, hNS, eight_of_abundancy hm hA.le, by omega, hA⟩

theorem remaining_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a347391_R1.H2 :=
  ⟨fun h => main h.1 h.2, fun h =>
    ⟨h.subset (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩),
      h.subset (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)⟩⟩

end OMA.R_oeis_a347391_R1_H2_R1
