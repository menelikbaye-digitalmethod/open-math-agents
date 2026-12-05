import OMAReductions.R_oeis_a395746_R1
import Mathlib

-- Step oeis-a395746.R1.H2 of the Left to Solve reduction tree for OEIS A395746.
-- Conjecture (Chai Wah Wu, OEIS A395746): for n > 1, n != 15, the gcd over 1 <= k < n of
--   C(2n, 2k) equals rad(n(2n - 1)) exactly when n and 2n - 1 are both prime powers.
--   https://oeis.org/A395746
-- Step H2 says no odd n with at least 3 distinct prime factors and 2n - 1 a prime power has,
--   for every prime p dividing n, some r >= 1 with p^(v_p(n)) * (p^r + 1) = 2n.
-- The proof never uses that 2n - 1 is a prime power. R1's other step, H1 (two prime factors), is
--   not touched here.
-- The parent reduction oeis-a395746.R1 is lettucrisp's.
-- Taken from Air-crypto's work (lefttosolve2/open-math-agents, Apache-2.0):
--   * the reduction oeis-a395746.R1.H2.R1 (open PR #144716, commit be4f36e): no factor 3, and
--     every prime factor other than the least is 1 mod 4. It leaves its own `H1` (every prime
--     factor 1 mod 4) and `H2` (least prime factor 3 mod 4), in namespace
--     `OMA.R_oeis_a395746_R1_H2_R1`; neither is the `H2` of R1 proved by this file;
--   * the proof of that `H2` (PR #147495, closed without merging), the first
--     `A395746LeastPrime` block and `A395746LeastPrime.least_case`.
--   Both are unchanged except: three long lines re-wrapped, the two import blocks merged, and the
--   second file's final theorem `OMA.solution` renamed `A395746LeastPrime.least_case`. Some
--   helper lemmas appear in both and are left duplicated.
-- New here (the second `A395746LeastPrime` block and the final `OMA.solution`): that reduction's
--   `H1`, the case where every prime factor is 1 mod 4. An integer F is built as a
--   Chinese-remainder sum whose weights are truncations of the power series of (1 + x)^(-2) at
--   x = p^r. F is 1 modulo n^2 and even, so F != 1, yet 1 - n^2 < F < n^2. This extends the sum
--   in the proof of step oeis-a265402.R1.H1.R1.H2, where n is squarefree and the weights are
--   (2n/p)^2. The new part uses Air-crypto's `cyclotomic_prime`, `no_prime_one_mod`,
--   `prime_mem_of_dvd_shift`, `pow_dvd_other`, `odd_prime_gt_two` and `Equations`.
-- Found and formalized with AI assistance.

/-!
# OEIS A395746, step R1.H2: no solution with three or more prime factors

`OMA.solution` proves `OMA.R_oeis_a395746_R1.H2`. The file has three parts: a reduction (no factor
3; every prime factor but the least is 1 modulo 4), the case where the least prime factor is 3
modulo 4, and the case where every prime factor is 1 modulo 4. The comment above says who wrote
which; each part starts with its own description.
-/

/-!
# Three-or-more-prime case of A395746 without a factor of three

For an odd integer satisfying the exponential system from the previous
reduction, any factor of three forces the distinct prime factors 5 and 29.
The congruence from 29 forces one more factor, 16493, whose residue modulo
five contradicts the system. The proof uses lifting of the exponent and
multiplicative orders. A divisor of the cyclotomic factor with order an odd
prime provides the obstruction to lifting through an exponent divisible by
that prime.

Independently, the least prime factor must have an even witness exponent:
an odd exponent would make half of that prime plus one a divisor with
smaller prime factors. Thus each larger prime factor is 1 modulo 4.

Original source: https://oeis.org/A395746
-/

namespace OMA.R_oeis_a395746_R1_H2_R1

open Finset

private theorem cyclotomic_prime {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 < b) (hpb : p ∣ b + 1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ b ^ p + 1 ∧ t % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨d, hd⟩ : b + 1 ∣ b ^ p + 1 := by
    simpa using hpo.nat_add_dvd_pow_add_pow b 1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, mul_zero] at hd; omega
  have hpn : ¬ p ∣ b := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hpb h)
  have hval := padicValNat.pow_add_pow (p := p) hpo
    (x := b) (y := 1) hpb hpn hpo
  simp only [one_pow, padicValNat_self, hd, padicValNat.mul (by omega : b + 1 ≠ 0) hd0] at hval
  have hdp : padicValNat p d = 1 := by omega
  have hbig : p < d := by
    have hpow : p * (b + 1) < b ^ p + 1 := by
      have hgen (k : ℕ) (hk : 3 ≤ k) : k * (b + 1) < b ^ k + 1 := by
        induction k, hk using Nat.le_induction with
        | base =>
          have h := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show 3 ≤ b by omega) 2)
          rw [← pow_succ] at h
          change 9 * b ≤ b ^ 3 at h
          omega
        | succ k hk ih =>
          rw [pow_succ, mul_comm (b ^ k)]
          have h₁ := Nat.mul_le_mul_right (b + 1) (show k + 1 ≤ b * k by
            exact (show k + 1 ≤ 2 * k by omega).trans
              (Nat.mul_le_mul_right k (by omega)))
          rw [mul_assoc] at h₁
          exact h₁.trans_lt (by
            have h₂ := Nat.mul_le_mul_left b (show k * (b + 1) ≤ b ^ k by omega)
            omega)
      exact hgen p (by omega)
    rw [hd, mul_comm p] at hpow
    exact Nat.lt_of_mul_lt_mul_left hpow
  have hx : ∃ t : ℕ, t.Prime ∧ t ∣ d ∧ t ≠ p := by
    by_contra! h
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := p) (fun {t} => h t)
    have hk₁ : d.primeFactorsList.length = 1 := by
      conv at hdp => lhs; arg 2; rw [hk]
      rwa [padicValNat.prime_pow] at hdp
    rw [hk₁, pow_one] at hk
    omega
  obtain ⟨t, ht, htd, htp⟩ := hx
  have htd' : t ∣ b ^ p + 1 := by rw [hd]; exact dvd_mul_of_dvd_right htd _
  let _ : Fact t.Prime := ⟨ht⟩
  let x : ZMod t := -(b : ZMod t)
  have hxpow : x ^ p = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (b ^ p + 1) t).mpr htd'
    push_cast at he
    change (-(b : ZMod t)) ^ p = 1
    rw [hpo.neg_pow]
    linear_combination -he
  have hgeom : ∑ i ∈ Finset.range p, (-(b : ℤ)) ^ i = (d : ℤ) := by
    have h := geom_sum_mul_neg (-(b : ℤ)) p
    rw [hpo.neg_pow] at h
    have hd' : (b : ℤ) ^ p + 1 = ((b : ℤ) + 1) * d := by exact_mod_cast hd
    apply mul_right_cancel₀ (show (b : ℤ) + 1 ≠ 0 by positivity)
    linear_combination h + hd'
  have hx1 : x ≠ 1 := by
    intro he
    have hgz := congrArg (fun z : ℤ => (z : ZMod t)) hgeom
    push_cast at hgz
    change (∑ i ∈ Finset.range p, x ^ i) = (d : ZMod t) at hgz
    simp [he, (ZMod.natCast_eq_zero_iff d t).mpr htd] at hgz
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp
      ((ZMod.natCast_eq_zero_iff p t).mp hgz))
  have horder : orderOf x = p := orderOf_eq_prime hxpow hx1
  have hne : x ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hxpow
    exact zero_ne_one hxpow
  have hdiv : p ∣ t - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨t, ht, htd', by
    obtain ⟨k, hk⟩ := hdiv
    have ht1 : t = 1 + p * k := by have := ht.two_le; omega
    rw [ht1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)⟩

private theorem transfer_power {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 2 < q) (hr : Odd r) (hqp : p ∣ q + 1)
    (hpow : p ^ a ∣ q ^ r + 1)
    (hforbid : ∀ t : ℕ, t.Prime → t ∣ q ^ r + 1 → t % p ≠ 1) :
    p ^ a ∣ q + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ q := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hqp h)
  have hnr : ¬ p ∣ r := by
    rintro ⟨k, hk⟩
    have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ hr)).2
    have hb : 2 < q ^ k := hq.trans_le (le_self_pow (by omega) hkodd.pos.ne')
    have hb₁ : p ∣ q ^ k + 1 := hqp.trans (by simpa using hkodd.nat_add_dvd_pow_add_pow q 1)
    obtain ⟨t, ht, htd, htm⟩ := cyclotomic_prime hp hp2 hb hb₁
    exact hforbid t ht (by simpa [hk, pow_mul, mul_comm p k] using htd) htm
  have hval := padicValNat.pow_add_pow (p := p)
      (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)))
    (x := q) (y := 1) hqp hnd hr
  rw [one_pow, padicValNat.eq_zero_of_not_dvd hnr, add_zero] at hval
  rw [hp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_def _ hp, ← hval,
    ← Nat.factorization_def _ hp, ← hp.pow_dvd_iff_le_factorization (by omega)]
  exact hpow

private theorem pow_mod_period {q m t : ℕ} (h : q ^ t ≡ 1 [MOD m]) (r : ℕ) :
    q ^ r ≡ q ^ (r % t) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div r t, pow_add, pow_mul]
  simpa using (h.pow (r / t)).mul_left (q ^ (r % t))

private theorem res_three {q r : ℕ} (hq : ¬ 3 ∣ q) (h : 3 ∣ q ^ r + 1) :
    q % 3 = 2 ∧ Odd r := by
  have hr0 := Nat.mod_eq_zero_of_dvd h
  have hq0 : q % 3 ≠ 0 := fun hh => hq (Nat.dvd_of_mod_eq_zero hh)
  have hq1 : q % 3 ≠ 1 := by
    intro hh
    have hc : q ≡ 1 [MOD 3] := hh
    have hc' := (hc.pow r).add_right 1
    change (q ^ r + 1) % 3 = (1 ^ r + 1) % 3 at hc'
    simp [hr0] at hc'
  have he : q % 3 = 2 := by omega
  refine ⟨he, Nat.odd_iff.mpr ?_⟩
  have hc : q ≡ 2 [MOD 3] := he
  have hp : q ^ 2 ≡ 1 [MOD 3] := (hc.pow 2).trans (by decide)
  have hh := (pow_mod_period hp r).add_right 1
  by_contra hn
  have h0 : r % 2 = 0 := by omega
  simp [h0, Nat.ModEq, hr0] at hh

private theorem res_five {q r : ℕ} (hq : ¬ 5 ∣ q) (hr : Odd r)
    (h : 5 ∣ q ^ r + 1) : q % 5 = 4 := by
  have hm := Nat.mod_eq_zero_of_dvd h
  have hq0 : q % 5 ≠ 0 := fun hh => hq (Nat.dvd_of_mod_eq_zero hh)
  let a : Fin 5 := ⟨q % 5, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨r % 4, Nat.mod_lt _ (by decide)⟩
  have ha : q ≡ a.val [MOD 5] := (Nat.mod_mod _ _).symm
  have hb : b.val % 2 = 1 := by
    have := Nat.odd_iff.mp hr
    dsimp [b]
    omega
  have hp : q ^ 4 ≡ 1 [MOD 5] := (ha.pow 4).trans <|
    (show ∀ i : Fin 5, i.val ≠ 0 → i.val ^ 4 ≡ 1 [MOD 5] by decide) a hq0
  have hm' : (a.val ^ b.val + 1) % 5 = 0 :=
    (((pow_mod_period hp r).trans (ha.pow b.val)).add_right 1).symm.trans
        (show q ^ r + 1 ≡ 0 [MOD 5] from hm)
  exact (show ∀ (i : Fin 5) (j : Fin 4), j.val % 2 = 1 →
      (i.val ^ j.val + 1) % 5 = 0 → i.val = 4 by decide) a b hb hm'

private def Equations (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ p ^ n.factorization p * (p ^ r + 1) = 2 * n

private theorem pow_dvd_other {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ^ n.factorization p ∣ q ^ r + 1 := by
  have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2

private theorem prime_mem_of_dvd_shift {n q r t : ℕ} (hn : Odd n)
    (ht : t.Prime) (ht2 : 2 < t)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hdiv : t ∣ q ^ r + 1) : t ∈ n.primeFactors := by
  have huv : t ∣ 2 * n := h ▸ dvd_mul_of_dvd_right hdiv _
  refine Nat.mem_primeFactors.mpr ⟨ht, (ht.dvd_mul.mp huv).resolve_left ?_, hn.pos.ne'⟩
  exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega

private theorem odd_prime_gt_two {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p := by
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have he : p = 2 := by omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

private theorem three_other {n q r : ℕ} (h3 : 3 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : q ≠ 3)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    q % 3 = 2 ∧ Odd r := by
  have ha := Nat.prime_three.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h3).2.2)
    (Nat.dvd_of_mem_primeFactors h3)
  apply res_three
  · exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
  · exact (dvd_pow_self 3 ha.ne').trans (pow_dvd_other h3 hq hne.symm h)

private theorem three_lift {n q : ℕ} (hn : Odd n) (he : Equations n)
    (h3 : 3 ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ 3) :
    3 ^ n.factorization 3 ∣ q + 1 := by
  obtain ⟨r, _, hr⟩ := he q hq
  have hr' := three_other h3 hq hne hr
  apply transfer_power Nat.prime_three (by decide) (odd_prime_gt_two hn hq) hr'.2
    (Nat.dvd_of_mod_eq_zero (by omega)) (pow_dvd_other h3 hq hne.symm hr)
  intro t ht htd htbad
  have ht2 : 2 < t := by have := ht.two_le; omega
  have htmem := prime_mem_of_dvd_shift hn ht ht2 hr htd
  have htne : t ≠ 3 := by omega
  obtain ⟨s, _, hs⟩ := he t htmem
  have := (three_other h3 htmem htne hs).1
  omega

private theorem anchor_bound {n p c r : ℕ} {S : Finset ℕ}
    (hn : Odd n) (hp : p ∈ n.primeFactors) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hS : S.Nonempty) (hsub : S ⊆ n.primeFactors)
    (hval : p ^ r + 1 = c * ∏ q ∈ S, q ^ n.factorization q)
    (hlift : ∀ q ∈ S, p ^ n.factorization p ∣ q + 1) :
    p ^ n.factorization p ∣ c - 1 ∨ p ^ n.factorization p ∣ c + 1 := by
  classical
  let a := n.factorization p
  let m := p ^ a
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have hcop : (2 : ℕ).Coprime m :=
    (Nat.coprime_primes Nat.prime_two hp').mpr (by omega) |>.pow_right _
  have hge : a ≤ r := by
    obtain ⟨q, hq⟩ := hS
    have hq' := Nat.prime_of_mem_primeFactors (hsub hq)
    have hqpow : q ∣ q ^ n.factorization q :=
      dvd_pow_self q (hq'.factorization_pos_of_dvd hn.pos.ne'
        (Nat.dvd_of_mem_primeFactors (hsub hq))).ne'
    have hdiv : q ∣ p ^ r + 1 := by
      rw [hval]
      exact dvd_mul_of_dvd_right
        (hqpow.trans (Finset.dvd_prod_of_mem (fun j => j ^ n.factorization j) hq)) _
    have hqeven : 2 ∣ q + 1 := by
      have hod := Nat.odd_iff.mp (hq'.odd_of_ne_two (by
        have := odd_prime_gt_two hn (hsub hq); omega))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hbound := Nat.le_of_dvd (by omega : 0 < q + 1)
      (hcop.mul_dvd_of_dvd_of_dvd hqeven (hlift q hq))
    by_contra! hlt
    have hpow : p ^ r < m := Nat.pow_lt_pow_right hp'.one_lt hlt
    have hqle := Nat.le_of_dvd (by positivity : 0 < p ^ r + 1) hdiv
    have hm : 1 < m := by
      dsimp [m]
      exact one_lt_pow₀ hp'.one_lt (by omega)
    omega
  have hzpow : (p : ZMod m) ^ r = 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff (p ^ r) m).mpr (pow_dvd_pow p hge))
  have hzval : (1 : ZMod m) = (c : ZMod m) * ∏ q ∈ S, (q : ZMod m) ^ n.factorization q := by
    have hh := congrArg (fun k : ℕ => (k : ZMod m)) hval
    push_cast at hh
    simpa [hzpow] using hh
  have hzterms : ∀ q ∈ S, (q : ZMod m) = -1 := by
    intro q hq
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff (q + 1) m).mpr (hlift q hq)
    simpa using hh
  rw [Finset.prod_congr rfl (fun q hq => congrArg (fun z : ZMod m =>
    z ^ n.factorization q) (hzterms q hq)), Finset.prod_pow_eq_pow_sum] at hzval
  rcases neg_one_pow_eq_or (ZMod m) (∑ q ∈ S, n.factorization q) with hs | hs
  · simp only [hs, mul_one] at hzval
    left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hc, Nat.cast_one, ← hzval, sub_self]
  · simp only [hs, mul_neg, mul_one] at hzval
    right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hzval, add_neg_cancel]

private theorem erase_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
  conv_rhs => rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact Nat.prod_primeFactors_pow_factorization (Nat.mem_primeFactors.mp hp).2.2

private theorem half_plus_one {n q r : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors)
    (hr : Odd r) (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    ∃ d : ℕ, q + 1 = 2 * d ∧ d ∣ n ∧ d < q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := odd_prime_gt_two hn hq
  obtain ⟨d, hd⟩ : 2 ∣ q + 1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← he]
    apply dvd_mul_of_dvd_right
    simpa using hr.nat_add_dvd_pow_add_pow q 1
  rw [hd] at hdiv
  exact ⟨d, hd, (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv), by omega⟩

private theorem factorization_one_of_bound {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) (h : p ^ n.factorization p < p ^ 2) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  exact (Nat.pow_lt_pow_iff_right hprime.one_lt).mp h |> fun hh => by omega

private theorem small_divisor {n d q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hdlt : d < q) (hq : ∀ t ∈ n.primeFactors, t ∉ S → q ≤ t) :
    d ∣ ∏ t ∈ S, t ^ n.factorization t := by
  have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hd)
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  have hs : d.primeFactors ⊆ S := by
    intro t ht
    have htp := Nat.prime_of_mem_primeFactors ht
    have htd := Nat.dvd_of_mem_primeFactors ht
    have htmem := Nat.mem_primeFactors.mpr ⟨htp, htd.trans hd, hn⟩
    have htle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) htd
    exact Classical.byContradiction (fun htn => (by omega : ¬ q ≤ t) (hq t htmem htn))
  exact (Finset.prod_dvd_prod_of_dvd _ _
    (fun t _ => pow_dvd_pow t ((Nat.factorization_le_iff_dvd hd0 hn).mpr hd t))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hs)

private theorem five_other {n q r : ℕ} (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne3 : q ≠ 3) (hne5 : q ≠ 5)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) : q % 5 = 4 := by
  have ha := Nat.prime_five.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h5).2.2
    (Nat.dvd_of_mem_primeFactors h5)
  refine res_five ?_ (three_other h3 hq hne3 h).2 ?_
  · exact fun hd => hne5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five
      (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
  · exact (dvd_pow_self 5 ha.ne').trans (pow_dvd_other h5 hq hne5.symm h)

private theorem five_lift {n q : ℕ} (hn : Odd n) (he : Equations n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne3 : q ≠ 3) (hne5 : q ≠ 5) :
    5 ^ n.factorization 5 ∣ q + 1 := by
  obtain ⟨r, _, hr⟩ := he q hq
  have hres := five_other h3 h5 hq hne3 hne5 hr
  apply transfer_power Nat.prime_five (by decide) (odd_prime_gt_two hn hq)
    (three_other h3 hq hne3 hr).2 (Nat.dvd_of_mod_eq_zero (by omega))
    (pow_dvd_other h5 hq hne5.symm hr)
  intro t ht htd htbad
  have ht2 : 2 < t := by have := ht.two_le; omega
  have htmem := prime_mem_of_dvd_shift hn ht ht2 hr htd
  have htne3 : t ≠ 3 := by omega
  have htne5 : t ≠ 5 := by omega
  obtain ⟨s, _, hs⟩ := he t htmem
  have := five_other h3 h5 htmem htne3 htne5 hs
  omega

private theorem anchor_three {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) (h3 : 3 ∈ n.primeFactors) :
    n.factorization 3 = 1 ∧ 5 ∈ n.primeFactors := by
  classical
  let S := n.primeFactors.erase 3
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one h3
    change 0 < (n.primeFactors.erase 3).card
    omega)
  obtain ⟨r, hr, hrval⟩ := he 3 h3
  have hprod : 3 ^ r + 1 = 2 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor h3)
    rw [← hrval] at h
    rw [mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hlift (q : ℕ) (hq : q ∈ S) : 3 ^ n.factorization 3 ∣ q + 1 :=
    three_lift hn he h3 (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
  have hbound := anchor_bound hn h3 hr (by decide : 1 ≤ 2) hS
    (fun _ => Finset.mem_of_mem_erase) hprod hlift
  have ha : n.factorization 3 = 1 := by
    apply factorization_one_of_bound hn.pos.ne' h3
    rcases hbound with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2 - 1) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2 + 1) h
      omega
  let q := S.min' hS
  have hq : q ∈ S := Finset.min'_mem _ _
  obtain ⟨k, _, hk⟩ := he q (Finset.mem_of_mem_erase hq)
  have hok := (three_other h3 (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) hk).2
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (Finset.mem_of_mem_erase hq) hok hk
  have hdiv : d ∣ 3 := by
    simpa [ha] using (small_divisor (S := {3}) hn.pos.ne' hdn hdlt
      (fun t ht htn => Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨by simpa using htn, ht⟩)))
  have h3d : 3 ∣ d := by
    have h := hlift q hq
    rw [ha, pow_one, hd] at h
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2) |>.dvd_of_dvd_mul_left h
  have hq5 : q = 5 := by have := Nat.dvd_antisymm h3d hdiv; omega
  exact ⟨ha, hq5 ▸ Finset.mem_of_mem_erase hq⟩

private theorem anchor_five {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) (h3 : 3 ∈ n.primeFactors) (ha3 : n.factorization 3 = 1)
    (h5 : 5 ∈ n.primeFactors) : 29 ∈ n.primeFactors := by
  classical
  let T := n.primeFactors.erase 5
  let S := T.erase 3
  have h3T : 3 ∈ T := Finset.mem_erase.mpr ⟨by decide, h3⟩
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have hh := Finset.card_erase_add_one h3T
    have hh' := Finset.card_erase_add_one h5
    change 0 < S.card
    change T.card + 1 = n.primeFactors.card at hh'
    change S.card + 1 = T.card at hh
    omega)
  have ht (q : ℕ) (hq : q ∈ S) : q ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
  have ht3 (q : ℕ) (hq : q ∈ S) : q ≠ 3 := Finset.ne_of_mem_erase hq
  have ht5 (q : ℕ) (hq : q ∈ S) : q ≠ 5 :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
  have hlift (q : ℕ) (hq : q ∈ S) : 5 ^ n.factorization 5 ∣ q + 1 :=
    five_lift hn he h3 h5 (ht q hq) (ht3 q hq) (ht5 q hq)
  obtain ⟨r, hr, hrval⟩ := he 5 h5
  have hprod : 5 ^ r + 1 = 6 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor h5)
    have hs := Finset.prod_erase_mul T (fun t => t ^ n.factorization t) h3T
    change 2 * n = 2 * (5 ^ n.factorization 5 * ∏ q ∈ T, q ^ n.factorization q) at h
    rw [← hrval, ← hs, ha3, pow_one] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 ^ n.factorization 5 by positivity)
    convert h using 1
    ring
  have hbound := anchor_bound hn h5 hr (by decide : 1 ≤ 6) hS ht hprod hlift
  have ha5 : n.factorization 5 = 1 := by
    apply factorization_one_of_bound hn.pos.ne' h5
    rcases hbound with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 6 - 1) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 6 + 1) h
      omega
  let q := S.min' hS
  have hq : q ∈ S := Finset.min'_mem _ _
  obtain ⟨k, _, hk⟩ := he q (ht q hq)
  have hok := (three_other h3 (ht q hq) (ht3 q hq) hk).2
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (ht q hq) hok hk
  have hdiv : d ∣ 15 := by
    have hh := small_divisor (S := {3, 5}) hn.pos.ne' hdn hdlt (by
      intro t ht' htn
      have hne : t ≠ 3 ∧ t ≠ 5 := by simpa using htn
      exact Finset.min'_le _ _ (Finset.mem_erase.mpr
        ⟨hne.1, Finset.mem_erase.mpr ⟨hne.2, ht'⟩⟩))
    simpa [ha3, ha5] using hh
  have h3d : 3 ∣ d := by
    have h := three_lift hn he h3 (ht q hq) (ht3 q hq)
    rw [ha3, pow_one, hd] at h
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2) |>.dvd_of_dvd_mul_left h
  have h5d : 5 ∣ d := by
    have h := hlift q hq
    rw [ha5, pow_one, hd] at h
    exact Nat.prime_five.coprime_iff_not_dvd.mpr (by decide : ¬ 5 ∣ 2) |>.dvd_of_dvd_mul_left h
  have hq29 : q = 29 := by
    have h15d : 15 ∣ d := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3d h5d
    have := Nat.dvd_antisymm h15d hdiv
    omega
  exact hq29 ▸ ht q hq

private theorem div_large {r : ℕ} (h : 29 ∣ 3 ^ r + 1) : 16493 ∣ 3 ^ r + 1 := by
  have hm : (3 ^ r + 1) % 29 = 0 := Nat.mod_eq_zero_of_dvd h
  have hh := (pow_mod_period (show 3 ^ 28 ≡ 1 [MOD 29] by decide) r).add_right 1
  change (3 ^ r + 1) % 29 = (3 ^ (r % 28) + 1) % 29 at hh
  have h14 : r % 28 = 14 :=
    (show ∀ i : Fin 28, (3 ^ i.val + 1) % 29 = 0 → i.val = 14 by decide)
      ⟨r % 28, Nat.mod_lt _ (by decide)⟩ (hh.symm.trans hm)
  have hg := (pow_mod_period (show 3 ^ 28 ≡ 1 [MOD 16493] by decide) r).add_right 1
  change (3 ^ r + 1) % 16493 = (3 ^ (r % 28) + 1) % 16493 at hg
  rw [h14] at hg
  exact Nat.dvd_of_mod_eq_zero (hg.trans (by decide))

theorem no_three {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) : ¬ 3 ∣ n := by
  intro hd
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.pos.ne'⟩
  obtain ⟨ha3, h5⟩ := anchor_three hn hcard he h3
  have h29 := anchor_five hn hcard he h3 ha3 h5
  obtain ⟨r, _, hr⟩ := he 3 h3
  have ha29 := (Nat.prime_of_mem_primeFactors h29).factorization_pos_of_dvd
    hn.pos.ne' (Nat.dvd_of_mem_primeFactors h29)
  have hd29 := (dvd_pow_self 29 ha29.ne').trans (pow_dvd_other h29 h3 (by decide) hr)
  have hp : Nat.Prime 16493 := by norm_num
  have ht := prime_mem_of_dvd_shift hn hp (by decide) hr (div_large hd29)
  obtain ⟨s, _, hs⟩ := he 16493 ht
  have := five_other h3 h5 ht (by decide) (by decide) hs
  exact (by decide : 16493 % 5 ≠ 4) this

private theorem min_exponent_even {n p r : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (he : p ^ n.factorization p * (p ^ r + 1) = 2 * n) : Even r := by
  by_contra h
  have hodd := Nat.not_even_iff_odd.mp h
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn hp hodd he
  have hd1 : d ∣ 1 := by
    simpa using (small_divisor (S := ∅) hn.pos.ne' hdn hdlt (fun t ht _ => hmin t ht))
  have := Nat.dvd_one.mp hd1
  have := odd_prime_gt_two hn hp
  omega

private theorem mod_four_of_even_shift {t p r : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hr : Even r) (hd : t ∣ p ^ r + 1) : t % 4 = 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : NeZero (t : ℕ) := ⟨ht.ne_zero⟩
  obtain ⟨k, hk⟩ := hr
  let x : ZMod t := (p : ZMod t) ^ k
  have hx : x ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ r + 1) t).mpr hd
    apply eq_neg_of_add_eq_zero_left
    push_cast at h
    simpa [x, hk, pow_add, pow_two] using h
  have hne : (-1 : ZMod t) ≠ 1 := by
    intro h
    have h' : (2 : ZMod t) = 0 := by linear_combination -h
    have htd := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast h')
    have := Nat.le_of_dvd (by decide : 0 < 2) htd
    omega
  have hx4 : x ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hx]; norm_num
  have hxo : orderOf x = 4 := by
    have hoa : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hob : ¬ orderOf x ∣ 2 := fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨j, hj, hje⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hoa
    have hj2 : j = 2 := by
      by_contra hh
      apply hob
      rw [hje, ← pow_one (2 : ℕ)]
      exact pow_dvd_pow 2 (by omega)
    simp [hje, hj2]
  have hnonzero : x ≠ 0 := fun h => by rw [h] at hx4; norm_num at hx4
  have hdiv : 4 ∣ t - 1 := hxo ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  have := Nat.mod_eq_zero_of_dvd hdiv
  omega

theorem all_but_least_mod_four {n : ℕ} (hn : Odd n) (he : Equations n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, p ≤ q) :
    ∀ q ∈ n.primeFactors, p < q → q % 4 = 1 := by
  intro q hq hlt
  obtain ⟨r, _, hr⟩ := he p hp
  have hqr := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.pos.ne'
    (Nat.dvd_of_mem_primeFactors hq)
  exact mod_four_of_even_shift (Nat.prime_of_mem_primeFactors hq) (odd_prime_gt_two hn hq)
    (min_exponent_even hn hp hmin hr)
    ((dvd_pow_self q hqr.ne').trans (pow_dvd_other hq hp hlt.ne' hr))


/-- The exponential system when every prime factor is 1 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) →
    ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧
      p ^ n.factorization p * (p ^ r + 1) = 2 * n) →
    (∀ q ∈ n.primeFactors, q % 4 = 1) → False

/-- The exponential system when the least prime factor is 3 modulo 4 and
every larger prime factor is 1 modulo 4. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) →
    ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧
      p ^ n.factorization p * (p ^ r + 1) = 2 * n) →
    (∃ p ∈ n.primeFactors, p % 4 = 3 ∧
      (∀ q ∈ n.primeFactors, p ≤ q) ∧
      (∀ q ∈ n.primeFactors, p < q → q % 4 = 1)) → False

theorem main : H1 → H2 → OMA.R_oeis_a395746_R1.H2 := by
  intro h1 h2 n hn hc hp he
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.min' hne
  have hp' : p ∈ n.primeFactors := Finset.min'_mem _ _
  have hmin : ∀ q ∈ n.primeFactors, p ≤ q := fun q hq => Finset.min'_le _ q hq
  have hlarge := all_but_least_mod_four hn he hp' hmin
  have hn3 := no_three hn hc he
  have hodd : p % 2 = 1 := by
    have hp2 := odd_prime_gt_two hn hp'
    exact ((Nat.prime_of_mem_primeFactors hp').eq_two_or_odd).resolve_left (by omega)
  by_cases hmod : p % 4 = 1
  · apply h1 n hn hc hp hn3 he
    intro q hq
    rcases eq_or_lt_of_le (hmin q hq) with rfl | hlt
    · exact hmod
    · exact hlarge q hq hlt
  · exact h2 n hn hc hp hn3 he ⟨p, hp', by omega, hmin, hlarge⟩

theorem remaining_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a395746_R1.H2 :=
  ⟨fun h => main h.1 h.2, fun h =>
    ⟨fun n hn hc hp _ he _ => h n hn hc hp he,
     fun n hn hc hp _ he _ => h n hn hc hp he⟩⟩

end OMA.R_oeis_a395746_R1_H2_R1

/-!
When the least prime p is 3 modulo 4, quadratic reciprocity shows that
p is a nonsquare at every larger prime factor q. The equations at p
therefore fix the exact power of two dividing q−1, independently of q.
Since (q+1)/2 divides n, this common valuation forces p to divide it.
A cyclotomic argument and LTE then lift the divisibility to the full
p-power in n. The equation at p forces that power to divide 1 or 3.
-/

namespace A395746LeastPrime

open Finset

private theorem cyclotomic_prime {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 < b) :
    ∃ t : ℕ, t.Prime ∧ t ∣ b ^ p + 1 ∧ t % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨d, hd⟩ : b + 1 ∣ b ^ p + 1 := by
    simpa using hpo.nat_add_dvd_pow_add_pow b 1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, mul_zero] at hd; omega
  have hdp : padicValNat p d ≤ 1 := by
    by_cases hpb : p ∣ b + 1
    · have hpn : ¬ p ∣ b := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hpb h)
      have hval := padicValNat.pow_add_pow (p := p) hpo
        (x := b) (y := 1) hpb hpn hpo
      simp only [one_pow, padicValNat_self, hd,
        padicValNat.mul (by omega : b + 1 ≠ 0) hd0] at hval
      omega
    · have hnd : ¬ p ∣ d := by
        intro h
        have hf : p ∣ b ^ p + 1 := hd ▸ dvd_mul_of_dvd_right h _
        apply hpb
        apply (ZMod.natCast_eq_zero_iff (b+1) p).mp
        have hcast := (ZMod.natCast_eq_zero_iff (b ^ p + 1) p).mpr hf
        push_cast at hcast ⊢
        simpa only [ZMod.pow_card] using hcast
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      omega
  have hbig : p < d := by
    have hpow : p * (b + 1) < b ^ p + 1 := by
      have hgen (k : ℕ) (hk : 3 ≤ k) : k * (b + 1) < b ^ k + 1 := by
        induction k, hk using Nat.le_induction with
        | base =>
          have h := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show 3 ≤ b by omega) 2)
          rw [← pow_succ] at h
          change 9 * b ≤ b ^ 3 at h
          omega
        | succ k hk ih =>
          rw [pow_succ, mul_comm (b ^ k)]
          have h₁ := Nat.mul_le_mul_right (b + 1) (show k + 1 ≤ b * k by
            exact (show k + 1 ≤ 2 * k by omega).trans
              (Nat.mul_le_mul_right k (by omega)))
          rw [mul_assoc] at h₁
          exact h₁.trans_lt (by
            have h₂ := Nat.mul_le_mul_left b (show k * (b + 1) ≤ b ^ k by omega)
            omega)
      exact hgen p (by omega)
    rw [hd, mul_comm p] at hpow
    exact Nat.lt_of_mul_lt_mul_left hpow
  have hx : ∃ t : ℕ, t.Prime ∧ t ∣ d ∧ t ≠ p := by
    by_contra! h
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := p) (fun {t} => h t)
    have hk₁ : d.primeFactorsList.length ≤ 1 := by
      conv at hdp => lhs; arg 2; rw [hk]
      rwa [padicValNat.prime_pow] at hdp
    have hdle : d ≤ p := by
      calc d = p ^ d.primeFactorsList.length := hk
        _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hk₁
        _ = p := pow_one _
    omega
  obtain ⟨t, ht, htd, htp⟩ := hx
  have htd' : t ∣ b ^ p + 1 := by rw [hd]; exact dvd_mul_of_dvd_right htd _
  let _ : Fact t.Prime := ⟨ht⟩
  let x : ZMod t := -(b : ZMod t)
  have hxpow : x ^ p = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (b ^ p + 1) t).mpr htd'
    push_cast at he
    change (-(b : ZMod t)) ^ p = 1
    rw [hpo.neg_pow]
    linear_combination -he
  have hgeom : ∑ i ∈ Finset.range p, (-(b : ℤ)) ^ i = (d : ℤ) := by
    have h := geom_sum_mul_neg (-(b : ℤ)) p
    rw [hpo.neg_pow] at h
    have hd' : (b : ℤ) ^ p + 1 = ((b : ℤ) + 1) * d := by exact_mod_cast hd
    apply mul_right_cancel₀ (show (b : ℤ) + 1 ≠ 0 by positivity)
    linear_combination h + hd'
  have hx1 : x ≠ 1 := by
    intro he
    have hgz := congrArg (fun z : ℤ => (z : ZMod t)) hgeom
    push_cast at hgz
    change (∑ i ∈ Finset.range p, x ^ i) = (d : ZMod t) at hgz
    simp [he, (ZMod.natCast_eq_zero_iff d t).mpr htd] at hgz
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp
      ((ZMod.natCast_eq_zero_iff p t).mp hgz))
  have horder : orderOf x = p := orderOf_eq_prime hxpow hx1
  have hne : x ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hxpow
    exact zero_ne_one hxpow
  have hdiv : p ∣ t - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨t, ht, htd', by
    obtain ⟨k, hk⟩ := hdiv
    have ht1 : t = 1 + p * k := by have := ht.two_le; omega
    rw [ht1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)⟩

private theorem transfer_power {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 2 < q) (hr : Odd r) (hqp : p ∣ q + 1)
    (hpow : p ^ a ∣ q ^ r + 1)
    (hforbid : ∀ t : ℕ, t.Prime → t ∣ q ^ r + 1 → t % p ≠ 1) :
    p ^ a ∣ q + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ q := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hqp h)
  have hnr : ¬ p ∣ r := by
    rintro ⟨k, hk⟩
    have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ hr)).2
    have hb : 2 < q ^ k := hq.trans_le (le_self_pow (by omega) hkodd.pos.ne')
    obtain ⟨t, ht, htd, htm⟩ := cyclotomic_prime hp hp2 hb
    exact hforbid t ht (by simpa [hk, pow_mul, mul_comm p k] using htd) htm
  have hval := padicValNat.pow_add_pow (p := p)
      (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)))
    (x := q) (y := 1) hqp hnd hr
  rw [one_pow, padicValNat.eq_zero_of_not_dvd hnr, add_zero] at hval
  rw [hp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_def _ hp, ← hval,
    ← Nat.factorization_def _ hp, ← hp.pow_dvd_iff_le_factorization (by omega)]
  exact hpow

private def Equations (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ p ^ n.factorization p * (p ^ r + 1) = 2 * n

private theorem pow_dvd_other {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ^ n.factorization p ∣ q ^ r + 1 := by
  have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2

private theorem prime_mem_of_dvd_shift {n q r t : ℕ} (hn : Odd n)
    (ht : t.Prime) (ht2 : 2 < t)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hdiv : t ∣ q ^ r + 1) : t ∈ n.primeFactors := by
  have huv : t ∣ 2 * n := h ▸ dvd_mul_of_dvd_right hdiv _
  refine Nat.mem_primeFactors.mpr ⟨ht, (ht.dvd_mul.mp huv).resolve_left ?_, hn.pos.ne'⟩
  exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega

private theorem odd_prime_gt_two {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p := by
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have he : p = 2 := by omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

private theorem anchor_bound {n p c r : ℕ} {S : Finset ℕ}
    (hn : Odd n) (hp : p ∈ n.primeFactors) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hS : S.Nonempty) (hsub : S ⊆ n.primeFactors)
    (hval : p ^ r + 1 = c * ∏ q ∈ S, q ^ n.factorization q)
    (hlift : ∀ q ∈ S, p ^ n.factorization p ∣ q + 1) :
    p ^ n.factorization p ∣ c - 1 ∨ p ^ n.factorization p ∣ c + 1 := by
  classical
  let a := n.factorization p
  let m := p ^ a
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have hcop : (2 : ℕ).Coprime m :=
    (Nat.coprime_primes Nat.prime_two hp').mpr (by omega) |>.pow_right _
  have hge : a ≤ r := by
    obtain ⟨q, hq⟩ := hS
    have hq' := Nat.prime_of_mem_primeFactors (hsub hq)
    have hqpow : q ∣ q ^ n.factorization q :=
      dvd_pow_self q (hq'.factorization_pos_of_dvd hn.pos.ne'
        (Nat.dvd_of_mem_primeFactors (hsub hq))).ne'
    have hdiv : q ∣ p ^ r + 1 := by
      rw [hval]
      exact dvd_mul_of_dvd_right
        (hqpow.trans (Finset.dvd_prod_of_mem (fun j => j ^ n.factorization j) hq)) _
    have hqeven : 2 ∣ q + 1 := by
      have hod := Nat.odd_iff.mp (hq'.odd_of_ne_two (by
        have := odd_prime_gt_two hn (hsub hq); omega))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hbound := Nat.le_of_dvd (by omega : 0 < q + 1)
      (hcop.mul_dvd_of_dvd_of_dvd hqeven (hlift q hq))
    by_contra! hlt
    have hpow : p ^ r < m := Nat.pow_lt_pow_right hp'.one_lt hlt
    have hqle := Nat.le_of_dvd (by positivity : 0 < p ^ r + 1) hdiv
    have hm : 1 < m := by
      dsimp [m]
      exact one_lt_pow₀ hp'.one_lt (by omega)
    omega
  have hzpow : (p : ZMod m) ^ r = 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff (p ^ r) m).mpr (pow_dvd_pow p hge))
  have hzval : (1 : ZMod m) = (c : ZMod m) * ∏ q ∈ S, (q : ZMod m) ^ n.factorization q := by
    have hh := congrArg (fun k : ℕ => (k : ZMod m)) hval
    push_cast at hh
    simpa [hzpow] using hh
  have hzterms : ∀ q ∈ S, (q : ZMod m) = -1 := by
    intro q hq
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff (q + 1) m).mpr (hlift q hq)
    simpa using hh
  rw [Finset.prod_congr rfl (fun q hq => congrArg (fun z : ZMod m =>
    z ^ n.factorization q) (hzterms q hq)), Finset.prod_pow_eq_pow_sum] at hzval
  rcases neg_one_pow_eq_or (ZMod m) (∑ q ∈ S, n.factorization q) with hs | hs
  · simp only [hs, mul_one] at hzval
    left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hc, Nat.cast_one, ← hzval, sub_self]
  · simp only [hs, mul_neg, mul_one] at hzval
    right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hzval, add_neg_cancel]

private theorem erase_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
  conv_rhs => rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact Nat.prod_primeFactors_pow_factorization (Nat.mem_primeFactors.mp hp).2.2

private theorem half_plus_one {n q r : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors)
    (hr : Odd r) (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    ∃ d : ℕ, q + 1 = 2 * d ∧ d ∣ n ∧ d < q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := odd_prime_gt_two hn hq
  obtain ⟨d, hd⟩ : 2 ∣ q + 1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← he]
    apply dvd_mul_of_dvd_right
    simpa using hr.nat_add_dvd_pow_add_pow q 1
  rw [hd] at hdiv
  exact ⟨d, hd, (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv), by omega⟩

private theorem mod_four_of_even_shift {t p r : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hr : Even r) (hd : t ∣ p ^ r + 1) : t % 4 = 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : NeZero (t : ℕ) := ⟨ht.ne_zero⟩
  obtain ⟨k, hk⟩ := hr
  let x : ZMod t := (p : ZMod t) ^ k
  have hx : x ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ r + 1) t).mpr hd
    apply eq_neg_of_add_eq_zero_left
    push_cast at h
    simpa [x, hk, pow_add, pow_two] using h
  have hne : (-1 : ZMod t) ≠ 1 := by
    intro h
    have h' : (2 : ZMod t) = 0 := by linear_combination -h
    have htd := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast h')
    have := Nat.le_of_dvd (by decide : 0 < 2) htd
    omega
  have hx4 : x ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hx]; norm_num
  have hxo : orderOf x = 4 := by
    have hoa : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hob : ¬ orderOf x ∣ 2 := fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨j, hj, hje⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hoa
    have hj2 : j = 2 := by
      by_contra hh
      apply hob
      rw [hje, ← pow_one (2 : ℕ)]
      exact pow_dvd_pow 2 (by omega)
    simp [hje, hj2]
  have hnonzero : x ≠ 0 := fun h => by rw [h] at hx4; norm_num at hx4
  have hdiv : 4 ∣ t - 1 := hxo ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  have := Nat.mod_eq_zero_of_dvd hdiv
  omega

theorem no_prime_one_mod {n p t : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (ht : t ∈ n.primeFactors) : t % p ≠ 1 := by
  intro htm
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ t := by rintro rfl; simp at htm
  obtain ⟨s, _, hs⟩ := he t ht
  have ha := hp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)
  have hdiv : p ∣ t ^ s + 1 :=
    (dvd_pow_self p ha.ne').trans (pow_dvd_other hp ht hne hs)
  have hte : t ≡ 1 [MOD p] := htm.trans (Nat.mod_eq_of_lt hp'.one_lt).symm
  have hs' := (hte.pow s).add_right 1
  have h2mod : (t ^ s + 1) % p = 2 % p := by simpa [Nat.ModEq] using hs'
  have h2div : p ∣ 2 := Nat.dvd_of_mod_eq_zero (h2mod.symm.trans (Nat.mod_eq_zero_of_dvd hdiv))
  have hp2 := Nat.le_of_dvd (by decide : 0 < 2) h2div
  exact (not_le_of_gt (odd_prime_gt_two hn hp)) hp2

private theorem odd_other_exponent {n p q r : ℕ} (hn : Odd n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) : Odd r := by
  rcases Nat.even_or_odd r with hr | hr
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have ha := hp'.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hdiv := (dvd_pow_self p ha.ne').trans (pow_dvd_other hp hq hne he)
    have := mod_four_of_even_shift hp' (odd_prime_gt_two hn hp) hr hdiv
    omega
  · exact hr

private theorem two_valuation_of_dvd_twice {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d ∣ 2 * e) (hne : ¬ d ∣ e) :
    d.factorization 2 = e.factorization 2 + 1 := by
  have hle := (Nat.factorization_le_iff_dvd hd (mul_ne_zero (by decide) he)).mpr hde
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) he, Nat.prime_two.factorization] at hle
  have hv := hle 2
  simp at hv
  by_contra hbad
  apply hne
  apply (Nat.factorization_le_iff_dvd hd he).mp
  intro p
  rcases eq_or_ne p 2 with rfl | hneq
  · omega
  · simpa [Finsupp.single_eq_of_ne hneq] using hle p

private theorem order_two_valuation {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hr : 1 ≤ r)
    {x : ZMod q} (hx : ¬ IsSquare x) (hp : x ^ r = -1) :
    (q - 1).factorization 2 = r.factorization 2 + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  have hpow2 : x ^ (2 * r) = 1 := by rw [mul_comm, pow_mul, hp]; norm_num
  have hd0 : orderOf x ≠ 0 := (orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * r, by omega, hpow2⟩)).ne'
  have hnod : ¬ orderOf x ∣ r := by
    rw [orderOf_dvd_iff_pow_eq_one, hp]
    exact ZMod.neg_one_ne_one
  have hfirst := two_valuation_of_dvd_twice hd0 (by omega : r ≠ 0)
    (orderOf_dvd_of_pow_eq_one hpow2) hnod
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hhalf : 2 * (q / 2) = q - 1 := by omega
  have hdvd : orderOf x ∣ 2 * (q / 2) := hhalf ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hneq : ¬ orderOf x ∣ q / 2 := fun h =>
    hx ((ZMod.euler_criterion q hx0).mpr (orderOf_dvd_iff_pow_eq_one.mp h))
  have hsecond := two_valuation_of_dvd_twice hd0 (by omega : q / 2 ≠ 0) hdvd hneq
  rw [← hhalf, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : q / 2 ≠ 0),
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same]
  omega

private theorem shift_pow_eq_neg_one {p q r : ℕ} (h : q ∣ p ^ r + 1) :
    (p : ZMod q) ^ r = -1 := by
  have hc := (ZMod.natCast_eq_zero_iff (p ^ r + 1) q).mpr h
  push_cast at hc
  exact eq_neg_of_add_eq_zero_left hc

private theorem larger_valuation {n p r : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (hr : 1 ≤ r) (hpr : p ^ n.factorization p * (p ^ r + 1) = 2 * n) :
    ∀ q ∈ n.primeFactors, p < q → (q - 1).factorization 2 = r.factorization 2 + 1 := by
  intro q hq hlt
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact q.Prime := ⟨pq⟩
  have hm4 := OMA.R_oeis_a395746_R1_H2_R1.all_but_least_mod_four hn he hp hmin q hq hlt
  obtain ⟨s, _, hqs⟩ := he q hq
  have hqmod : (q : ZMod p) ^ s = -1 := by
    have ha := pp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact shift_pow_eq_neg_one ((dvd_pow_self p ha.ne').trans
      (pow_dvd_other hp hq hlt.ne hqs))
  have hqnsq : ¬ IsSquare (q : ZMod p) := by
    rintro ⟨y, hy⟩
    apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hmod
    refine ⟨y ^ s, ?_⟩
    rw [← hqmod, hy, mul_pow]
  have hpnsq : ¬ IsSquare (p : ZMod q) := fun hs =>
    hqnsq ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hm4 (by
      have := odd_prime_gt_two hn hp
      omega)).mp hs)
  have ha := pq.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  exact order_two_valuation pq (odd_prime_gt_two hn hq) hr hpnsq
    (shift_pow_eq_neg_one ((dvd_pow_self q ha.ne').trans
      (pow_dvd_other hq hp hlt.ne' hpr)))

private theorem divisor_one_mod {d m : ℕ} (hd : d ≠ 0)
    (h : ∀ t ∈ d.primeFactors, t ≡ 1 [MOD m]) : d ≡ 1 [MOD m] := by
  have hc : (d : ZMod m) = 1 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd]
    push_cast
    apply Finset.prod_eq_one
    intro t ht
    have hz : (t : ZMod m) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff t 1 m).mpr (h t ht)
    simp [hz]
  exact (ZMod.natCast_eq_natCast_iff d 1 m).mp (by simpa using hc)

theorem no_least_three_mod_four {n p : ℕ} (hn : Odd n)
    (hcard : 3 ≤ n.primeFactors.card) (hn3 : ¬ 3 ∣ n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q) : False := by
  classical
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr, hpr⟩ := he p hp
  let c := r.factorization 2 + 1
  let m : ℕ := 2 ^ c
  have hc := larger_valuation hn he hp hmod hmin hr hpr
  let S := n.primeFactors.erase p
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hp
    change 0 < (n.primeFactors.erase p).card
    omega)
  have hmem (q : ℕ) (hq : q ∈ S) : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hlt (q : ℕ) (hq : q ∈ S) : p < q :=
    lt_of_le_of_ne (hmin q (hmem q hq)) (Finset.ne_of_mem_erase hq).symm
  have hpred (q : ℕ) (hq : q ∈ S) : m ∣ q - 1 := by
    dsimp [m, c]
    rw [← hc q (hmem q hq) (hlt q hq)]
    exact Nat.ordProj_dvd _ _
  have hlift (q : ℕ) (hq : q ∈ S) : p ^ n.factorization p ∣ q + 1 := by
    obtain ⟨s, hs, hqs⟩ := he q (hmem q hq)
    have hsodd := odd_other_exponent hn hp hmod (hmem q hq) (hlt q hq).ne hqs
    obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (hmem q hq) hsodd hqs
    have hdp : p ∣ d := by
      by_contra hdp
      have hdpos : d ≠ 0 := by omega
      have hdm := divisor_one_mod (m := m) hdpos (by
        intro t ht
        obtain ⟨htp, htd, _⟩ := Nat.mem_primeFactors.mp ht
        have htn := Nat.mem_primeFactors.mpr ⟨htp, htd.trans hdn, hn.pos.ne'⟩
        have hne : t ≠ p := fun h => hdp (h ▸ htd)
        exact ((Nat.modEq_iff_dvd' (by have := htp.two_le; omega)).mpr
          (hpred t (Finset.mem_erase.mpr ⟨hne, htn⟩))).symm)
      have hm := hdm.symm.dvd'
      have hm' : 2 * m ∣ q - 1 := by
        have hh := Nat.mul_dvd_mul_left 2 hm
        convert hh using 1
        omega
      have hf := (Nat.prime_two.pow_dvd_iff_le_factorization (by
        have := odd_prime_gt_two hn (hmem q hq); omega : q - 1 ≠ 0)).mp (show
          2 ^ (c+1) ∣ q - 1 by simpa [m, pow_succ, mul_comm] using hm')
      have hv := hc q (hmem q hq) (hlt q hq)
      dsimp [c] at hf
      omega
    have hpq : p ∣ q+1 := hd ▸ dvd_mul_of_dvd_right hdp 2
    refine transfer_power hpp (odd_prime_gt_two hn hp) (odd_prime_gt_two hn (hmem q hq)) hsodd
      hpq (pow_dvd_other hp (hmem q hq) (hlt q hq).ne hqs) ?_
    intro t ht htd htm
    have htt : 2 < t := by
      have ht2 := ht.two_le
      by_contra! hh
      have ht' : t = 2 := by omega
      have hp2 := odd_prime_gt_two hn hp
      subst t
      rw [Nat.mod_eq_of_lt hp2] at htm
      omega
    exact no_prime_one_mod hn he hp (prime_mem_of_dvd_shift hn ht htt hqs htd) htm
  have hprod : p ^ r + 1 = 2 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor hp)
    rw [← hpr] at h
    rw [mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos _) h
  have hbound := anchor_bound hn hp hr (by decide : 1 ≤ 2) hS hmem hprod hlift
  have hpos := hpp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hdvd : p ∣ p ^ n.factorization p := dvd_pow_self p hpos.ne'
  rcases hbound with h | h
  · exact hpp.not_dvd_one (hdvd.trans h)
  · have heq := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hdvd.trans h)
    exact hn3 (heq ▸ Nat.dvd_of_mem_primeFactors hp)


end A395746LeastPrime

/-- Renamed from `OMA.solution` in Air-crypto's closed PR #147495. -/
theorem A395746LeastPrime.least_case : OMA.R_oeis_a395746_R1_H2_R1.H2 := by
  intro n hn hc _ hn3 he hex
  obtain ⟨p, hp, hmod, hmin, _⟩ := hex
  exact A395746LeastPrime.no_least_three_mod_four hn hc hn3 he hp hmod hmin

/-!
## Every prime factor is 1 modulo 4

For a prime `p ∣ n` let `A = p ^ v_p(n)` (`part n p`) and let `r ≥ 1` be its exponent in the
system, `A * (p ^ r + 1) = 2 * n`. Put `x = p ^ r`, so that `2 * (n / A) = 1 + x`.

Let `coeff x k = ∑ j ≤ k, (-1) ^ j * (j + 1) * x ^ j`, the degree-`k` truncation of the power
series of `(1 + x)⁻²`; then `(1 + x) ^ 2 * coeff x k = 1 + (-1) ^ k * x ^ (k + 1) * (...)`
(`coeff_id`). Take `k = ⌊(2 * v_p(n) - 1) / r⌋` (`idx`), the least `k` with
`2 * v_p(n) ≤ r * (k + 1)`. The integer `(2 * (n / A)) ^ 2 * coeff x k` (`term`) is then `1`
modulo `A ^ 2` and `0` modulo the square of any other prime's part, so their sum `F` (`total`) is
`1` modulo `n ^ 2` (`total_crt`). `F` is even (`total_even`), so `F ≠ 1`, and an even integer that
is `1` modulo `n ^ 2` cannot lie strictly between `1 - n ^ 2` and `n ^ 2`
(`congruence_impossible`). It remains to show `1 - n ^ 2 < F < n ^ 2`.

Write `F = n ^ 2 * ∑ V_p` with `V_p = 4 * coeff x k / A ^ 2` (`value`, `total_value`).
* If `r ≥ 2 * v_p(n)` then `0 ≤ V_p ≤ 4 / p ^ 2` (`value_ordinary`), and `∑ 4 / p ^ 2 < 1 / 2`
  over primes that are 1 modulo 4 (`baseline`).
* At most two primes have `r < 2 * v_p(n)`, since each has `n < A ^ 3` (`cube_large`,
  `few_short`); unless `r = 1` and `v_p(n) ≥ 2`, such a prime has `|V_p| ≤ 4 / p ^ 2 + 1 / 6`
  (`moderate_bound`). This uses `4 * v_p(n) ≤ r * (p - 1)` (`exponent_bound`): no prime factor of
  `n` divides an exponent of the system (`exponent_coprime`), so congruences `q ^ d ≡ 1` modulo
  `p` lift to modulo `A` (`raise_root`), and some other prime factor is small (`small_other`).
  An odd `r > 1` forces `v_p(n) = 1` (`odd_exponent`). Then `|∑ V_p| ≤ 1 / 2 + 2 / 6 < 1`.
* If some prime `P` has `r = 1` and `v_P(n) ≥ 2`, then `8 * v_P(n) ≤ P - 1` (`exponent_bound`,
  by quadratic reciprocity), so `-1 + 1 / P ≤ V_P ≤ 0` (`value_one`); every other prime has
  `r ≥ 2 * v_p(n)` (`other_ordinary`), so `-1 + 1 / P ≤ ∑ V_p < 1 / 2`.
-/

namespace A395746LeastPrime

/-- The `p`-part `p ^ v_p(n)` of `n`. -/
def part (n p : ℕ) := p ^ n.factorization p

lemma complement_eq {p r n : ℕ} (h : part n p * (p^r + 1) = 2*n) :
    2*(n / part n p) = p^r+1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos n p)
  change part n p * (2 * (n / part n p)) = part n p * (p^r+1)
  calc
    _ = 2*(part n p * (n / part n p)) := by ring
    _ = 2*n := by rw [Nat.mul_div_cancel' (show part n p ∣ n from Nat.ordProj_dvd n p)]
    _ = _ := h.symm

/-- A prime factor `P` of an `n` with at least three has two others, `p < q`. Copied from the
proof of step oeis-a265402.R1.H1.R1.H2. -/
lemma two_other {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧ p ≠ P ∧ q ≠ P := by
  have hcard := Finset.card_erase_of_mem hP
  obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (show 1 < (n.primeFactors.erase P).card by omega)
  obtain ⟨hxP, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyP, hy⟩ := Finset.mem_erase.mp hy
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, hx, y, hy, hl, hxP, hyP⟩
  · exact ⟨y, hy, x, hx, hl, hyP, hxP⟩

lemma part_dvd_complement {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : q ≠ p) :
    part n q ∣ n/part n p :=
  Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd n q) (fun h =>
    hne.symm ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mp
      ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow h)))

lemma small_other {n p r : ℕ} (hc : 3 ≤ n.primeFactors.card) (hp : p ∈ n.primeFactors)
    (h : part n p * (p^r+1) = 2*n) :
    ∃ q ∈ n.primeFactors, q ≠ p ∧ (q+1)^2 ≤ p^r ∧ 2*(q*(q+1)) ≤ p^r+1 := by
  obtain ⟨q,hq,t,ht,hqt,hqp,htp⟩ := two_other hc hp
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hd (i : ℕ) (hi : i ∈ n.primeFactors) (hi' : i ≠ p) : i ∣ n/part n p :=
    (Nat.dvd_ordProj_of_dvd hn (Nat.prime_of_mem_primeFactors hi)
        (Nat.dvd_of_mem_primeFactors hi)).trans
      (part_dvd_complement hp hi hi')
  have hdiv :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors ht)).mpr hqt.ne).mul_dvd_of_dvd_of_dvd
        (hd q hq hqp) (hd t ht htp)
  have hle := Nat.le_of_dvd (Nat.ordCompl_pos p hn) hdiv
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  have he := complement_eq h
  change q*t ≤ n/part n p at hle
  refine ⟨q,hq,hqp, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left q (show q+1 ≤ t by omega),
    Nat.mul_le_mul_left q (show 2 ≤ q by omega)]

lemma even_bound_aux {p v q r d : ℕ} (pp : p.Prime) (hp : 2 < p) (hq : 1 < q) (hd : 0 < d)
    (hs : (q+1)^2 ≤ p^r) (hm : q^(2*d) ≡ 1 [MOD p^v]) : 2*v ≤ r*d := by
  have h1 : 1 < q^d := one_lt_pow₀ hq hd.ne'
  have h2 : 1 ≤ q^(2*d) := (one_lt_pow₀ hq (show 2*d ≠ 0 by omega)).le
  have hdiv := (Nat.modEq_iff_dvd' h2).mp hm.symm
  have he : q^(2*d)-1 = (q^d+1)*(q^d-1) := by
    rw [mul_comm 2 d, pow_mul, sq, mul_self_tsub_one]
  rw [he] at hdiv
  have hbound : p^v ≤ q^d+1 := by
    by_cases ha : p ∣ q^d+1
    · have hnd : ¬ p ∣ q^d-1 := by
        intro hh
        have htwo := Nat.dvd_sub ha hh
        rw [show q^d+1-(q^d-1)=2 by omega] at htwo
        exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) htwo)
      exact Nat.le_of_dvd (by omega)
            ((pp.coprime_pow_of_not_dvd hnd).symm.dvd_of_dvd_mul_right hdiv)
    · have hle := Nat.le_of_dvd (by omega : 0 < q^d-1)
          ((pp.coprime_pow_of_not_dvd ha).symm.dvd_of_dvd_mul_left hdiv)
      omega
  have hlt : q^d < (q+1)^d := Nat.pow_lt_pow_left (Nat.lt_succ_self q) hd.ne'
  have hb : p^v ≤ (q+1)^d := by omega
  apply (Nat.pow_le_pow_iff_right pp.one_lt).mp
  calc
    p^(2*v) = (p^v)^2 := by rw [mul_comm, pow_mul]
    _ ≤ ((q+1)^d)^2 := Nat.pow_le_pow_left hb 2
    _ = ((q+1)^2)^d := by rw [← pow_mul, ← pow_mul, mul_comm d 2]
    _ ≤ (p^r)^d := Nat.pow_le_pow_left hs d
    _ = p^(r*d) := (pow_mul ..).symm

/-- No prime factor of `n` divides the exponent of any prime factor of `n`. -/
theorem exponent_coprime {n p q r : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hr : 0 < r)
    (h : q ^ n.factorization q * (q^r + 1) = 2*n) : ¬ p ∣ r := by
  rintro ⟨k,hk⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp_all
  have hb := (odd_prime_gt_two hn hq).trans_le
      (le_self_pow (Nat.prime_of_mem_primeFactors hq).pos hk0)
  obtain ⟨t,ht,hd,hm⟩ :=
      cyclotomic_prime (Nat.prime_of_mem_primeFactors hp) (odd_prime_gt_two hn hp) hb
  have hdiv : t ∣ q^r + 1 := by simpa [hk, mul_comm p k, pow_mul] using hd
  have ht2 : 2 < t := by
    by_contra! hle
    have := ht.two_le
    have := odd_prime_gt_two hn hp
    rw [Nat.mod_eq_of_lt (by omega)] at hm
    omega
  exact no_prime_one_mod hn he hp (prime_mem_of_dvd_shift hn ht ht2 h hdiv) hm

theorem lift_sub_one {p x m v : ℕ} (pp : p.Prime) (hp : 2 < p) (hx : 1 < x)
    (hp1 : p ∣ x-1) (hm : 0 < m) (hnm : ¬ p ∣ m) (hd : p^v ∣ x^m-1) : p^v ∣ x-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hnx : ¬ p ∣ x := by
    intro h
    have hdiv := Nat.dvd_sub h hp1
    rw [show x-(x-1) = 1 by omega] at hdiv
    exact pp.not_dvd_one hdiv
  have hxpow := one_lt_pow₀ hx hm.ne'
  have hv := padicValNat.pow_sub_pow (p := p)
      (Nat.odd_iff.mpr (pp.eq_two_or_odd.resolve_left (by omega))) hx hp1 hnx hm.ne'
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hnm, add_zero] at hv
  rwa [pp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_def _ pp, ← hv,
    ← Nat.factorization_def _ pp, ← pp.pow_dvd_iff_le_factorization (by omega)]

/-- A congruence `q ^ d ≡ 1` modulo `p` lifts to the full `p`-part of `n`. -/
theorem raise_root {n p q r d : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) (hr : 0 < r)
    (h : q ^ n.factorization q * (q^r + 1) = 2*n) (hD : 0 < d)
    (hd : q^d ≡ 1 [MOD p]) : q^d ≡ 1 [MOD p^n.factorization p] := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hx := one_lt_pow₀ qp.one_lt hD.ne'
  have hmod := pow_dvd_other hp hq hne h
  have hmod2 : p^n.factorization p ∣ q^(2*r)-1 := by
    rw [mul_comm 2 r, pow_mul, sq, mul_self_tsub_one]
    exact dvd_mul_of_dvd_left hmod _
  have hpow : q^(2*r) ≡ 1 [MOD p^n.factorization p] :=
    (Nat.modEq_iff_dvd' (one_le_pow₀ qp.one_lt.le : 1 ≤ q^(2*r))).mpr hmod2 |>.symm
  have hlast := hpow.pow d
  rw [one_pow, ← pow_mul, mul_comm (2*r) d, pow_mul] at hlast
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hx.le] at hd ⊢
  apply lift_sub_one pp (odd_prime_gt_two hn hp) hx hd (by omega : 0 < 2*r)
  · intro hf
    rcases pp.dvd_mul.mp hf with hf | hf
    · have := Nat.le_of_dvd (by decide : 0 < 2) hf; have := odd_prime_gt_two hn hp; omega
    · exact exponent_coprime hn he hp hq hr h hf
  · exact (Nat.modEq_iff_dvd' (one_lt_pow₀ hx (by omega : 2*r ≠ 0)).le).mp hlast.symm

lemma roots_on_divisors {n p : ℕ} (hn : Odd n) (he : Equations n) (hp : p ∈ n.primeFactors) :
    ∀ d, d ∣ n/part n p → d^(p-1) ≡ 1 [MOD part n p] := by
  apply induction_on_primes
  · intro hd
    have hf := Nat.ordCompl_pos p hn.pos.ne'
    change 0 < n/part n p at hf
    exact False.elim (hf.ne' (by simpa only [zero_dvd_iff] using hd))
  · intro _; simp only [one_pow]; exact Nat.ModEq.refl _
  · intro q d qp ih hd
    have hqc := (dvd_mul_right q d).trans hd
    have hq : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨qp,hqc.trans (Nat.ordCompl_dvd n p),hn.pos.ne'⟩
    have hne : p ≠ q := by
      rintro rfl
      exact Nat.not_dvd_ordCompl (Nat.prime_of_mem_primeFactors hp) hn.pos.ne' hqc
    obtain ⟨s,hs,hqs⟩ := he q hq
    have pp := Nat.prime_of_mem_primeFactors hp
    have hm := raise_root hn he hp hq hne hs hqs (show 0 < p-1 by have := pp.two_le; omega)
      (Nat.ModEq.pow_card_sub_one_eq_one pp ((Nat.coprime_primes qp pp).mpr hne.symm))
    simpa [mul_pow,part] using hm.mul (ih ((dvd_mul_left d q).trans hd))

lemma odd_exponent {n p r : ℕ} (hn : Odd n) (he : Equations n) (hp : p ∈ n.primeFactors)
    (hr : Odd r) (hr1 : 1 < r) (h : part n p * (p^r+1) = 2*n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have ha := pp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨d,hd⟩ : p+1 ∣ p^r+1 := by simpa using hr.nat_add_dvd_pow_add_pow p 1
  have heq := complement_eq h
  have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have hdc : d ∣ n/part n p := by
    refine ⟨(p+1)/2, ?_⟩
    have hh : p+1 = 2*((p+1)/2) := by omega
    rw [hd,hh] at heq
    nlinarith only [heq]
  have hx : 1 < d := by
    have hpow := Nat.pow_lt_pow_right pp.one_lt hr1
    rw [pow_one] at hpow
    by_contra! hle
    have := Nat.mul_le_mul_left (p+1) hle
    omega
  have hpown : p ∣ p^r := dvd_pow_self _ hr.pos.ne'
  have hmod : d ≡ 1 [MOD p] := by
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hpown).add_right 1
    have h2 := ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1).mul_right d
    rw [hd] at h1
    simpa using h2.symm.trans h1
  have hroot := roots_on_divisors hn he hp d hdc
  have hpm : ¬ p ∣ p-1 := fun h' => by have := Nat.le_of_dvd (by omega : 0 < p-1) h'; omega
  have hu := lift_sub_one pp hp2 hx ((Nat.modEq_iff_dvd' hx.le).mp hmod.symm)
    (show 0 < p-1 by omega) hpm
        ((Nat.modEq_iff_dvd' (one_le_pow₀ hx.le : 1 ≤ d^(p-1))).mp hroot.symm)
  have hd1 := ((Nat.modEq_iff_dvd' hx.le).mpr hu).symm
  by_contra hbad
  have ha2 : 2 ≤ n.factorization p := by omega
  have hsq := hd1.of_dvd (pow_dvd_pow p ha2)
  have he1 := hsq.mul_left (p+1)
  rw [← hd, mul_one] at he1
  have hzero := (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p (show 2 ≤ r by omega))).add_right 1
  have hres : 1 ≡ p+1 [MOD p^2] := by simpa using hzero.symm.trans he1
  have hdiv := (Nat.modEq_iff_dvd' (by omega)).mp hres
  simp at hdiv
  have hle := Nat.le_of_dvd pp.pos hdiv
  nlinarith

/-- `4 * v_p(n) ≤ r * (p - 1)`, and `8 * v_p(n) ≤ p - 1` when `r = 1`. -/
lemma exponent_bound {n p r : ℕ} (hn : Odd n) (he : Equations n) (hc : 3 ≤ n.primeFactors.card)
    (hfour : ∀ q ∈ n.primeFactors, q%4=1) (hp : p ∈ n.primeFactors) (h : part n p * (p^r+1)=2*n) :
    4*n.factorization p ≤ r*(p-1) ∧ (r=1 → 8*n.factorization p ≤ p-1) := by
  obtain ⟨q,hq,hne,hs,_⟩ := small_other hc hp h
  obtain ⟨s,hsp,hqs⟩ := he q hq
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact q.Prime := ⟨qp⟩
  have hp2 := odd_prime_gt_two hn hp
  have hq2 := odd_prime_gt_two hn hq
  have hp4 := hfour p hp
  have hq4 := hfour q hq
  have hhalf : p-1=2*((p-1)/2) := by omega
  have hquarter : (p-1)/2=2*((p-1)/4) := by omega
  have hroot := raise_root hn he hp hq hne.symm hsp hqs (show 0 < p-1 by omega)
    (Nat.ModEq.pow_card_sub_one_eq_one pp ((Nat.coprime_primes qp pp).mpr hne))
  rw [hhalf] at hroot
  have hb := even_bound_aux pp hp2 qp.one_lt (by omega) hs hroot
  constructor
  · calc
      _ ≤ 2*(r*((p-1)/2)) := by omega
      _ = r*(p-1) := by
        conv_rhs => rw [hhalf]
        ring
  · rintro rfl
    have hpd := pow_dvd_other hq hp hne h
    have hqdiv := (Nat.dvd_ordProj_of_dvd hn.pos.ne' qp (Nat.dvd_of_mem_primeFactors hq)).trans hpd
    rw [pow_one] at hqdiv hs
    have hcast := (ZMod.natCast_eq_zero_iff _ q).mpr hqdiv
    push_cast at hcast
    have hcast' : (p : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hcast
    have hsq : IsSquare (q : ZMod p) :=
        (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by omega)).mpr
      (by rw [hcast']; exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
    obtain ⟨y,hy⟩ := hsq
    have hyn : y ≠ 0 := by
      intro h0; rw [h0,zero_mul] at hy
      exact hne.symm ((Nat.prime_dvd_prime_iff_eq pp qp).mp ((ZMod.natCast_eq_zero_iff q p).mp hy))
    have hmq : q^((p-1)/2) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [hy, ← sq, ← pow_mul, ← hhalf]
      exact ZMod.pow_card_sub_one_eq_one hyn
    have hroot2 := raise_root hn he hp hq hne.symm hsp hqs (show 0 < (p-1)/2 by omega) hmq
    rw [hquarter] at hroot2
    have hb2 := even_bound_aux (r := 1) pp hp2 qp.one_lt (by omega) (by simpa using hs) hroot2
    omega

/-- `(-1) ^ k * coeff x k`, which is nonnegative for `x ≥ 1` (`magnitude_bounds`). -/
def magnitude (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => ((k : ℤ)+2)*x^(k+1) - magnitude x k

/-- The degree-`k` truncation `∑ j ≤ k, (-1) ^ j * (j + 1) * x ^ j` of the power series of
`(1 + x)⁻²` (see `coeff_id`). -/
def coeff (x : ℤ) (k : ℕ) : ℤ := (-1)^k * magnitude x k

lemma magnitude_bounds {x : ℤ} (hx : 1 ≤ x) (k : ℕ) :
    0 ≤ magnitude x k ∧ magnitude x k ≤ ((k : ℤ)+1)*x^k := by
  induction k with
  | zero => simp [magnitude]
  | succ k ih =>
    have hle : x^k ≤ x^(k+1) := pow_le_pow_right₀ hx (Nat.le_succ k)
    have hc := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (k : ℤ)+1)
    have hpos : 0 ≤ x^(k+1) := by positivity
    rw [magnitude, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

lemma coeff_abs {x : ℤ} (hx : 1 ≤ x) (k : ℕ) : |coeff x k| ≤ ((k : ℤ)+1)*x^k := by
  rw [coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (magnitude_bounds hx k).1]
  exact (magnitude_bounds hx k).2

lemma coeff_id (x : ℤ) (k : ℕ) :
    (x+1)^2 * coeff x k = 1 + (-1)^k*x^(k+1)*(((k : ℤ)+2)+((k : ℤ)+1)*x) := by
  unfold coeff
  induction k with
  | zero => simp [magnitude]; ring
  | succ k ih =>
    rw [magnitude, Nat.cast_succ, pow_succ (-1 : ℤ) k, pow_succ x (k+1)]
    linear_combination ih

/-- The least `k` with `2 * v ≤ r * (k + 1)` (`idx_bounds`). -/
def idx (v r : ℕ) := (2*v-1)/r

lemma idx_bounds {v r : ℕ} (hv : 0 < v) (hr : 0 < r) :
    r*(idx v r) < 2*v ∧ 2*v ≤ r*(idx v r+1) := by
  have h1 := Nat.div_mul_le_self (2*v-1) r
  have h2 := Nat.lt_mul_div_succ (2*v-1) hr
  unfold idx
  rw [mul_comm] at h1
  omega

/-- The summand at `p`: `1` modulo `(part n p) ^ 2`, `0` modulo the square of any other part. -/
def term (n p r : ℕ) : ℤ := (2*(n/part n p) : ℕ)^2 * coeff ((p : ℤ)^r) (idx (n.factorization p) r)

/-- `term n p r / n ^ 2` (`term_eq`). -/
def value (p v r : ℕ) : ℚ := 4*(coeff ((p : ℤ)^r) (idx v r) : ℚ)/((p : ℚ)^v)^2

lemma term_eq {n p r : ℕ} : (term n p r : ℚ) = (n : ℚ)^2 * value p (n.factorization p) r := by
  have hpos := Nat.ordProj_pos n p
  have hcast : (0 : ℚ) < (p : ℚ)^n.factorization p := by exact_mod_cast hpos
  simp only [term, value, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_div (show part n p ∣ n from Nat.ordProj_dvd n p)
      (by exact_mod_cast hpos.ne' : (part n p : ℚ) ≠ 0)]
  simp only [part, Nat.cast_pow]
  field_simp
  ring

lemma value_gap {p v r b : ℕ} (hp : 1 < p) (_hv : 0 < v)
    (hg : r*idx v r + b ≤ 2*v) :
    |value p v r| ≤ (4*((idx v r : ℚ)+1))/(p : ℚ)^b := by
  have hpp : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hx : (1 : ℤ) ≤ (p : ℤ)^r := one_le_pow₀ (by exact_mod_cast hp.le)
  have hh := coeff_abs hx (idx v r)
  have hb : |(coeff ((p : ℤ)^r) (idx v r) : ℚ)| ≤ ((idx v r : ℚ)+1)*((p : ℚ)^r)^idx v r :=
      by exact_mod_cast hh
  have he : (p : ℚ)^(r*idx v r+b) ≤ (p : ℚ)^(2*v) := pow_le_pow_right₀ (by exact_mod_cast hp.le) hg
  rw [pow_add,pow_mul,mul_comm 2 v,pow_mul] at he
  rw [value,abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ 4), abs_of_nonneg (sq_nonneg ((p : ℚ)^v))]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (4*(((idx v r : ℚ)+1)*((p : ℚ)^r)^idx v r))*(p : ℚ)^b := by gcongr
    _ = (4*((idx v r : ℚ)+1))*(((p : ℚ)^r)^idx v r*(p : ℚ)^b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma value_ordinary {p v r : ℕ} (hp : 1 < p) (hv : 0 < v) (hr : 2*v ≤ r) :
    0 ≤ value p v r ∧ |value p v r| ≤ 4/(p : ℚ)^2 := by
  have hi : idx v r = 0 := Nat.div_eq_of_lt (by omega)
  constructor
  · simp only [value, hi, coeff, pow_zero, magnitude, one_mul, Int.cast_one]; positivity
  · have hg : r*idx v r+2 ≤ 2*v := by rw [hi]; omega
    simpa [hi] using value_gap hp hv hg

lemma value_even {p v r : ℕ} (hp : 1 < p) (hp4 : p%4=1) (hv : 0 < v) (hr : 0 < r)
    (hre : Even r) (hb : 4*v ≤ r*(p-1)) :
    |value p v r| ≤ 4/(p : ℚ)^2 + 1/6 := by
  obtain ⟨k,hk⟩ := hre
  obtain ⟨hi,_⟩ := idx_bounds hv hr
  have hg : r*idx v r + 2 ≤ 2*v := by rw [hk,add_mul] at hi ⊢; omega
  have hrd : r*(2*idx v r) < r*(p-1) := by nlinarith only [hi,hb]
  have hidx := Nat.lt_of_mul_lt_mul_left hrd
  have hj : 2*(idx v r+1) ≤ p-1 := by omega
  have hnat : 2*(idx v r+1)+1 ≤ p := by omega
  have hcast : (2 : ℚ)*((idx v r : ℚ)+1)+1 ≤ (p : ℚ) := by exact_mod_cast hnat
  apply (value_gap hp hv hg).trans
  have hpos : 0 < (p : ℚ)^2 := by positivity
  field_simp
  nlinarith [sq_nonneg ((p : ℚ)-6)]

lemma value_one {p v : ℕ} (hp : 1 < p) (hv : 0 < v) (hb : 8*v ≤ p-1) :
    -1+1/(p : ℚ) ≤ value p v 1 ∧ value p v 1 ≤ 0 := by
  have hi : idx v 1 = 2*v-1 := by simp [idx]
  have hj : Odd (idx v 1) := ⟨v-1, by omega⟩
  have hneg : (-1 : ℤ)^(idx v 1) = -1 := hj.neg_one_pow
  have hx : 1 ≤ (p : ℤ)^1 := by rw [pow_one]; exact_mod_cast hp.le
  have hcoeff : coeff ((p : ℤ)^1) (idx v 1) ≤ 0 := by
    rw [coeff,hneg,neg_one_mul]; linarith [(magnitude_bounds hx (idx v 1)).1]
  have hvn : value p v 1 ≤ 0 := by
    unfold value
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    exact_mod_cast hcoeff
  refine ⟨?_,hvn⟩
  have hg : 1*idx v 1 + 1 ≤ 2*v := by omega
  have hh := value_gap hp hv hg
  rw [pow_one,abs_of_nonpos hvn] at hh
  have hj' : 4*(idx v 1+1)+1 ≤ p := by omega
  have hj'' : 4*((idx v 1 : ℚ)+1)+1 ≤ p := by exact_mod_cast hj'
  have hpq : 0 < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have := (le_div_iff₀ hpq).mp hh
  field_simp
  nlinarith

lemma integral_crt_aux {a b : ℤ} {n : ℕ} (s : Finset ℕ) (ht : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, a ≡ b [ZMOD ((part n p)^2 : ℕ)]) : a ≡ b [ZMOD (∏ p ∈ s, (part n p)^2 : ℕ)] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert p s hn ih =>
    rw [Finset.prod_insert hn, Nat.cast_mul]
    have hco : Nat.Coprime ((part n p)^2) (∏ q ∈ s, (part n q)^2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      unfold part
      rw [← pow_mul, ← pow_mul]
      exact Nat.coprime_pow_primes _ _ (ht p (by simp)) (ht q (by simp [hq]))
          (fun he => hn (he ▸ hq))
    apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa only [Int.natAbs_natCast] using hco)).mp
    exact ⟨h p (by simp), ih (fun q hq => ht q (by simp [hq])) (fun q hq => h q (by simp [hq]))⟩

/-- The sum of the terms, `1` modulo `n ^ 2` (`total_crt`). -/
def total (n : ℕ) (r : ℕ → ℕ) : ℤ := ∑ p ∈ n.primeFactors, term n p (r p)

lemma total_crt {n : ℕ} (hn : n ≠ 0) (r : ℕ → ℕ) (hr : ∀ p ∈ n.primeFactors, 0 < r p)
    (he : ∀ p ∈ n.primeFactors, part n p * (p^(r p)+1) = 2*n) : total n r ≡ 1 [ZMOD (n : ℤ)^2] := by
  have hh : ∀ p ∈ n.primeFactors, total n r ≡ 1 [ZMOD ((part n p)^2 : ℕ)] := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hv := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlocal : term n p (r p) ≡ 1 [ZMOD ((part n p)^2 : ℕ)] := by
      have hi := (idx_bounds hv (hr p hp)).2
      have hdiv : ((part n p)^2 : ℕ) ∣ (p^(r p))^(idx (n.factorization p) (r p)+1) := by
        rw [part, ← pow_mul, ← pow_mul, mul_comm (n.factorization p) 2]
        exact pow_dvd_pow _ hi
      have hd : (((part n p)^2 : ℕ) : ℤ) ∣ ((p : ℤ)^(r p))^(idx (n.factorization p) (r p)+1) :=
          by exact_mod_cast hdiv
      unfold term
      rw [complement_eq (he p hp)]
      push_cast
      rw [coeff_id]
      apply Int.modEq_iff_dvd.mpr
      rw [show ∀ a : ℤ, 1-(1+a) = -a by intro; ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    apply Int.ModEq.trans _ hlocal
    apply Int.sum_modEq_single (fun h => False.elim (h hp))
    intro q hq hne
    have hdiv := pow_dvd_pow_of_dvd ((part_dvd_complement hq hp hne.symm).mul_left 2) 2
    have hz := Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [term] using hz.mul_right (coeff ((q : ℤ)^r q) (idx (n.factorization q) (r q)))
  have hm := integral_crt_aux _ (fun _ => Nat.prime_of_mem_primeFactors) hh
  have heprod : (∏ p ∈ n.primeFactors, part n p) = n :=
      (Nat.prod_primeFactors_pow_factorization hn).symm
  simpa only [Finset.prod_pow, heprod, Nat.cast_pow] using hm

lemma total_even (n : ℕ) (r : ℕ → ℕ) : 2 ∣ total n r := by
  apply Finset.dvd_sum
  intro p _
  unfold term
  push_cast
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_right (2 : ℤ) _) (by decide : 2 ≠ 0)) _

lemma total_value (n : ℕ) (r : ℕ → ℕ) :
    (total n r : ℚ) = (n : ℚ)^2 * ∑ p ∈ n.primeFactors, value p (n.factorization p) (r p) := by
  simp only [total, Int.cast_sum, term_eq, Finset.mul_sum]

/-- No even integer strictly between `1 - m` and `m` is congruent to `1` modulo `m`. -/
lemma congruence_impossible {F m : ℤ} (hm : 0 < m) (he : 2 ∣ F) (h : F ≡ 1 [ZMOD m])
    (hlo : 1-m < F) (hhi : F < m) : False := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have ha := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm.le
    linarith
  · simp at hk; omega
  · have ha := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hm.le
    linarith

lemma cube_large {n p r : ℕ} (hp : p ∈ n.primeFactors) (h : part n p * (p^r+1) = 2*n)
    (hs : r < 2*n.factorization p) : n < (part n p)^3 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hlt := Nat.pow_lt_pow_right pp.one_lt hs
  have he : p^(2*n.factorization p) = (part n p)^2 := by rw [mul_comm,pow_mul]; rfl
  rw [he] at hlt
  have hh := Nat.mul_le_mul_left (part n p) (show p^r+1 ≤ (part n p)^2 by omega)
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  nlinarith only [h,hh,show 0 < n by omega]

/-- At most two prime factors have exponent `r < 2 * v_p(n)`. -/
lemma few_short {n : ℕ} (r : ℕ → ℕ) (he : ∀ p ∈ n.primeFactors, part n p*(p^(r p)+1)=2*n) :
    (n.primeFactors.filter (fun p => r p < 2*n.factorization p)).card ≤ 2 := by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hbad
  obtain ⟨ha,hra⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hrb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc,hrc⟩ := Finset.mem_filter.mp hc
  have hn := (Nat.mem_primeFactors.mp ha).2.2
  have hsub : ({a,b,c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset ({a,b,c} : Finset ℕ) n.primeFactors (part n) hsub
  have heprod : (∏ p ∈ n.primeFactors, part n p) = n :=
      (Nat.prod_primeFactors_pow_factorization hn).symm
  simp [hab,hac,hbc,heprod] at hprod
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod
  let m := min (part n a) (min (part n b) (part n c))
  have hm : n < m^3 := by
    dsimp [m]; rcases le_total (part n a) (min (part n b) (part n c)) with h | h
    · rw [min_eq_left h]; exact cube_large ha (he _ ha) hra
    · rw [min_eq_right h]; rcases le_total (part n b) (part n c) with h | h
      · rw [min_eq_left h]; exact cube_large hb (he _ hb) hrb
      · rw [min_eq_right h]; exact cube_large hc (he _ hc) hrc
  have hm1 : m ≤ part n a := min_le_left ..
  have hm2 : m ≤ part n b := (min_le_right ..).trans (min_le_left ..)
  have hm3 : m ≤ part n c := (min_le_right ..).trans (min_le_right ..)
  have hmul : m^3 ≤ part n a * (part n b * part n c) := by
    rw [show m^3=m*(m*m) by ring]
    exact Nat.mul_le_mul hm1 (Nat.mul_le_mul hm2 hm3)
  nlinarith

lemma other_ordinary {n p q s : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ p)
    (hv : 2 ≤ n.factorization p) (h : part n p*(p^1+1)=2*n)
    (hqs : part n q*(q^s+1)=2*n) : 2*n.factorization q ≤ s := by
  by_contra! hs
  have hl := cube_large hq hqs hs
  have hdiv := part_dvd_complement hp hq hne
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hle := Nat.le_of_dvd (Nat.ordCompl_pos p hn) hdiv
  change part n q ≤ n/part n p at hle
  have he := complement_eq h
  rw [pow_one] at he
  have hpa : p^2 ≤ part n p := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hv
  have hC : n/part n p ≤ p := by omega
  have hqA : (part n q)^2 ≤ part n p := (Nat.pow_le_pow_left (hle.trans hC) 2).trans hpa
  have heq : part n p * (n/part n p)=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hmul := Nat.mul_le_mul hqA hle
  nlinarith only [hmul,heq,hl]

/-- `∑ k < m, 4 / (2 * k + 5) ^ 2 ≤ 1 / 2 - 1 / (m + 2)`, by telescoping. Adapted from
`reciprocal_bound` in the proof of step oeis-a265402.R1.H1.R1.H2 (there with `2 * k + 3`). -/
lemma reciprocal_bound (m : ℕ) :
    (∑ k ∈ Finset.range m, (4 : ℚ) / (2 * (k : ℚ) + 5)^2) ≤ 1/2 - 1 / ((m : ℚ) + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (4 : ℚ) / (2 * (m : ℚ) + 5)^2 ≤
        1 / ((m : ℚ) + 2) - 1 / ((m : ℚ) + 2 + 1) := by
      have hm : 0 ≤ (m : ℚ) := by positivity
      field_simp
      nlinarith
    rw [show (m : ℚ)+1+2 = (m : ℚ)+2+1 by ring]
    linarith

lemma baseline {n : ℕ} (ho : Odd n) (hf : ∀ p ∈ n.primeFactors, p%4=1) :
    (∑ p ∈ n.primeFactors, (4 : ℚ)/(p : ℚ)^2) < 1/2 := by
  have sub : n.primeFactors ⊆ (Finset.range n).image (fun k : ℕ => (2*k+5 : ℕ)) := by
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd ho.pos hd
    have hpne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hd))
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hpne)
    have := hf p hp
    have := hpr.two_le
    exact Finset.mem_image.mpr ⟨(p-5)/2, Finset.mem_range.mpr (by omega), by omega⟩
  calc
      _ ≤ ∑ p ∈ (Finset.range n).image (fun k : ℕ => (2*k+5 : ℕ)), (4 : ℚ) / (p : ℚ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range n, (4 : ℚ) / (2 * (k : ℚ) + 5)^2 := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 1/2 - 1 / ((n : ℚ) + 2) := reciprocal_bound n
      _ < 1/2 := sub_lt_self _ (by positivity)

lemma moderate_bound {n p r : ℕ} (hn : Odd n) (he : Equations n) (hc : 3 ≤ n.primeFactors.card)
    (hf : ∀ q ∈ n.primeFactors, q%4=1) (hp : p ∈ n.primeFactors) (hr : 0 < r)
    (h : part n p*(p^r+1)=2*n) (hbad : ¬(r=1 ∧ 2 ≤ n.factorization p)) :
    |value p (n.factorization p) r| ≤ 4/(p : ℚ)^2 +
        (if r < 2*n.factorization p then 1/6 else 0) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hv := pp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with hs
  · by_cases h1 : r=1
    · subst r
      have hv1 : n.factorization p=1 := by omega
      obtain ⟨q,hq,_,_,hh⟩ := small_other hc hp h
      rw [pow_one] at hh
      have hq5 : 5 ≤ q := by
          have := (Nat.prime_of_mem_primeFactors hq).two_le; have := hf q hq; omega
      have hp48 : 48 ≤ p := by nlinarith [Nat.mul_le_mul hq5 (by omega : 6 ≤ q+1)]
      rw [hv1]
      have hg : 1*idx 1 1+1 ≤ 2*1 := by decide
      have hb := value_gap pp.one_lt (by decide : 0<1) hg
      norm_num [idx] at hb
      apply hb.trans
      have hpos : 0 < (p : ℚ) := by exact_mod_cast pp.pos
      have h48 : (48 : ℚ) ≤ p := by exact_mod_cast hp48
      have hfrac : (8 : ℚ)/p ≤ 1/6 := by apply (div_le_iff₀ hpos).mpr; linarith
      linarith [show (0 : ℚ) ≤ 4/(p : ℚ)^2 by positivity]
    · rcases Nat.even_or_odd r with hre | hro
      · exact value_even pp.one_lt (hf p hp) hv hr hre (exponent_bound hn he hc hf hp h).1
      · have hv1 := odd_exponent hn he hp hro (by omega) h
        omega
  · simpa using (value_ordinary pp.one_lt hv (by omega : 2*n.factorization p ≤ r)).2

/-- The system has no solution in which every prime factor is 1 modulo 4. -/
lemma all_one_four {n : ℕ} (hn : Odd n) (he : Equations n) (hc : 3 ≤ n.primeFactors.card)
    (hf : ∀ q ∈ n.primeFactors, q%4=1) : False := by
  classical
  let r : ℕ → ℕ := fun p => if hp : p ∈ n.primeFactors then (he p hp).choose else 1
  have hspec (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < r p ∧ part n p*(p^(r p)+1)=2*n := by
    simp only [r,dif_pos hp,part]
    have hw := (he p hp).choose_spec
    exact ⟨lt_of_lt_of_le Nat.zero_lt_one hw.1,hw.2⟩
  have hh := fun p hp => (hspec p hp).2
  have hr := fun p hp => (hspec p hp).1
  have hcrt := total_crt hn.pos.ne' r hr hh
  have hscale := total_value n r
  have hbase := baseline hn hf
  let V : ℕ → ℚ := fun q => value q (n.factorization q) (r q)
  let B : ℕ → ℚ := fun q => 4/(q : ℚ)^2
  change (total n r : ℚ) = (n : ℚ)^2 * ∑ p ∈ n.primeFactors, V p at hscale
  change (∑ p ∈ n.primeFactors, B p) < 1/2 at hbase
  obtain ⟨p₀,hp₀⟩ := Finset.card_pos.mp (show 0 < n.primeFactors.card by omega)
  have hn5 : 5 ≤ n := by
    have hl := Nat.le_of_dvd hn.pos (Nat.dvd_of_mem_primeFactors hp₀)
    have := hf p₀ hp₀
    have := (Nat.prime_of_mem_primeFactors hp₀).two_le
    omega
  have hsq : (25 : ℚ) ≤ (n : ℚ)^2 := by exact_mod_cast (Nat.pow_le_pow_left hn5 2)
  have hlim : 1-(n : ℚ)^2 < (total n r : ℚ) ∧ (total n r : ℚ) < (n : ℚ)^2 := by
    by_cases hb : ∃ p ∈ n.primeFactors, r p=1 ∧ 2 ≤ n.factorization p
    · obtain ⟨P,hP,hrP,hvP⟩ := hb
      have hP' := hh P hP
      rw [hrP] at hP'
      have hB := (exponent_bound hn he hc hf hP hP').2 rfl
      have hPval := value_one
          (Nat.prime_of_mem_primeFactors hP).one_lt (by omega : 0 < n.factorization P) hB
      have hPv : -1+1/(P : ℚ) ≤ V P ∧ V P ≤ 0 := by simpa [V,hrP] using hPval
      have hnP : P ≤ n := Nat.le_of_dvd hn.pos (Nat.dvd_of_mem_primeFactors hP)
      have hlarge : (1 : ℚ) < (n : ℚ)^2/P := by
        apply (lt_div_iff₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hP).pos)).mpr
        have hp' : (P : ℚ) ≤ n := by exact_mod_cast hnP
        have h5' : (5 : ℚ) ≤ n := by exact_mod_cast hn5
        nlinarith
      have hoth (q : ℕ) (hq : q ∈ n.primeFactors.erase P) : 0 ≤ V q ∧ V q ≤ B q := by
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        have hor := other_ordinary hP hq hne hvP hP' (hh q hq)
        have hqq := Nat.prime_of_mem_primeFactors hq
        have hvq := hqq.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
        have hval := value_ordinary hqq.one_lt hvq hor
        exact ⟨hval.1,(le_abs_self _).trans hval.2⟩
      have hsum0 := Finset.sum_nonneg (fun q hq => (hoth q hq).1)
      have hsumB := Finset.sum_le_sum (fun q hq => (hoth q hq).2)
      rw [← Finset.sum_erase_add _ _ hP] at hscale hbase
      have hBP : 0 ≤ B P := by dsimp [B]; positivity
      have hlow :=
          mul_le_mul_of_nonneg_left
            (show -1+1/(P : ℚ) ≤ (∑ q ∈ n.primeFactors.erase P,V q)+V P by linarith [hPv.1])
            (sq_nonneg (n : ℚ))
      have hupp :=
          mul_le_mul_of_nonneg_left
            (show (∑ q ∈ n.primeFactors.erase P,V q)+V P ≤ 1/2 by linarith [hPv.2])
            (sq_nonneg (n : ℚ))
      have hleft : (n : ℚ)^2*(-1+1/(P : ℚ)) = -(n : ℚ)^2+(n : ℚ)^2/P := by ring
      constructor <;> linarith
    · have hm (p : ℕ) (hp : p ∈ n.primeFactors) := moderate_bound hn he hc hf hp (hr p hp) (hh p hp)
            (fun hx => hb ⟨p,hp,hx⟩)
      have hsum := Finset.sum_le_sum hm
      change (∑ p ∈ n.primeFactors, |V p|) ≤
          ∑ p ∈ n.primeFactors, (B p + if r p < 2*n.factorization p then 1/6 else 0) at hsum
      rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard := few_short r hh
      have hcard' : ((n.primeFactors.filter (fun p => r p < 2*n.factorization p)).card : ℚ) ≤ 2 :=
          by exact_mod_cast hcard
      have habs := (Finset.abs_sum_le_sum_abs V n.primeFactors).trans hsum
      have hl := neg_abs_le (∑ p ∈ n.primeFactors, V p)
      have hh' := le_abs_self (∑ p ∈ n.primeFactors, V p)
      have hlow :=
          mul_le_mul_of_nonneg_left (show -(5/6 : ℚ) ≤ ∑ p ∈ n.primeFactors, V p by linarith)
            (sq_nonneg (n : ℚ))
      have hupp :=
          mul_le_mul_of_nonneg_left (show (∑ p ∈ n.primeFactors,V p) ≤ 5/6 by linarith)
            (sq_nonneg (n : ℚ))
      constructor <;> linarith
  exact congruence_impossible (by positivity : (0:ℤ)<(n:ℤ)^2) (total_even n r) hcrt
    (by exact_mod_cast hlim.1) (by exact_mod_cast hlim.2)

end A395746LeastPrime

theorem OMA.solution : OMA.R_oeis_a395746_R1.H2 := by
  apply OMA.R_oeis_a395746_R1_H2_R1.main _ A395746LeastPrime.least_case
  intro n hn hc _ _ he hf
  exact A395746LeastPrime.all_one_four hn he hc hf
