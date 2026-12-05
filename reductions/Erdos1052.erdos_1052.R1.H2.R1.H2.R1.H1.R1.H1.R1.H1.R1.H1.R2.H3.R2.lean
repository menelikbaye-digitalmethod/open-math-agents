import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-!
Write the binary exponent as `16m`. For each divisor `d` of the odd number `m`,
a prime of order `2d` for base 65536 divides the binary component. Complementary
divisors pair the lower half with the upper half. If every upper-half witness
is repeated, the upper half injects into the repeated primes. Above the
cutoff `m > 27164^2`, both 65537 and a second repeated prime at most 1738536
are too small to witness an upper-half divisor. This leaves at most 84 divisors.
Quadratic reciprocity and saturation at 3 put the simple witnesses in the
progression `1 mod 192d`.

The cyclotomic imprimitive-prime lemma comes from @sebastianbachmaier's proof
of the Schinzel variant of Erdős 977, via @JamesSlash and @Hankyone's proof of
Erdős 1052 R5.H1. The size and second-prime bounds are from @jakubkrcmar and
@RhizomeSlopGenerator (desk note 190225). The saturation argument at 3
is from @yuka30240, the binary-component divisibility from @lettucrisp, and the
finite product over bounded primes from @proxical.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R2

open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (one_sub_sum_mul_prod_le)

private lemma imprimitive_prime (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have :=  Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

/-- At base 65536 the elementary cyclotomic lower bound already exceeds every
prime factor of the index. Thus every index at least two has a primitive prime. -/
theorem primitive_order {k : ℕ} (hk : 2 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (65536 : ZMod q) = k := by
  let N := ((cyclotomic k ℤ).eval 65536).natAbs
  have lower : 65535 ^ k.totient < N := by
    simpa [N] using sub_one_pow_totient_lt_natAbs_cyclotomic_eval
      (n := k) (q := 65536) (by omega) (by decide)
  have hN : 1 < N := (Nat.one_le_pow _ _ (by decide : 0 < 65535)).trans_lt lower
  have oddN : ¬ 2 ∣ N := by
    have h := sub_dvd_eval_sub (65536 : ℤ) 0 (cyclotomic k ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    have h2 : (2 : ℤ) ∣ eval 65536 (cyclotomic k ℤ) - 1 :=
      (by decide : (2 : ℤ) ∣ 65536 - 0).trans h
    intro hd
    have h1 : (2 : ℤ) ∣ (1 : ℤ) := by
      simpa using dvd_sub (Int.natCast_dvd.mpr hd : (2 : ℤ) ∣ eval 65536 (cyclotomic k ℤ)) h2
    norm_num at h1
  by_contra! missing
  have bad (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) :
      q ∣ k ∧ (∀ p, p.Prime → p ∣ k → p ≤ q) ∧ ¬q^2 ∣ N := by
    have : Fact q.Prime := ⟨hq⟩
    have eval_dvd : (q : ℤ) ∣ eval 65536 (cyclotomic k ℤ) := Int.natCast_dvd.mpr hqN
    have hqk : q ∣ k := by
      by_contra hn
      have : NeZero (k : ZMod q) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
      have root : IsRoot (cyclotomic k (ZMod q)) (65536 : ZMod q) := by
        rw [IsRoot.def]
        have cast := cyclotomic.eval_apply (65536 : ℤ) k (Int.castRingHom (ZMod q))
        simp only [eq_intCast, Int.cast_ofNat] at cast
        rw [cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact eval_dvd
      exact missing q hq (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
    have restr := imprimitive_prime 65536 (by norm_num) k q (by omega) hq
      (fun he => oddN (he ▸ hqN)) hqk eval_dvd
    refine ⟨hqk, restr.1, fun hh => restr.2 ?_⟩
    exact_mod_cast (Int.natCast_dvd.mpr hh : ((q^2 : ℕ) : ℤ) ∣ eval 65536 (cyclotomic k ℤ))
  obtain ⟨q,hq,hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqk,largest,hsq⟩ := bad q hq hqN
  have unique {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : p = q := by
    obtain ⟨hpk,big,_⟩ := bad p hp hpN
    exact (largest p hp hpk).antisymm (big q hq hqk)
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd hN.ne_zero unique
  have hNq : N = q := by
    rcases le_or_gt 2 N.primeFactorsList.length with he | he
    · exact (hsq (eq ▸ pow_dvd_pow q he)).elim
    · have pos := (Nat.primeFactorsList_ne_nil N).mpr hN
      have len : N.primeFactorsList.length = 1 := by
        have := List.length_pos_iff.mpr pos
        omega
      simpa [len] using eq
  have hphi := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < k)) (Nat.totient_dvd_of_dvd hqk)
  rw [Nat.totient_prime hq] at hphi
  have hqpow : q ≤ 2 ^ (q-1) := by
    have : q - 1 < 2 ^ (q-1) := Nat.lt_two_pow_self
    have := hq.two_le
    omega
  have hle : q ≤ 65535 ^ k.totient :=
    (hqpow.trans (Nat.pow_le_pow_right (by decide) hphi)).trans (Nat.pow_le_pow_left (by decide) _)
  omega

theorem divisor_witness {m d : ℕ} (hm : Odd m) (hd : d ∈ m.divisors) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 65536 ^ m + 1 ∧ orderOf (65536 : ZMod q) = 2*d := by
  have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨q,hq,ord⟩ := primitive_order (k := 2*d) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,hu⟩ := Nat.dvd_of_mem_divisors hd
  have oddU := (Nat.odd_mul.mp (hu ▸ hm)).2
  have sq : ((65536 : ZMod q)^d) * (65536 : ZMod q)^d = 1 := by
    rw [← pow_add, ← two_mul, ← ord]
    exact pow_orderOf_eq_one _
  have ne : (65536 : ZMod q)^d ≠ 1 := by
    intro h
    have hv := orderOf_dvd_of_pow_eq_one h
    rw [ord] at hv
    have := Nat.le_of_dvd hdpos hv
    omega
  have neg := (mul_self_eq_one_iff.mp sq).resolve_left ne
  refine ⟨q, hq, (ZMod.natCast_eq_zero_iff _ _).mp ?_, ord⟩
  push_cast
  rw [hu, pow_mul, neg, oddU.neg_one_pow, neg_add_cancel]

private lemma sum_lower_product (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
    rw [Finset.sum_insert hy, Finset.prod_insert hy]
    have hy0 := hf y (Finset.mem_insert_self y S)
    have hs0 : ∀ z ∈ S, 0 ≤ f z := fun z hz => hf z (Finset.mem_insert_of_mem hz)
    have hs := Finset.sum_nonneg hs0
    calc
      1 + (f y + ∑ z ∈ S, f z) ≤ (1 + f y) * (1 + ∑ z ∈ S, f z) := by
        nlinarith only [mul_nonneg hy0 hs]
      _ ≤ (1 + f y) * ∏ z ∈ S, (1 + f z) :=
        mul_le_mul_of_nonneg_left (ih hs0) (by linarith)

-- The reciprocal-sum argument is due to @RhizomeSlopGenerator, note 190225.
lemma card_and_second {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hY : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) (hF : 65537 ∈ S) :
    S.card ≤ 44 ∧ ∃ z ∈ S, z ≠ 65537 ∧ z ≤ 1738536 := by
  have hL := one_sub_sum_mul_prod_le S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
  have hFive : (∑ z ∈ S, 5 / (z : ℚ)) = 5 * ∑ z ∈ S, 1 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [hFive] at hL
  have hT : (1 : ℚ) / 25005 < ∑ z ∈ S, 1 / (z : ℚ) := by
    by_contra! hsmall
    have hpos : 0 < 1 - 5 * ∑ z ∈ S, 1 / (z : ℚ) := by linarith only [hsmall]
    have hmul := mul_lt_mul_of_pos_left hY hpos
    nlinarith only [hL, hmul, hsmall]
  have hcard : S.card ≤ 44 := by
    by_contra! hbig
    have hk : (45 : ℚ) ≤ S.card := by
      exact_mod_cast (show 45 ≤ S.card by omega)
    have hp : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := by
      refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hW
      have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm z hz).2
      have hz0 : (0 : ℚ) < z := by linarith
      have hd : 0 < (z : ℚ) - 2 - S.card := by linarith
      rw [le_div_iff₀ hd]
      have he : (48 / (z : ℚ)) * (z : ℚ) = 48 := div_mul_cancel₀ _ (ne_of_gt hz0)
      have hnn : 0 ≤ (48 / (z : ℚ)) * (2 + (S.card : ℚ)) := by positivity
      nlinarith only [he, hnn, hk]
    have hs := sum_lower_product S (fun z => 48 / (z : ℚ)) (fun z _ => by positivity)
    have h48 : (∑ z ∈ S, 48 / (z : ℚ)) = 48 * ∑ z ∈ S, 1 / (z : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    rw [h48] at hs
    linarith only [hT, hs, hp]
  refine ⟨hcard, ?_⟩
  by_contra hnone
  have hterm : ∀ z ∈ S.erase 65537, 1 / (z : ℚ) ≤ 1 / 1738537 := by
    intro z hz
    have hm := Finset.mem_erase.mp hz
    have hn : ¬ z ≤ 1738536 := fun hle => hnone ⟨z, hm.2, hm.1, hle⟩
    have hzq : (1738537 : ℚ) ≤ z := by exact_mod_cast (show 1738537 ≤ z by omega)
    exact one_div_le_one_div_of_le (by norm_num) hzq
  have hrest : (∑ z ∈ S.erase 65537, 1 / (z : ℚ)) ≤
      ((S.erase 65537).card : ℚ) * (1 / 1738537) := by
    calc
      _ ≤ ∑ _z ∈ S.erase 65537, (1 : ℚ) / 1738537 := Finset.sum_le_sum hterm
      _ = _ := by simp [nsmul_eq_mul]
  have hecard : (S.erase 65537).card ≤ 43 := by
    rw [Finset.card_erase_of_mem hF]
    omega
  have hecardq : ((S.erase 65537).card : ℚ) ≤ 43 := by exact_mod_cast hecard
  have hadd : 1 / (65537 : ℚ) + (∑ z ∈ S.erase 65537, 1 / (z : ℚ)) =
      ∑ z ∈ S, 1 / (z : ℚ) :=
    Finset.add_sum_erase S (fun z => 1 / (z : ℚ)) hF
  linarith only [hT, hrest, hecardq, hadd]

private lemma binary_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have := mt (pp.pow_dvd_iff_le_factorization hn).mpr hsq
  omega

/-- The component of 5 already supplies the sole factor 3 on the right. -/
private theorem three_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs5, pow_one, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have both : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 3 ∣ 1 + p ^ n.factorization p)
      (by decide : 3 ∣ 1 + 5)).trans hprod
  exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left both)

private theorem order_from_square {M : Type*} [Monoid M] (x : M) {k : ℕ}
    (even_k : 2 ∣ k) (ord : orderOf (x^2) = k) : orderOf x = 2*k := by
  have hd : 2 ∣ orderOf x := even_k.trans (ord ▸ orderOf_pow_dvd (x := x) 2)
  have half := (orderOf_pow_of_dvd (x := x) (by decide : 2 ≠ 0) hd).symm.trans ord
  exact (Nat.mul_div_cancel' hd).symm.trans (congrArg (2 * ·) half)

private theorem order_from_power {M : Type*} [Monoid M] (x : M) (j : ℕ) {k : ℕ}
    (even_k : 2 ∣ k) (ord : orderOf (x^(2^j)) = k) : orderOf x = 2^j*k := by
  induction j generalizing k with
  | zero => simpa using ord
  | succ j ih =>
    have sq : orderOf ((x^(2^j))^2) = k := by rwa [← pow_mul, ← pow_succ]
    rw [ih (Nat.dvd_mul_right 2 k) (order_from_square _ even_k sq), pow_succ]
    ac_rfl

/-- Quadratic reciprocity gives a second factor of two in the index of a
primitive binary prime. -/
theorem primitive_progression {q d : ℕ} (hq : q.Prime) (hd : 0 < d)
    (ord : orderOf (65536 : ZMod q) = 2*d) : 64*d ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ (2^4 : ℕ) = 65536 := by norm_num
  have base : orderOf (2 : ZMod q) = 32*d := by
    have lift := order_from_power (2 : ZMod q) 4 (Nat.dvd_mul_right 2 d) (hpow ▸ ord)
    simpa only [show (2:ℕ)^4 = 16 by decide, ← Nat.mul_assoc] using lift
  have nz : (2 : ZMod q) ≠ 0 := by
    intro zero
    rw [zero, orderOf_zero] at base
    omega
  have div32 : 32*d ∣ q-1 := base ▸ ZMod.orderOf_dvd_card_sub_one nz
  have eight : 8 ∣ q-1 := ((by decide : 8 ∣ 32).trans (Nat.dvd_mul_right 32 d)).trans div32
  have qlo := hq.two_le
  have q8 : q % 8 = 1 := by omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl q8)
  have sq : x^2 = 2 := by simpa [pow_two] using hx.symm
  have xo : orderOf x = 2*(32*d) := order_from_square x
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 32) d) (sq ▸ base)
  have xn : x ≠ 0 := by rintro rfl; simp at sq; exact nz sq.symm
  have result := ZMod.orderOf_dvd_card_sub_one xn
  simpa only [xo, ← Nat.mul_assoc, show 2*32 = 64 by decide] using result

/-- The unique factor of three supplied by the component at five excludes primes
congruent to two modulo three from the simple primitive witnesses. -/
theorem simple_progression {n q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (size : ∀ p ∈ S, 128 ≤ p)
    (hq : q.Prime) (qn : q ∣ n) (eq : n.factorization q = 1)
    (dd : 0 < d) (nd : ¬3 ∣ d) (ord : orderOf (65536 : ZMod q) = 2*d) :
    192*d ∣ q-1 := by
  have div64 := primitive_progression hq dd ord
  have big : 64 ≤ q-1 := Nat.le_of_dvd (by have := hq.two_le; omega)
    ((Nat.dvd_mul_right 64 d).trans div64)
  have small_square (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (lt : p < 128) : ¬p^2 ∣ n :=
    fun sq => lt.not_ge (size p ((hs p).mpr ⟨hp,hp2,sq⟩))
  have nonthree := three_saturated hn (small_square 3 (by decide) (by decide) (by decide))
    h5 (small_square 5 (by decide) (by decide) (by decide))
    (Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩) (by omega : q ≠ 5)
  rw [eq,pow_one] at nonthree
  have nq : ¬3 ∣ q := fun h => (by omega : q ≠ 3) ((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 3) hq).mp h).symm
  have three : 3 ∣ q-1 := by omega
  have cop : Nat.Coprime 3 (64*d) :=
    (by decide : Nat.Coprime 3 64).mul_right ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd)
  simpa only [← Nat.mul_assoc, show 3*64 = 192 by decide] using cop.mul_dvd_of_dvd_of_dvd three div64

/-- Upper-half witnesses exceed the uniform bound for a second repeated prime. -/
theorem primitive_large {m q d : ℕ} (hm : 27164^2 < m) (hd : m ≤ d*d)
    (hq : q.Prime) (dpos : 0 < d) (ord : orderOf (65536 : ZMod q) = 2*d) :
    1738536 < q := by
  have lower : 27164 < d := by
    by_contra! small
    have := Nat.mul_self_le_mul_self small
    omega
  have size := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1)
    (primitive_progression hq dpos ord)
  omega

private lemma smooth_product_bound {m P : ℕ} (hm : m ≠ 0) (B : ℕ → ℕ)
    (h : ∀ r ∈ m.primeFactors, r ≤ P ∧ m.factorization r ≤ B r) :
    m ≤ ∏ r ∈ Finset.Icc 1 P, r ^ B r := by
  have sub : m.primeFactors ⊆ Finset.Icc 1 P := fun r hr =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).one_lt.le, (h r hr).1⟩
  calc
    m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
      Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ r ∈ m.primeFactors, r ^ B r := Finset.prod_le_prod' fun r hr =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (h r hr).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub fun r hr _ =>
      Nat.one_le_pow _ _ (Finset.mem_Icc.mp hr).1

/-- Complementing a divisor below the square root injects it into the upper half. -/
theorem pair_divisors {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ 2 * (m.divisors.filter fun d => m ≤ d*d).card := by
  classical
  have lower_le : (m.divisors.filter (fun d => ¬m ≤ d*d)).card ≤
      (m.divisors.filter (fun d => m ≤ d*d)).card := by
    apply Finset.card_le_card_of_injOn (fun d => m/d)
    · intro d hd
      obtain ⟨mem,small⟩ := Finset.mem_filter.mp hd
      have dvd := Nat.dvd_of_mem_divisors mem
      have prod := Nat.div_mul_cancel dvd
      have le : d ≤ m/d := by
        by_contra! h
        have := Nat.mul_le_mul_right d h.le
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm⟩,
        prod.symm.le.trans (Nat.mul_le_mul_left (m/d) le)⟩
    · intro d hd e he eq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1) hm
      exact h1.symm.trans ((congrArg (fun k => m/k) eq).trans h2)
  have := Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d => m ≤ d*d)
  omega

/-- Peeling off one prime strictly decreases the number of divisors. -/
theorem smooth_divisor_bound (m P : ℕ) (hm : m ≠ 0)
    (bounded : ∀ r ∈ m.primeFactors, r ≤ P) : m ≤ (P+1) ^ (m.divisors.card - 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · simp [one]
    let p := m.minFac
    let s := m / p
    have hp : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ m := Nat.minFac_dvd m
    have hs : 0 < s := Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hm)) hp.pos
    have hlt : s < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt
    have hsm : s ∣ m := Nat.div_dvd_of_dvd dvd
    have hprod : s*p = m := Nat.div_mul_cancel dvd
    have hsub := Nat.divisors_subset_of_dvd hm hsm
    have less : s.divisors.card < m.divisors.card := by
      apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
      refine ⟨m,Nat.mem_divisors_self _ hm, fun hmem => ?_⟩
      exact hlt.not_ge (Nat.divisor_le hmem)
    have pos : 0 < s.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hs.ne'⟩
    have step := ih s hlt hs.ne' (fun r hr =>
      bounded r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        (Nat.dvd_of_mem_primeFactors hr).trans hsm, hm⟩))
    have hP := bounded p (Nat.mem_primeFactors.mpr ⟨hp,dvd,hm⟩)
    calc
      m = s*p := hprod.symm
      _ ≤ (P+1) ^ (s.divisors.card - 1) * (P+1) := Nat.mul_le_mul step (by omega)
      _ = (P+1) ^ (s.divisors.card - 1 + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem cofactor_arithmetic {a : ℕ} (h32 : a % 32 = 16) (h48 : 48 ≤ a) :
    a = 16*(a/16) ∧ 3 ≤ a/16 ∧ Odd (a/16) :=
  ⟨by omega, by omega, Nat.odd_iff.mpr (by omega)⟩

/-- Bound the prime factors of upper-half divisors witnessed by a simple binary prime. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let m := a / 16
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ a → ¬ 7 ∣ a →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ a → ¬ 11 ∣ a →
    (17 ∣ a → 5441 ^ 2 ∣ n ∧ Even (n.factorization 5441)) →
    ∀ d ∈ m.divisors, m ≤ d * d → ∀ q : ℕ, q.Prime → q ∣ 2^a + 1 →
    n.factorization q = 1 → orderOf (65536 : ZMod q) = 2 * d → 192*d ∣ q-1 → ∀ r ∈ d.primeFactors, r ≤ P

/-- At each fixed prime, bound its multiplicity in these simple-prime orders. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → ∃ B : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let m := a / 16
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ a → ¬ 7 ∣ a →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ a → ¬ 11 ∣ a →
    (17 ∣ a → 5441 ^ 2 ∣ n ∧ Even (n.factorization 5441)) →
    ∀ d ∈ m.divisors, m ≤ d * d → ∀ q : ℕ, q.Prime → q ∣ 2^a + 1 →
    n.factorization q = 1 → orderOf (65536 : ZMod q) = 2 * d → 192*d ∣ q-1 → d.factorization r ≤ B

/-- Bound the prime factors of the odd cofactor when all primitive witnesses for upper-half divisors are repeated. -/
def H3 : Prop :=
  ∀ b : Fin 1738537, ∃ P : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let m := a / 16
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ a → ¬ 7 ∣ a →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ a → ¬ 11 ∣ a →
    (17 ∣ a → 5441 ^ 2 ∣ n ∧ Even (n.factorization 5441)) →
    27164^2 < m → b.val ∈ S → b.val ≠ 65537 → 3 ≤ S.card →
    m.divisors.card ≤ 2 * (S.card - 2) →
    (∀ d ∈ m.divisors, m ≤ d * d →
      let T := (2^a + 1).primeFactors.filter (fun q => orderOf (65536 : ZMod q) = 2*d)
      T.Nonempty ∧ T ⊆ ((S.erase 65537).erase b.val).filter (fun q => 64*d ∣ q-1)) →
    ∀ r ∈ m.primeFactors, r ≤ P

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H3 := by
  classical
  rintro ⟨P,hP⟩ localBound residual
  let Q := Finset.univ.sup (fun b : Fin 1738537 => (residual b).choose)
  let B (r : ℕ) := if hr : r.Prime then (localBound r hr).choose else 0
  let C := ∏ r ∈ Finset.Icc 1 P, r ^ B r
  refine ⟨16 * max (27164^2) (max (C*C) ((Q+1)^83)), ?_⟩
  intro n hn nsq S hs size upper h4 d3 d5 d7 d19 allN h16 h64 d31 small d223 d607
    h48 thick rank h32 F no3 no7 e16 ec no5 no11 cond17
  let a := padicValNat 2 n
  let m := a/16
  obtain ⟨split_a,hm,odd_m⟩ := cofactor_arithmetic (a := a) h32 h48
  change 3 ≤ m at hm
  change Odd m at odd_m
  change a = 16*m at split_a
  have hm0 : m ≠ 0 := by clear * - hm; omega
  have powers : 65536^m = 2^a := by
    rw [show (65536 : ℕ) = 2^16 by decide, ← pow_mul, ← split_a]
  change a ≤ _
  rw [split_a]
  apply Nat.mul_le_mul_left
  have in_n : 2^a + 1 ∣ n := binary_dvd hn (by clear * - h48; omega)
  by_cases early : m ≤ 27164^2
  · exact early.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have late : 27164^2 < m := Nat.lt_of_not_ge early
  by_cases simple : ∃ d ∈ m.divisors, m ≤ d*d ∧ ∃ q : ℕ, q.Prime ∧ q ∣ 2^a + 1 ∧
      n.factorization q = 1 ∧ orderOf (65536 : ZMod q) = 2*d
  · obtain ⟨d,hd,large,q,hq,seed,eq,ord⟩ := simple
    have ma : m ∣ a := ⟨16, split_a.trans (Nat.mul_comm _ _)⟩
    have nd : ¬3 ∣ d := fun hd3 => no3 ((hd3.trans (Nat.dvd_of_mem_divisors hd)).trans ma)
    have prog := simple_progression hn d5 hs (fun p hp => (size p hp).1) hq (seed.trans in_n)
      eq (Nat.pos_of_mem_divisors hd) nd ord
    have bound := hP n hn nsq S hs size upper h4 d3 d5 d7 d19 allN h16 h64 d31 small
      d223 d607 h48 thick rank h32 F no3 no7 e16 ec no5 no11 cond17 d hd large q hq seed eq ord prog
    have mult (r : ℕ) (hr : r ∈ d.primeFactors) : d.factorization r ≤ B r := by
      have hp := Nat.prime_of_mem_primeFactors hr
      rw [show B r = (localBound r hp).choose by simp [B,hp]]
      exact (localBound r hp).choose_spec n hn nsq S hs size upper h4 d3 d5 d7 d19 allN
        h16 h64 d31 small d223 d607 h48 thick rank h32 F no3 no7 e16 ec no5 no11 cond17
        d hd large q hq seed eq ord prog
    have dC : d ≤ C := smooth_product_bound (Nat.pos_of_mem_divisors hd).ne' B
      (fun r hr => ⟨bound r hr, mult r hr⟩)
    exact (large.trans (Nat.mul_self_le_mul_self dC)).trans (le_max_left _ _)
  · have Fmem : 65537 ∈ S := (hs _).mpr
      ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.prime_65537, by decide, F⟩
    obtain ⟨hcard,z,hz,zF,zsmall⟩ := card_and_second size upper thick Fmem
    let b : Fin 1738537 := ⟨z, Nat.lt_succ_of_le zsmall⟩
    have upper_witness (d : ℕ) (hd : d ∈ m.divisors) (large : m ≤ d*d) :
        let T := (2^a + 1).primeFactors.filter (fun q => orderOf (65536 : ZMod q) = 2*d)
        T.Nonempty ∧ T ⊆ ((S.erase 65537).erase z).filter (fun q => 64*d ∣ q-1) := by
      constructor
      · obtain ⟨q,hq,seed,ord⟩ := divisor_witness odd_m hd
        rw [powers] at seed
        exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,seed,by positivity⟩, ord⟩⟩
      intro q hqT
      obtain ⟨hqM,ord⟩ := Finset.mem_filter.mp hqT
      obtain ⟨hq,seed,_⟩ := Nat.mem_primeFactors.mp hqM
      have qn := seed.trans in_n
      have epos := hq.factorization_pos_of_dvd hn.2.ne' qn
      have erep : 2 ≤ n.factorization q := by
        by_contra! hlt
        exact simple ⟨d,hd,large,q,hq,seed,by clear * - hlt epos; omega,ord⟩
      have qbig := primitive_large late large hq (Nat.pos_of_mem_divisors hd) ord
      have qmem := (hs q).mpr ⟨hq,by clear * - qbig; omega,
        (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr erep⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by clear * - qbig zsmall; omega,
        Finset.mem_erase.mpr ⟨by clear * - qbig; omega,qmem⟩⟩,
        primitive_progression hq (Nat.pos_of_mem_divisors hd) ord⟩
    have sub : (m.divisors.filter fun d => m ≤ d*d) ⊆
        ((S.erase 65537).erase z).image (fun q => orderOf (65536 : ZMod q) / 2) := by
      intro d hd
      obtain ⟨mem,large⟩ := Finset.mem_filter.mp hd
      obtain ⟨⟨q,hqT⟩,incl⟩ := upper_witness d mem large
      have hq := (Finset.mem_filter.mp (incl hqT)).1
      have ord := (Finset.mem_filter.mp hqT).2
      exact Finset.mem_image.mpr ⟨q,hq,by rw [ord, Nat.mul_div_cancel_left _ (by decide)]⟩
    have upper_count := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨zF,hz⟩),
      Finset.card_erase_of_mem Fmem] at upper_count
    have few : m.divisors.card ≤ 2 * (S.card - 2) := by
      simpa only [Nat.sub_sub] using (pair_divisors hm0).trans (Nat.mul_le_mul_left 2 upper_count)
    have rank3 : 3 ≤ S.card := by
      have pos := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hm0⟩
      clear * - pos few
      omega
    have prime_bound := (residual b).choose_spec n hn nsq S hs size upper h4 d3 d5 d7 d19 allN
      h16 h64 d31 small d223 d607 h48 thick rank h32 F no3 no7 e16 ec no5 no11 cond17
      late hz zF rank3 few upper_witness
    have global (r : ℕ) (hr : r ∈ m.primeFactors) : r ≤ Q :=
      (prime_bound r hr).trans (Finset.le_sup (f := fun i : Fin 1738537 => (residual i).choose)
        (Finset.mem_univ b))
    have budget : m.divisors.card - 1 ≤ 83 := by clear * - hcard few; omega
    exact ((smooth_divisor_bound m Q hm0 global).trans
      (Nat.pow_le_pow_right (Nat.succ_pos Q) budget)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R2
