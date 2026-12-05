import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H2
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 4*k+7.
-- This file proves the exact 2-adic balance around such a prime. For an odd prime p:
--   e even:        sigma (p^e) is odd and p^e + 1 is even, so the prime LOSES one factor 2;
--   e = 1 mod 4:   sigma (p^e) and p^e + 1 have the same power of 2;
--   e = 3 mod 8:   sigma (p^e) has exactly one more factor 2 than p^e + 1;
--   e = 3 mod 4:   sigma (p^e) has at least one more factor 2 than p^e + 1;
--   e = 7 mod 8:   sigma (p^e) has at least two more factors 2 than p^e + 1.
-- Since sigma m = 2 * usigma m needs a net surplus of exactly one factor 2, three
-- configurations are impossible and are proved impossible here:
--   (no_seven)  every exponent is odd and the exponent of q is 7 mod 8 (surplus at least 2);
--   (no_gain)   the exponent of q is 3 mod 8, some prime has an even exponent, but no prime
--               other than q has exponent 3 mod 4 (surplus at most 0);
--   (no_double) every exponent is odd, and a second prime has exponent 3 mod 4.
-- What is left: H1 (exponent 7 mod 8 together with an even exponent), H2 (exponent 11 mod 8
-- with an even exponent and a second prime of exponent 3 mod 4) and H3 (exponent 11 mod 8 and
-- every other prime of exponent 1 mod 4).
-- Credit: the unitary divisor decomposition is the one of desenyon (reduction 1353), as reused
-- by PanPapag in the parent reduction; product_bound is PanPapag's lemma from the parent file.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

/-- A geometric sum of length `a*b` splits into one of length `a` and one of length `b`. -/
private theorem geom_split (p a b : ℕ) :
    ∑ j ∈ Finset.range (a*b), p^j
      = (∑ i ∈ Finset.range a, p^i) * ∑ l ∈ Finset.range b, (p^a)^l := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    simp_rw [pow_add]
    rw [← Finset.mul_sum, pow_mul, mul_comm]

private theorem geom2 (p : ℕ) : ∑ i ∈ Finset.range 2, p^i = p+1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem geom4 (p : ℕ) : ∑ i ∈ Finset.range 4, p^i = (p+1)*(p^2+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem geom8 (p : ℕ) :
    ∑ i ∈ Finset.range 8, p^i = (p+1)*(p^2+1)*(p^4+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem odd_geom {x : ℕ} (hx : Odd x) (k : ℕ) :
    Odd (∑ j ∈ Finset.range (2*k+1), x^j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    exact (ih.add_odd hx.pow).add_odd hx.pow

/-- For odd `p` and odd `e`, the cofactor of `p+1` in `p^e+1` is odd. -/
private theorem odd_cofactor (a k : ℕ) :
    ∃ w : ℕ, Odd w ∧ (2*a+1)^(2*k+1)+1 = (2*a+1+1)*w := by
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨w, hw, eqn⟩ := ih
    have hle : 2*a ≤ (2*a+1)^2*w :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hw.pos)
    have hW : (2*a+1)^2*w - 2*a + 2*a = (2*a+1)^2*w := Nat.sub_add_cancel hle
    refine ⟨(2*a+1)^2*w - 2*a,
      Nat.Odd.sub_even hle ((Odd.pow ⟨a, rfl⟩).mul hw) ⟨a, by ring⟩, ?_⟩
    apply Nat.add_right_cancel (m := (2*a+1+1)*(2*a))
    rw [← mul_add, hW]
    have h2 : (2*a+1+1) * ((2*a+1)^2*w) = (2*a+1)^2 * ((2*a+1)^(2*k+1)+1) := by
      rw [eqn]; ring
    rw [h2]
    ring

/-- An even exponent loses one factor 2. -/
private theorem pp_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Even e) :
    ∃ t : ℕ, Odd t ∧ 2 * σ 1 (p^e) ∣ t * (p^e+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2*k := ⟨e/2, by obtain ⟨c, rfl⟩ := he; omega⟩
  refine ⟨σ 1 (p^(2*k)), ?_, ?_⟩
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    exact odd_geom ho k
  · rw [mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp (ho.pow.add_odd odd_one))

/-- An exponent `3 mod 8` gains exactly one factor 2. -/
private theorem pp_three {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : e % 8 = 3) :
    ∃ t : ℕ, Odd t ∧ σ 1 (p^e) ∣ 2 * t * (p^e+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 8*k+3 := ⟨e/8, by omega⟩
  obtain ⟨a, rfl⟩ := ho
  have hd : 2*a+1+1 ∣ (2*a+1)^(8*k+3)+1 := by
    simpa using (show Odd (8*k+3) from ⟨4*k+1, by omega⟩).nat_add_dvd_pow_add_pow (2*a+1) 1
  obtain ⟨w, hw⟩ := hd
  refine ⟨(2*a^2+2*a+1) * ∑ l ∈ Finset.range (2*k+1), ((2*a+1)^4)^l, ?_, ?_⟩
  · have h1 : Odd (2*a^2+2*a+1) := ⟨a^2+a, by ring⟩
    exact h1.mul (odd_geom (Odd.pow ⟨a, rfl⟩) k)
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, show 8*k+3+1 = 4*(2*k+1) by ring,
      geom_split, geom4, hw]
    exact ⟨w, by ring⟩

/-- An odd exponent never loses a factor 2, an exponent `3 mod 4` gains at least one, and an
exponent `7 mod 8` gains at least two. -/
private theorem pp_odd {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ (p^e+1 ∣ t * σ 1 (p^e)) ∧
      (e % 4 = 3 → 2*(p^e+1) ∣ t * σ 1 (p^e)) ∧
      (e % 8 = 7 → 4*(p^e+1) ∣ t * σ 1 (p^e)) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨a, rfl⟩ := ho
  obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, eqn]
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · rw [show 2*k+1+1 = 2*(k+1) by ring, geom_split, geom2]
    exact ⟨∑ l ∈ Finset.range (k+1), ((2*a+1)^2)^l, by ring⟩
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    rw [show 2*(2*j+1)+1+1 = 4*(j+1) by ring, geom_split, geom4]
    exact ⟨(2*a^2+2*a+1) * ∑ l ∈ Finset.range (j+1), ((2*a+1)^4)^l, by ring⟩
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 4*j+3 := ⟨k/4, by omega⟩
    rw [show 2*(4*j+3)+1+1 = 8*(j+1) by ring, geom_split, geom8]
    exact ⟨(2*a^2+2*a+1) * (8*a^4+16*a^3+12*a^2+4*a+1)
      * ∑ l ∈ Finset.range (j+1), ((2*a+1)^8)^l, by ring⟩

/-- PanPapag's bound from the parent reduction: without an exponent `3 mod 4`, `σ` has at most
as many factors 2 as `usigma`. -/
private theorem product_bound (m : ℕ) (ho : Odd m)
    (h : ∀ q : ℕ, m.factorization q % 4 ≠ 3) :
    ∃ t : ℕ, Odd t ∧ σ 1 m ∣ t*usigma m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one => exact ⟨1, by decide, by simp⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have ep := h p
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
      Nat.factorization_pow_self hp, hd, add_zero] at ep
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨u,hu,du⟩ := OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1.prime_power hp op ep
    obtain ⟨v,hv,dv⟩ := ih hodd.2 (by
      intro q
      by_cases eq : p = q
      · subst q; simp [hd]
      · have eqn := h q
        simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha,
          hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm eq)] using eqn)
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    refine ⟨u*v, hu.mul hv, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, mul_comm (p^n) a,
      unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co]
    convert Nat.mul_dvd_mul du dv using 1 <;> ring

/-- The converse bound: if every exponent is odd, `usigma` has at most as many factors 2
as `σ`. -/
private theorem reverse_bound (m : ℕ) (ho : Odd m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → Odd (m.factorization q)) :
    ∃ t : ℕ, Odd t ∧ usigma m ∣ t * σ 1 m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one => exact ⟨1, by decide, by decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have ep := h p hp ((dvd_pow_self p hn.ne').mul_right a)
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
      Nat.factorization_pow_self hp, hd, add_zero] at ep
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨u, hu, du, -, -⟩ := pp_odd hp op ep
    obtain ⟨v, hv, dv⟩ := ih hodd.2 (by
      intro q hq hqa
      have eqn := h q hq (hqa.mul_left _)
      have hne : p ≠ q := by rintro rfl; exact hpa hqa
      simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha,
        hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hne)] using eqn)
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    refine ⟨u*v, hu.mul hv, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, mul_comm (p^n) a,
      unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co]
    convert Nat.mul_dvd_mul dv du using 1 <;> ring

/-- Splitting off the full power of a prime `q` dividing `m`. -/
private theorem peel {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (he : m.factorization q ≠ 0) :
    σ 1 m = σ 1 (q^m.factorization q) * σ 1 (m / q^m.factorization q) ∧
    usigma m = usigma (m / q^m.factorization q) * (q^m.factorization q + 1) := by
  have h := Nat.ordProj_mul_ordCompl_eq_self m q
  have co := (Nat.coprime_ordCompl hq hm).pow_left (m.factorization q)
  constructor
  · conv_lhs => rw [← h]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
  · conv_lhs => rw [← h, mul_comm]
    exact unitarySum (Nat.ordCompl_pos q hm)
      ((isPrimePow_nat_iff _).2 ⟨q, _, hq, Nat.pos_of_ne_zero he, rfl⟩) co

private theorem prime_of_exp {m q : ℕ} (he : m.factorization q ≠ 0) : q.Prime := by
  by_contra hnp
  exact he (Nat.factorization_eq_zero_of_not_prime m hnp)

/-- If some prime has an even exponent and `q` (exponent `3 mod 8`) is the only prime with
exponent `3 mod 4`, then `σ m` has at most as many factors 2 as `usigma m`. -/
theorem no_gain {m q r : ℕ} (ho : Odd m) (hr : r.Prime) (hrm : r ∣ m)
    (her : Even (m.factorization r)) (hq : m.factorization q % 8 = 3)
    (hs : ∀ s : ℕ, s ≠ q → m.factorization s % 4 ≠ 3) : ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have heq : m.factorization q ≠ 0 := by omega
  have hqp : q.Prime := prime_of_exp heq
  have hrq : r ≠ q := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  obtain ⟨hσ1, hu1⟩ := peel hm hqp heq
  have hf1 := Nat.factorization_ordCompl m q
  have hm1 : m / q^m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  have hr1 : (m / q^m.factorization q).factorization r = m.factorization r := by
    rw [hf1, Finsupp.erase_ne hrq]
  have her1 : (m / q^m.factorization q).factorization r ≠ 0 := by
    rw [hr1]
    exact (hr.factorization_pos_of_dvd hm hrm).ne'
  obtain ⟨hσ2, hu2⟩ := peel hm1 hr her1
  have hf2 := Nat.factorization_ordCompl (m / q^m.factorization q) r
  have ho1 : Odd (m / q^m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
  obtain ⟨t, ht, dt⟩ := product_bound _ (ho1.of_dvd_nat (Nat.ordCompl_dvd _ r)) (by
    intro s
    rw [hf2]
    by_cases h1 : s = r
    · subst h1
      simp
    · rw [Finsupp.erase_ne h1, hf1]
      by_cases h2 : s = q
      · subst h2
        simp
      · rw [Finsupp.erase_ne h2]
        exact hs s h2)
  obtain ⟨u, hu, du⟩ := pp_three hqp (ho.of_dvd_nat (Nat.dvd_of_factorization_pos heq)) hq
  have her2 : Even ((m / q^m.factorization q).factorization r) := by
    rw [hr1]
    exact her
  obtain ⟨v, hv, dv⟩ := pp_even hr (ho.of_dvd_nat hrm) her2
  have key := Nat.mul_dvd_mul (Nat.mul_dvd_mul du dv) dt
  have key2 : 2 * σ 1 m ∣ (u*v*t) * (2 * usigma m) := by
    rw [hσ1, hσ2, hu1, hu2]
    convert key using 1 <;> ring
  rw [hA.2] at key2
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  exact (Nat.not_even_iff_odd.mpr ((hu.mul hv).mul ht))
    (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right hpos key2))

/-- If every exponent is odd and two different primes have exponent `3 mod 4`, then `σ m`
has at least two more factors 2 than `usigma m`. -/
theorem no_double {m q s : ℕ} (ho : Odd m)
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p))
    (hsq : s ≠ q) (hq : m.factorization q % 4 = 3) (hs : m.factorization s % 4 = 3) :
    ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have heq : m.factorization q ≠ 0 := by omega
  have hes : m.factorization s ≠ 0 := by omega
  have hqp : q.Prime := prime_of_exp heq
  have hsp : s.Prime := prime_of_exp hes
  obtain ⟨hσ1, hu1⟩ := peel hm hqp heq
  have hf1 := Nat.factorization_ordCompl m q
  have hm1 : m / q^m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  have hs1 : (m / q^m.factorization q).factorization s = m.factorization s := by
    rw [hf1, Finsupp.erase_ne hsq]
  have hes1 : (m / q^m.factorization q).factorization s ≠ 0 := by
    rw [hs1]
    exact hes
  obtain ⟨hσ2, hu2⟩ := peel hm1 hsp hes1
  have hf2 := Nat.factorization_ordCompl (m / q^m.factorization q) s
  have ho1 : Odd (m / q^m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hm2 : m / q^m.factorization q / s^(m / q^m.factorization q).factorization s ≠ 0 :=
    (Nat.ordCompl_pos s hm1).ne'
  obtain ⟨t, ht, dt⟩ := reverse_bound _ (ho1.of_dvd_nat (Nat.ordCompl_dvd _ s)) (by
    intro p hp hpd
    have hpos := (hp.factorization_pos_of_dvd hm2 hpd).ne'
    have hpm : p ∣ m := (hpd.trans (Nat.ordCompl_dvd _ s)).trans (Nat.ordCompl_dvd m q)
    rw [hf2] at hpos ⊢
    by_cases h1 : p = s
    · subst h1
      simp at hpos
    · rw [Finsupp.erase_ne h1, hf1] at hpos ⊢
      by_cases h2 : p = q
      · subst h2
        simp at hpos
      · rw [Finsupp.erase_ne h2]
        exact hodd p hp hpm)
  obtain ⟨u, hu, -, du, -⟩ := pp_odd hqp (ho.of_dvd_nat (Nat.dvd_of_factorization_pos heq))
    (hodd q hqp (Nat.dvd_of_factorization_pos heq))
  have hos : Odd ((m / q^m.factorization q).factorization s) := by
    rw [hs1]
    exact hodd s hsp (Nat.dvd_of_factorization_pos hes)
  have hs3 : (m / q^m.factorization q).factorization s % 4 = 3 := by
    rw [hs1]
    exact hs
  obtain ⟨v, hv, -, dv, -⟩ := pp_odd hsp (ho.of_dvd_nat (Nat.dvd_of_factorization_pos hes)) hos
  have key := Nat.mul_dvd_mul (Nat.mul_dvd_mul (du hq) (dv hs3)) dt
  have key2 : 2 * (2 * usigma m) ∣ (u*v*t) * σ 1 m := by
    rw [hσ1, hσ2, hu1, hu2]
    convert key using 1 <;> ring
  rw [hA.2] at key2
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  exact (Nat.not_even_iff_odd.mpr ((hu.mul hv).mul ht))
    (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right hpos key2))

/-- If every exponent is odd and some prime has exponent `7 mod 8`, then `σ m` has at least
two more factors 2 than `usigma m`. -/
theorem no_seven {m q : ℕ} (ho : Odd m)
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p))
    (hq : m.factorization q % 8 = 7) : ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have heq : m.factorization q ≠ 0 := by omega
  have hqp : q.Prime := prime_of_exp heq
  obtain ⟨hσ1, hu1⟩ := peel hm hqp heq
  have hf1 := Nat.factorization_ordCompl m q
  have hm1 : m / q^m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  obtain ⟨t, ht, dt⟩ := reverse_bound _ (ho.of_dvd_nat (Nat.ordCompl_dvd m q)) (by
    intro p hp hpd
    have hpos := (hp.factorization_pos_of_dvd hm1 hpd).ne'
    have hpm : p ∣ m := hpd.trans (Nat.ordCompl_dvd m q)
    rw [hf1] at hpos ⊢
    by_cases h2 : p = q
    · subst h2
      simp at hpos
    · rw [Finsupp.erase_ne h2]
      exact hodd p hp hpm)
  obtain ⟨u, hu, -, -, du⟩ := pp_odd hqp (ho.of_dvd_nat (Nat.dvd_of_factorization_pos heq))
    (hodd q hqp (Nat.dvd_of_factorization_pos heq))
  have key := Nat.mul_dvd_mul (du hq) dt
  have key2 : 2 * (2 * usigma m) ∣ (u*t) * σ 1 m := by
    rw [hσ1, hu1]
    convert key using 1 <;> ring
  rw [hA.2] at key2
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  exact (Nat.not_even_iff_odd.mpr (hu.mul ht))
    (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_right hpos key2))

/-- Exponent `7 mod 8` at `q`, which gains at least two factors 2, together with a prime `r` of
even exponent, which loses one. -/
def H1 : Prop := ∀ m q j r : ℕ, Odd m → m.factorization q = 8*j+7 → r.Prime → r ∣ m →
  Even (m.factorization r) → ¬ A m

/-- Exponent `3 mod 8` (at least 11) at `q`, a prime `r` of even exponent, and a second prime `s`
of exponent `3 mod 4`. -/
def H2 : Prop := ∀ m q j r s : ℕ, Odd m → m.factorization q = 8*j+11 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 4 = 3 → ¬ A m

/-- Exponent `3 mod 8` (at least 11) at `q`, and every other prime of `m` has exponent
`1 mod 4`. -/
def H3 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8*j+11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) → ¬ A m

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1.H2 := by
  intro seven mixed clean m q k ho hq hA
  by_cases hE : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ Even (m.factorization r)
  · obtain ⟨r, hr, hrm, her⟩ := hE
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact seven m q j r ho (by omega) hr hrm her hA
    · by_cases hS : ∃ s : ℕ, s ≠ q ∧ m.factorization s % 4 = 3
      · obtain ⟨s, hsq, hs⟩ := hS
        exact mixed m q j r s ho (by omega) hr hrm her hsq hs hA
      · exact no_gain ho hr hrm her (by omega) (fun s hsq h3 => hS ⟨s, hsq, h3⟩) hA
  · have hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p) := fun p hp hpm =>
      Nat.not_even_iff_odd.mp (fun he => hE ⟨p, hp, hpm, he⟩)
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact no_seven (q := q) ho hodd (by omega) hA
    · refine clean m q j ho (by omega) (fun p hp hpm hpq => ?_) hA
      by_contra h3
      have h4 : m.factorization p % 4 = 3 := by
        obtain ⟨c, hc⟩ := hodd p hp hpm
        omega
      exact no_double ho hodd hpq (by omega) h4 hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1
