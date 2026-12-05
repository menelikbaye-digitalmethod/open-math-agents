import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H2.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H2
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 8*j+11, a prime r
-- of even exponent and a second prime s of exponent 3 mod 4.
-- Proved here, for every odd m:
--   (law)     there are odd t, u with  t * sigma m * 2^omega(m) = u * usigma m * d(m),
--             where omega counts the primes of m and d its divisors. In words: the mean of the
--             divisors and the mean of the unitary divisors have the same power of 2.
--   (balance) hence sigma m = 2 * usigma m forces  v2 (d(m)) = omega(m) + 1.  This is the whole
--             2-adic content of the equation: a prime of exponent e contributes v2 (e+1) - 1.
--   (no_surplus) if r is the ONLY prime of even exponent, the equation fails as soon as the
--             exponent of s is 7 mod 8 or a third prime has exponent 3 mod 4.
-- What is left:
--   H1, the balanced form m = q^(8*j+11) * s^(8*i+3) * r^(even) * (primes of exponent 1 mod 4),
--       where the 2-adic law holds exactly and gives no further information;
--   H2, at least two different primes of even exponent, with the 2-adic law as a hypothesis, so
--       that no further 2-adic case split can help there.
-- Credit: the unitary divisor decomposition is the one of desenyon (reduction 1353); the
-- geometric sum lemmas, odd_cofactor, pp_odd and peel come from the parent reduction, and the
-- shape of odd_part and pp_even_rev from the sibling reduction of the 8*j+7 branch.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1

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

/-- An even exponent loses at most one factor 2: `p^e + 1` is twice an odd number. -/
private theorem pp_even_rev {p e : ℕ} (ho : Odd p) (he : Even e) :
    ∃ t : ℕ, Odd t ∧ p^e+1 ∣ 2 * t * σ 1 (p^e) := by
  obtain ⟨k, rfl⟩ := he
  have hpk : Odd (p^k) := ho.pow
  obtain ⟨b, hb⟩ := hpk
  have h2 : p^(k+k)+1 = 2*(2*b^2+2*b+1) := by
    rw [pow_add, hb]
    ring
  rw [h2]
  exact ⟨2*b^2+2*b+1, ⟨b^2+b, by ring⟩, dvd_mul_right _ _⟩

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

/-- A geometric sum of length `2^(b+1)` is `(p+1) * 2^b` times an odd number. -/
private theorem geom_pow2 {p : ℕ} (ho : Odd p) (b : ℕ) :
    ∃ c : ℕ, Odd c ∧ ∑ i ∈ Finset.range (2^(b+1)), p^i = (p+1) * 2^b * c := by
  induction b with
  | zero =>
    refine ⟨1, odd_one, ?_⟩
    rw [show 2^(0+1) = 2 from rfl, geom2]
    ring
  | succ b ih =>
    obtain ⟨c, hc, eq⟩ := ih
    obtain ⟨d, hd⟩ : Odd (p^(2^b)) := ho.pow
    refine ⟨c * (2*d^2+2*d+1), hc.mul ⟨d^2+d, by ring⟩, ?_⟩
    have hsq : p^(2^(b+1)) = (2*d+1)^2 := by
      rw [← hd, ← pow_mul, pow_succ]
    rw [show 2^(b+1+1) = 2^(b+1) * 2 by ring, geom_split, eq, geom2, hsq]
    ring

/-- The exact 2-adic count for a prime power: up to odd factors, `2 * σ (p^e)` equals
`(p^e + 1) * (e + 1)`. -/
private theorem pp_exact {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    ∃ t u : ℕ, Odd t ∧ Odd u ∧ t * σ 1 (p^e) * 2 = u * (p^e+1) * (e+1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨b, hb⟩ : Odd (p^k) := ho.pow
    have h2 : p^(k+k)+1 = 2*(2*b^2+2*b+1) := by
      rw [pow_add, hb]
      ring
    have hS : Odd (∑ j ∈ Finset.range (k+k+1), p^j) := by
      rw [show k+k+1 = 2*k+1 by ring]
      exact odd_geom ho k
    refine ⟨(2*b^2+2*b+1) * (k+k+1), ∑ j ∈ Finset.range (k+k+1), p^j,
      (show Odd (2*b^2+2*b+1) from ⟨b^2+b, by ring⟩).mul ⟨k, by ring⟩, hS, ?_⟩
    rw [h2]
    ring
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨x, n, hn, hdec⟩ := Nat.exists_eq_two_pow_mul_odd (show 2*k+1+1 ≠ 0 by omega)
    cases x with
    | zero =>
      exfalso
      rw [pow_zero, one_mul] at hdec
      obtain ⟨c, hc⟩ := hn
      omega
    | succ b =>
      obtain ⟨c, hc, hF⟩ := geom_pow2 ho b
      obtain ⟨a, rfl⟩ := ho
      obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
      obtain ⟨l, rfl⟩ := hn
      refine ⟨w * (2*l+1), c * ∑ i ∈ Finset.range (2*l+1), ((2*a+1)^(2^(b+1)))^i,
        hw.mul ⟨l, rfl⟩, hc.mul (odd_geom (Odd.pow ⟨a, rfl⟩) l), ?_⟩
      rw [hdec, geom_split, hF, eqn]
      ring

/-- The complete 2-adic law. For odd `m`, up to odd factors, `σ m * 2^ω(m)` equals
`usigma m * d(m)`, with `ω` the number of primes of `m` and `d` its number of divisors. -/
theorem law (m : ℕ) (ho : Odd m) :
    ∃ t u : ℕ, Odd t ∧ Odd u ∧
      t * σ 1 m * 2^m.primeFactors.card = u * usigma m * σ 0 m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    have h1 : usigma 1 = 1 := by decide
    refine ⟨1, 1, odd_one, odd_one, ?_⟩
    rw [h1, ArithmeticFunction.isMultiplicative_sigma.map_one,
      ArithmeticFunction.isMultiplicative_sigma.map_one, Nat.primeFactors_one]
    rfl
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨t, u, ht, hu, e1⟩ := pp_exact hp op n
    obtain ⟨v, w, hv, hw, e2⟩ := ih hodd.2
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hσ : σ 1 (p^n*a) = σ 1 (p^n) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have hσ0 : σ 0 (p^n*a) = (n+1) * σ 0 a := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co,
        ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    have hus : usigma (p^n*a) = usigma a * (p^n+1) := by
      rw [mul_comm (p^n) a]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co
    have hω : (p^n*a).primeFactors.card = a.primeFactors.card + 1 := by
      rw [co.primeFactors_mul, Nat.primeFactors_prime_pow hn.ne' hp,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2
          (fun hmem => hpa (Nat.dvd_of_mem_primeFactors hmem))),
        Finset.card_singleton, add_comm]
    have key : (t * σ 1 (p^n) * 2) * (v * σ 1 a * 2^a.primeFactors.card)
        = (u * (p^n+1) * (n+1)) * (w * usigma a * σ 0 a) := by
      rw [e1, e2]
    refine ⟨t*v, u*w, ht.mul hv, hu.mul hw, ?_⟩
    rw [hσ, hσ0, hus, hω, pow_succ]
    convert key using 1 <;> ring

/-- The 2-adic balance: an odd `m` with `σ m = 2 * usigma m` has exactly `ω(m) + 1` factors 2 in
its number of divisors. -/
theorem balance {m : ℕ} (ho : Odd m) (hA : A m) :
    padicValNat 2 m.divisors.card = m.primeFactors.card + 1 := by
  obtain ⟨t, u, ht, hu, e⟩ := law m ho
  have hm : m ≠ 0 := hA.1.ne'
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  rw [hA.2] at e
  have e' : t * 2^(m.primeFactors.card+1) = u * σ 0 m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_left hpos)
    rw [pow_succ]
    convert e using 1 <;> ring
  have h0 : σ 0 m ≠ 0 := (ArithmeticFunction.sigma_pos 0 m hm).ne'
  have ht2 : padicValNat 2 t = 0 := padicValNat.eq_zero_of_not_dvd
    (fun hd => Nat.not_even_iff_odd.mpr ht (even_iff_two_dvd.mpr hd))
  have hu2 : padicValNat 2 u = 0 := padicValNat.eq_zero_of_not_dvd
    (fun hd => Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr hd))
  have hv := congrArg (padicValNat 2) e'
  rw [padicValNat.mul ht.pos.ne' (pow_ne_zero _ two_ne_zero), padicValNat.mul hu.pos.ne' h0,
    ht2, hu2, padicValNat.prime_pow, zero_add, zero_add] at hv
  rw [← ArithmeticFunction.sigma_zero_apply]
  exact hv.symm

/-- The 2-adic surplus of an odd `m` all of whose exponents are odd: `σ m` has at least as many
factors 2 as `usigma m`, one more for an exponent `3 mod 4`, two more for an exponent `7 mod 8`
or for two primes of exponent `3 mod 4`, and three more for an exponent `7 mod 8` next to another
one `3 mod 4`, or for three primes of exponent `3 mod 4`. -/
private theorem odd_part (m : ℕ) (ho : Odd m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → Odd (m.factorization q)) :
    ∃ t : ℕ, Odd t ∧ usigma m ∣ t * σ 1 m ∧
      (∀ s : ℕ, m.factorization s % 4 = 3 → 2 * usigma m ∣ t * σ 1 m) ∧
      (∀ s : ℕ, m.factorization s % 8 = 7 → 4 * usigma m ∣ t * σ 1 m) ∧
      (∀ s s' : ℕ, s ≠ s' → m.factorization s % 4 = 3 → m.factorization s' % 4 = 3 →
        4 * usigma m ∣ t * σ 1 m) ∧
      (∀ s s' : ℕ, s ≠ s' → m.factorization s % 8 = 7 → m.factorization s' % 4 = 3 →
        8 * usigma m ∣ t * σ 1 m) ∧
      (∀ s s' s'' : ℕ, s ≠ s' → s ≠ s'' → s' ≠ s'' → m.factorization s % 4 = 3 →
        m.factorization s' % 4 = 3 → m.factorization s'' % 4 = 3 →
        8 * usigma m ∣ t * σ 1 m) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    exact ⟨1, by decide, by decide, fun s hs => by simp at hs, fun s hs => by simp at hs,
      fun s s' _ hs => by simp at hs, fun s s' _ hs => by simp at hs,
      fun s s' s'' _ _ _ hs => by simp at hs⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have hfp : (p^n*a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
        Nat.factorization_pow_self hp, hd, add_zero]
    have hfs : ∀ s : ℕ, s ≠ p → (p^n*a).factorization s = a.factorization s := by
      intro s hs
      simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, hp.factorization_pow,
        Finsupp.single_eq_of_ne hs]
    have ep : Odd n := by
      have h0 := h p hp ((dvd_pow_self p hn.ne').mul_right a)
      rwa [hfp] at h0
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨u, hu, d1, d2, d4⟩ := pp_odd hp op ep
    obtain ⟨v, hv, e1, e2, e4, e22, e42, e222⟩ := ih hodd.2 (by
      intro q hq hqa
      have hne : q ≠ p := by
        rintro rfl
        exact hpa hqa
      rw [← hfs q hne]
      exact h q hq (hqa.mul_left _))
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hσ : σ 1 (p^n*a) = σ 1 (p^n) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have hus : usigma (p^n*a) = usigma a * (p^n+1) := by
      rw [mul_comm (p^n) a]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co
    have comb : ∀ x y z : ℕ, x * y = z → x * (p^n+1) ∣ u * σ 1 (p^n) →
        y * usigma a ∣ v * σ 1 a → z * usigma (p^n*a) ∣ (u*v) * σ 1 (p^n*a) := by
      rintro x y z rfl hx hy
      rw [hσ, hus]
      convert Nat.mul_dvd_mul hx hy using 1 <;> ring
    have d1' : 1 * (p^n+1) ∣ u * σ 1 (p^n) := by
      rw [one_mul]
      exact d1
    have e1' : 1 * usigma a ∣ v * σ 1 a := by
      rw [one_mul]
      exact e1
    refine ⟨u*v, hu.mul hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := comb 1 1 1 rfl d1' e1'
      rwa [one_mul] at h1
    · intro s hs
      by_cases hsp : s = p
      · rw [hsp, hfp] at hs
        exact comb 2 1 2 rfl (d2 hs) e1'
      · rw [hfs s hsp] at hs
        exact comb 1 2 2 rfl d1' (e2 s hs)
    · intro s hs
      by_cases hsp : s = p
      · rw [hsp, hfp] at hs
        exact comb 4 1 4 rfl (d4 hs) e1'
      · rw [hfs s hsp] at hs
        exact comb 1 4 4 rfl d1' (e4 s hs)
    · intro s s' hne hs hs'
      by_cases hsp : s = p
      · have hs'p : s' ≠ p := fun h' => hne (hsp.trans h'.symm)
        rw [hsp, hfp] at hs
        rw [hfs s' hs'p] at hs'
        exact comb 2 2 4 rfl (d2 hs) (e2 s' hs')
      · rw [hfs s hsp] at hs
        by_cases hsp' : s' = p
        · rw [hsp', hfp] at hs'
          exact comb 2 2 4 rfl (d2 hs') (e2 s hs)
        · rw [hfs s' hsp'] at hs'
          exact comb 1 4 4 rfl d1' (e22 s s' hne hs hs')
    · intro s s' hne hs hs'
      by_cases hsp : s = p
      · have hs'p : s' ≠ p := fun h' => hne (hsp.trans h'.symm)
        rw [hsp, hfp] at hs
        rw [hfs s' hs'p] at hs'
        exact comb 4 2 8 rfl (d4 hs) (e2 s' hs')
      · rw [hfs s hsp] at hs
        by_cases hsp' : s' = p
        · rw [hsp', hfp] at hs'
          exact comb 2 4 8 rfl (d2 hs') (e4 s hs)
        · rw [hfs s' hsp'] at hs'
          exact comb 1 8 8 rfl d1' (e42 s s' hne hs hs')
    · intro s s' s'' h12 h13 h23 hs hs' hs''
      by_cases hsp : s = p
      · have h2 : s' ≠ p := fun h' => h12 (hsp.trans h'.symm)
        have h3 : s'' ≠ p := fun h' => h13 (hsp.trans h'.symm)
        rw [hsp, hfp] at hs
        rw [hfs s' h2] at hs'
        rw [hfs s'' h3] at hs''
        exact comb 2 4 8 rfl (d2 hs) (e22 s' s'' h23 hs' hs'')
      · rw [hfs s hsp] at hs
        by_cases hsp' : s' = p
        · have h3 : s'' ≠ p := fun h' => h23 (hsp'.trans h'.symm)
          rw [hsp', hfp] at hs'
          rw [hfs s'' h3] at hs''
          exact comb 2 4 8 rfl (d2 hs') (e22 s s'' h13 hs hs'')
        · rw [hfs s' hsp'] at hs'
          by_cases hsp'' : s'' = p
          · rw [hsp'', hfp] at hs''
            exact comb 2 4 8 rfl (d2 hs'') (e22 s s' h12 hs hs')
          · rw [hfs s'' hsp''] at hs''
            exact comb 1 8 8 rfl d1' (e222 s s' s'' h12 h13 h23 hs hs' hs'')

/-- If `r` is the only prime of even exponent and `q`, `s` are two primes of exponent `3 mod 4`,
then `σ m` has at least two more factors 2 than `usigma m` as soon as the exponent of `s` is
`7 mod 8` or a third prime has exponent `3 mod 4`. -/
theorem no_surplus {m q r s : ℕ} (ho : Odd m) (hr : r.Prime) (hrm : r ∣ m)
    (her : Even (m.factorization r))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ r → Odd (m.factorization p))
    (hq : m.factorization q % 4 = 3) (hsq : s ≠ q) (hs : m.factorization s % 4 = 3)
    (hx : m.factorization s % 8 = 7 ∨
      ∃ s' : ℕ, s' ≠ q ∧ s' ≠ s ∧ m.factorization s' % 4 = 3) : ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have her0 : m.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hm hrm).ne'
  obtain ⟨hσ1, hu1⟩ := peel hm hr her0
  have hf1 := Nat.factorization_ordCompl m r
  have hm1 : m / r^m.factorization r ≠ 0 := (Nat.ordCompl_pos r hm).ne'
  have hne : ∀ x : ℕ, m.factorization x % 4 = 3 → x ≠ r := by
    intro x hx3 hxr
    rw [hxr] at hx3
    obtain ⟨c, hc⟩ := her
    omega
  have hfe : ∀ x : ℕ, x ≠ r →
      (m / r^m.factorization r).factorization x = m.factorization x := by
    intro x hxr
    rw [hf1, Finsupp.erase_ne hxr]
  obtain ⟨t, ht, -, -, -, -, d42, d222⟩ :=
    odd_part _ (ho.of_dvd_nat (Nat.ordCompl_dvd m r)) (by
      intro p hp hpd
      have hpos := (hp.factorization_pos_of_dvd hm1 hpd).ne'
      have hpr : p ≠ r := by
        rintro rfl
        rw [hf1] at hpos
        simp at hpos
      rw [hfe p hpr]
      exact hodd p hp (hpd.trans (Nat.ordCompl_dvd m r)) hpr)
  have dt : 8 * usigma (m / r^m.factorization r) ∣ t * σ 1 (m / r^m.factorization r) := by
    rcases hx with h7 | ⟨s', hs'q, hs's, hs'⟩
    · exact d42 s q hsq (by rw [hfe s (hne s hs)]; exact h7) (by rw [hfe q (hne q hq)]; exact hq)
    · exact d222 q s s' hsq.symm hs'q.symm hs's.symm (by rw [hfe q (hne q hq)]; exact hq)
        (by rw [hfe s (hne s hs)]; exact hs) (by rw [hfe s' (hne s' hs')]; exact hs')
  obtain ⟨v, hv, dv⟩ := pp_even_rev (ho.of_dvd_nat hrm) her
  have key := Nat.mul_dvd_mul dv dt
  have key2 : 2 * 2 * (2 * usigma m) ∣ v * t * 2 * σ 1 m := by
    rw [hσ1, hu1]
    convert key using 1 <;> ring
  rw [hA.2] at key2
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  have h4 : 2 * 2 ∣ v * t * 2 := Nat.dvd_of_mul_dvd_mul_right hpos key2
  have h2 : 2 ∣ v * t := Nat.dvd_of_mul_dvd_mul_right Nat.two_pos h4
  exact (Nat.not_even_iff_odd.mpr (hv.mul ht)) (even_iff_two_dvd.mpr h2)

/-- The balanced form: `q` has exponent `8*j+11`, `s` has exponent `8*i+3`, `r` is a prime of even
exponent, and every other prime of `m` has exponent `1 mod 4`. -/
def H1 : Prop := ∀ m q j s i r : ℕ, Odd m → m.factorization q = 8*j+11 →
  m.factorization s = 8*i+3 → s ≠ q → r.Prime → r ∣ m → Even (m.factorization r) →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ s → p ≠ r → m.factorization p % 4 = 1) → ¬ A m

/-- Exponent `8*j+11` at `q`, a second prime `s` of exponent `3 mod 4` and two different primes `r`
and `r'` of even exponent, where the number of divisors of `m` has exactly one more factor 2 than
`m` has primes. -/
def H2 : Prop := ∀ m q j r r' s : ℕ, Odd m → m.factorization q = 8*j+11 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') →
  s ≠ q → m.factorization s % 4 = 3 →
  padicValNat 2 m.divisors.card = m.primeFactors.card + 1 → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1.H2 := by
  intro clean multi m q j r s ho hq hr hrm her hsq hs hA
  by_cases hE : ∃ r' : ℕ, r'.Prime ∧ r' ∣ m ∧ r' ≠ r ∧ Even (m.factorization r')
  · obtain ⟨r', hr', hrm', hne, her'⟩ := hE
    exact multi m q j r r' s ho hq hr hrm her hr' hrm' hne her' hsq hs (balance ho hA) hA
  · have hodd : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ r → Odd (m.factorization p) :=
      fun p hp hpm hpr => Nat.not_even_iff_odd.mp (fun he => hE ⟨p, hp, hpm, hpr, he⟩)
    by_cases hx : m.factorization s % 8 = 7 ∨
        ∃ s' : ℕ, s' ≠ q ∧ s' ≠ s ∧ m.factorization s' % 4 = 3
    · exact no_surplus ho hr hrm her hodd (by omega) hsq hs hx hA
    · have hx1 : ¬ m.factorization s % 8 = 7 := fun h7 => hx (Or.inl h7)
      refine clean m q j s (m.factorization s / 8) r ho hq (by omega) hsq hr hrm her
        (fun p hp hpm hpq hps hpr => ?_) hA
      obtain ⟨c, hc⟩ := hodd p hp hpm hpr
      by_contra h1
      exact hx (Or.inr ⟨p, hpq, hps, by omega⟩)

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1
