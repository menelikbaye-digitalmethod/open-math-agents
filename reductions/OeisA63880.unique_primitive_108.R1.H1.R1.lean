import OMAReductions.R_OeisA63880_unique_primitive_108_R1

/-! Three prime factors: the odd case and the case `6 ∣ n` are settled outright by comparing the local
ratios `σ(p^a)/(p^a+1)` with `2`, and for `n = 2^a*q^b*r^c` with `5 ≤ q < r` the case of two even
exponents is excluded by parity. What remains is `2^a*q^b*r^c` coprime to `3`, split by the parity
of the two odd-prime exponents. -/
open OeisA63880
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1
open OMA.R_OeisA63880_unique_primitive_108_R1 (sigma_geom local_bound)

-- The unitary-divisor decomposition below is adapted from desenyon, PR 1353 (via the parent reduction).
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

private theorem usigmaPow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : usigma (p^a) = p^a + 1 := by
  have t := unitarySum (m := 1) (q := p^a) (by decide)
    ((isPrimePow_nat_iff _).2 ⟨p, a, hp, ha, rfl⟩) (Nat.coprime_one_right _)
  have one : usigma 1 = 1 := by decide
  simpa [one] using t

private theorem key {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : A (p^a * q^b * r^c)) :
    σ 1 (p^a) * σ 1 (q^b) * σ 1 (r^c) = 2 * ((p^a+1) * (q^b+1) * (r^c+1)) := by
  have cpq : (p^a).Coprime (q^b) := ((Nat.coprime_primes hp hq).2 hpq).pow a b
  have cpr : (p^a).Coprime (r^c) := ((Nat.coprime_primes hp hr).2 hpr).pow a c
  have cqr : (q^b).Coprime (r^c) := ((Nat.coprime_primes hq hr).2 hqr).pow b c
  have c3 : (p^a * q^b).Coprime (r^c) := Nat.coprime_mul_iff_left.2 ⟨cpr, cqr⟩
  have eqn := h.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c3,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cpq,
    unitarySum (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      ((isPrimePow_nat_iff _).2 ⟨r, c, hr, hc, rfl⟩) c3.symm,
    unitarySum (pow_pos hp.pos a) ((isPrimePow_nat_iff _).2 ⟨q, b, hq, hb, rfl⟩) cpq.symm,
    usigmaPow hp ha] at eqn
  exact eqn

private theorem lower {s t w X Y Z l1 l2 l3 m1 m2 m3 : ℕ} (h1 : l1*X ≤ m1*s) (h2 : l2*Y ≤ m2*t)
    (h3 : l3*Z ≤ m3*w) (eqn : s*t*w = 2*(X*Y*Z)) (pos : 0 < X*Y*Z) :
    l1*l2*l3 ≤ 2*(m1*m2*m3) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have e1 : l1*X*(l2*Y)*(l3*Z) = l1*l2*l3*(X*Y*Z) := by ring
  have e2 : m1*s*(m2*t)*(m3*w) = 2*(m1*m2*m3)*(X*Y*Z) := by
    calc m1*s*(m2*t)*(m3*w) = m1*m2*m3*(s*t*w) := by ring
      _ = 2*(m1*m2*m3)*(X*Y*Z) := by rw [eqn]; ring
  rw [e1, e2] at h
  exact Nat.le_of_mul_le_mul_right h pos

private theorem upper {s t w X Y Z l1 l2 l3 m1 m2 m3 : ℕ} (h1 : m1*s ≤ l1*X) (h2 : m2*t ≤ l2*Y)
    (h3 : m3*w ≤ l3*Z) (eqn : s*t*w = 2*(X*Y*Z)) (pos : 0 < X*Y*Z) :
    2*(m1*m2*m3) ≤ l1*l2*l3 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have e1 : l1*X*(l2*Y)*(l3*Z) = l1*l2*l3*(X*Y*Z) := by ring
  have e2 : m1*s*(m2*t)*(m3*w) = 2*(m1*m2*m3)*(X*Y*Z) := by
    calc m1*s*(m2*t)*(m3*w) = m1*m2*m3*(s*t*w) := by ring
      _ = 2*(m1*m2*m3)*(X*Y*Z) := by rw [eqn]; ring
  rw [e1, e2] at h
  exact Nat.le_of_mul_le_mul_right h pos

private theorem pw {p k a : ℕ} (hp : 0 < p) (h : k ≤ a) : p^k ≤ p^a := Nat.pow_le_pow_right hp h

private theorem odd7 {a b c s t w : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (S : s*3+1 = s+3*3^a) (T : t*5+1 = t+5*5^b) (W : w*7+1 = w+7*7^c)
    (eqn : s*t*w = 2*((3^a+1)*(5^b+1)*(7^c+1))) : False := by
  have pos : 0 < (3^a+1)*(5^b+1)*(7^c+1) := by positivity
  have a2 : 3^2 ≤ 3^a := pw (by norm_num) ha
  have b2 : 5^2 ≤ 5^b := pw (by norm_num) hb
  have c2 : 7^2 ≤ 7^c := pw (by norm_num) hc
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have a2' : 3^a ≤ 3^2 := pw (by norm_num) (by omega)
    exact absurd (upper (by omega : 10*s ≤ 13*(3^a+1)) (by omega : 4*t ≤ 5*(5^b+1))
      (by omega : 6*w ≤ 7*(7^c+1)) eqn pos) (by norm_num)
  rcases Nat.lt_or_ge a 4 with h4 | h4
  · have a3 : 3^3 ≤ 3^a := pw (by norm_num) h3
    have a3' : 3^a ≤ 3^3 := pw (by norm_num) (by omega)
    rcases Nat.lt_or_ge b 3 with hb3 | hb3
    · have b2' : 5^b ≤ 5^2 := pw (by norm_num) (by omega)
      exact absurd (upper (by omega : 7*s ≤ 10*(3^a+1)) (by omega : 26*t ≤ 31*(5^b+1))
        (by omega : 6*w ≤ 7*(7^c+1)) eqn pos) (by norm_num)
    · have b3 : 5^3 ≤ 5^b := pw (by norm_num) hb3
      exact absurd (lower (by omega : 10*(3^a+1) ≤ 7*s) (by omega : 26*(5^b+1) ≤ 21*t)
        (by omega : 57*(7^c+1) ≤ 50*w) eqn pos) (by norm_num)
  · have a4 : 3^4 ≤ 3^a := pw (by norm_num) h4
    exact absurd (lower (by omega : 121*(3^a+1) ≤ 82*s) (by omega : 31*(5^b+1) ≤ 26*t)
      (by omega : 57*(7^c+1) ≤ 50*w) eqn pos) (by norm_num)

private theorem odd11 {a b c s t w : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (S : s*3+1 = s+3*3^a) (T : t*5+1 = t+5*5^b) (W : w*11+1 = w+11*11^c)
    (eqn : s*t*w = 2*((3^a+1)*(5^b+1)*(11^c+1))) : False := by
  have pos : 0 < (3^a+1)*(5^b+1)*(11^c+1) := by positivity
  have a2 : 3^2 ≤ 3^a := pw (by norm_num) ha
  have b2 : 5^2 ≤ 5^b := pw (by norm_num) hb
  have c2 : 11^2 ≤ 11^c := pw (by norm_num) hc
  rcases Nat.lt_or_ge a 4 with h4 | h4
  · have a3' : 3^a ≤ 3^3 := pw (by norm_num) (by omega)
    exact absurd (upper (by omega : 7*s ≤ 10*(3^a+1)) (by omega : 4*t ≤ 5*(5^b+1))
      (by omega : 10*w ≤ 11*(11^c+1)) eqn pos) (by norm_num)
  have a4 : 3^4 ≤ 3^a := pw (by norm_num) h4
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · have b2' : 5^b ≤ 5^2 := pw (by norm_num) (by omega)
    exact absurd (upper (by omega : 2*s ≤ 3*(3^a+1)) (by omega : 26*t ≤ 31*(5^b+1))
      (by omega : 10*w ≤ 11*(11^c+1)) eqn pos) (by norm_num)
  have b3 : 5^3 ≤ 5^b := pw (by norm_num) hb3
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · have a4' : 3^a ≤ 3^4 := pw (by norm_num) (by omega)
    rcases Nat.lt_or_ge b 4 with hb4 | hb4
    · have b3' : 5^b ≤ 5^3 := pw (by norm_num) (by omega)
      rcases Nat.lt_or_ge c 3 with hc3 | hc3
      · have c2' : 11^c ≤ 11^2 := pw (by norm_num) (by omega)
        exact absurd (upper (by omega : 82*s ≤ 121*(3^a+1)) (by omega : 21*t ≤ 26*(5^b+1))
          (by omega : 122*w ≤ 133*(11^c+1)) eqn pos) (by norm_num)
      · have c3 : 11^3 ≤ 11^c := pw (by norm_num) hc3
        exact absurd (lower (by omega : 121*(3^a+1) ≤ 82*s) (by omega : 26*(5^b+1) ≤ 21*t)
          (by omega : 122*(11^c+1) ≤ 111*w) eqn pos) (by norm_num)
    · have b4 : 5^4 ≤ 5^b := pw (by norm_num) hb4
      exact absurd (lower (by omega : 121*(3^a+1) ≤ 82*s) (by omega : 781*(5^b+1) ≤ 626*t)
        (by omega : 133*(11^c+1) ≤ 122*w) eqn pos) (by norm_num)
  · have a5 : 3^5 ≤ 3^a := pw (by norm_num) h5
    exact absurd (lower (by omega : 91*(3^a+1) ≤ 61*s) (by omega : 26*(5^b+1) ≤ 21*t)
      (by omega : 133*(11^c+1) ≤ 122*w) eqn pos) (by norm_num)

private theorem odd13 {a b c s t w : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (S : s*3+1 = s+3*3^a) (T : t*5+1 = t+5*5^b) (W : w*13+1 = w+13*13^c)
    (eqn : s*t*w = 2*((3^a+1)*(5^b+1)*(13^c+1))) : False := by
  have pos : 0 < (3^a+1)*(5^b+1)*(13^c+1) := by positivity
  have b2 : 5^2 ≤ 5^b := pw (by norm_num) hb
  have c2 : 13^2 ≤ 13^c := pw (by norm_num) hc
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · have a4' : 3^a ≤ 3^4 := pw (by norm_num) (by omega)
    exact absurd (upper (by omega : 82*s ≤ 121*(3^a+1)) (by omega : 4*t ≤ 5*(5^b+1))
      (by omega : 12*w ≤ 13*(13^c+1)) eqn pos) (by norm_num)
  have a5 : 3^5 ≤ 3^a := pw (by norm_num) h5
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · have b2' : 5^b ≤ 5^2 := pw (by norm_num) (by omega)
    exact absurd (upper (by omega : 2*s ≤ 3*(3^a+1)) (by omega : 26*t ≤ 31*(5^b+1))
      (by omega : 12*w ≤ 13*(13^c+1)) eqn pos) (by norm_num)
  rcases Nat.lt_or_ge b 4 with hb4 | hb4
  · have b3 : 5^3 ≤ 5^b := pw (by norm_num) hb3
    have b3' : 5^b ≤ 5^3 := pw (by norm_num) (by omega)
    rcases Nat.lt_or_ge a 6 with h6 | h6
    · have a5' : 3^a ≤ 3^5 := pw (by norm_num) (by omega)
      rcases Nat.lt_or_ge c 4 with hc4 | hc4
      · have c3' : 13^c ≤ 13^3 := pw (by norm_num) (by omega)
        exact absurd (upper (by omega : 61*s ≤ 91*(3^a+1)) (by omega : 21*t ≤ 26*(5^b+1))
          (by omega : 157*w ≤ 170*(13^c+1)) eqn pos) (by norm_num)
      · have c4 : 13^4 ≤ 13^c := pw (by norm_num) hc4
        exact absurd (lower (by omega : 91*(3^a+1) ≤ 61*s) (by omega : 26*(5^b+1) ≤ 21*t)
          (by omega : 30941*(13^c+1) ≤ 28562*w) eqn pos) (by norm_num)
    · have a6 : 3^6 ≤ 3^a := pw (by norm_num) h6
      rcases Nat.lt_or_ge c 3 with hc3 | hc3
      · have c2' : 13^c ≤ 13^2 := pw (by norm_num) (by omega)
        exact absurd (upper (by omega : 2*s ≤ 3*(3^a+1)) (by omega : 21*t ≤ 26*(5^b+1))
          (by omega : 170*w ≤ 183*(13^c+1)) eqn pos) (by norm_num)
      · have c3 : 13^3 ≤ 13^c := pw (by norm_num) hc3
        exact absurd (lower (by omega : 1093*(3^a+1) ≤ 730*s) (by omega : 26*(5^b+1) ≤ 21*t)
          (by omega : 170*(13^c+1) ≤ 157*w) eqn pos) (by norm_num)
  · have b4 : 5^4 ≤ 5^b := pw (by norm_num) hb4
    exact absurd (lower (by omega : 91*(3^a+1) ≤ 61*s) (by omega : 781*(5^b+1) ≤ 626*t)
      (by omega : 183*(13^c+1) ≤ 170*w) eqn pos) (by norm_num)

private theorem sigma_gt {r c : ℕ} (hr : r.Prime) (hc : 2 ≤ c) : r^c + 2 ≤ σ 1 (r^c) := by
  have g := sigma_geom (a := c) hr
  have h2 := hr.two_le
  have hz : r*2 ≤ r^c := by
    calc r*2 ≤ r*r := Nat.mul_le_mul_left r h2
      _ = r^2 := (sq r).symm
      _ ≤ r^c := Nat.pow_le_pow_right hr.pos hc
  by_contra h
  have h' : σ 1 (r^c) ≤ r^c + 1 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
  have e := Nat.mul_le_mul_right k h'
  nlinarith [e, g, hz]

private theorem even3 {r a b c s t w : ℕ} (hr : r.Prime) (hr3 : 3 < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (S : s*2+1 = s+2*2^a) (T : t*3+1 = t+3*3^b) (W : w*r+1 = w+r*r^c)
    (hw : r^c+2 ≤ w) (lb : 12+1 ≤ r → 12*w < (12+1)*(r^c+1))
    (eqn : s*t*w = 2*((2^a+1)*(3^b+1)*(r^c+1))) : False := by
  have pos : 0 < (2^a+1)*(3^b+1)*(r^c+1) := by positivity
  have a2 : 2^2 ≤ 2^a := pw (by norm_num) ha
  have b2 : 3^2 ≤ 3^b := pw (by norm_num) hb
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · have a2' : 2^a ≤ 2^2 := pw (by norm_num) (by omega)
    have hs : s = 7 := by omega
    have hX : 2^a = 4 := by omega
    rw [hs, hX] at eqn
    rcases Nat.lt_or_ge b 3 with hb3 | hb3
    · have b2' : 3^b ≤ 3^2 := pw (by norm_num) (by omega)
      have ht : t = 13 := by omega
      have hY : 3^b = 9 := by omega
      rw [ht, hY] at eqn
      have eqn' : 91*w = 100*(r^c+1) := by omega
      rcases Nat.lt_or_ge r 13 with hr13 | hr13
      · by_cases h11 : r = 11
        · subst h11
          rcases Nat.lt_or_ge c 3 with hc3 | hc3
          · have c2 : 11^2 ≤ 11^c := pw (by norm_num) hc
            have c2' : 11^c ≤ 11^2 := pw (by norm_num) (by omega)
            omega
          · have c3 : 11^3 ≤ 11^c := pw (by norm_num) hc3
            omega
        · interval_cases r <;> omega
      · have l := lb (by omega)
        omega
    · have b3 : 3^3 ≤ 3^b := pw (by norm_num) hb3
      have h2 : 10*(3^b+1) ≤ 7*t := by omega
      have e := Nat.mul_le_mul h2 hw
      rw [eqn] at e
      nlinarith [e]
  · have a3 : 2^3 ≤ 2^a := pw (by norm_num) ha3
    exact absurd (lower (by omega : 5*(2^a+1) ≤ 3*s) (by omega : 13*(3^b+1) ≤ 10*t)
      (by omega : 1*(r^c+1) ≤ 1*w) eqn pos) (by norm_num)

private theorem odd_sigma {q b : ℕ} (hq : q.Prime) (hodd : Odd q) (hb : Even b) :
    Odd (σ 1 (q^b)) := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hb
  clear hb
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]
    exact ih.add_even ((hodd.pow).add_odd hodd.pow)

def H1 : Prop := ∀ a b c q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q < r → 2 ≤ a → 3 ≤ b → 3 ≤ c →
  Odd b → Odd c →
  σ 1 (2^a) * σ 1 (q^b) * σ 1 (r^c) ≠ 2 * ((2^a+1) * (q^b+1) * (r^c+1))

def H2 : Prop := ∀ a b c q r : ℕ, q.Prime → r.Prime → 5 ≤ q → 5 ≤ r → q ≠ r → 2 ≤ a → 2 ≤ b →
  3 ≤ c → Even b → Odd c →
  σ 1 (2^a) * σ 1 (q^b) * σ 1 (r^c) ≠ 2 * ((2^a+1) * (q^b+1) * (r^c+1))

theorem ordered (h1 : H1) (h2 : H2) {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ A (p^a * q^b * r^c) := by
  intro hA
  have eqn := key hp hq hr hpq.ne (hpq.trans hqr).ne hqr.ne (by omega) (by omega) (by omega) hA
  have pos : 0 < (p^a+1)*(q^b+1)*(r^c+1) := by positivity
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge p 5 with hp5 | hp5
  · interval_cases p
    · rcases Nat.lt_or_ge q 5 with hq5 | hq5
      · interval_cases q
        · exact even3 hr hqr ha hb hc (sigma_geom hp) (sigma_geom hq) (sigma_geom hr)
            (sigma_gt hr hc) (fun h => local_bound hr h) eqn
        · exact absurd hq (by norm_num)
      · have hs : Odd (σ 1 (2^a)) := by
          have g := sigma_geom (a := a) hp
          exact Nat.odd_iff.2 (by omega)
        have hqo : Odd q := hq.odd_of_ne_two (by omega)
        have hro : Odd r := hr.odd_of_ne_two (by omega)
        rcases Nat.even_or_odd b with hbe | hbo
        · rcases Nat.even_or_odd c with hce | hco
          · have hodd := (hs.mul (odd_sigma hq hqo hbe)).mul (odd_sigma hr hro hce)
            rw [eqn] at hodd
            exact Nat.not_odd_iff_even.2 (even_two_mul _) hodd
          · have hc3 : 3 ≤ c := by
              obtain ⟨k, hk⟩ := hco
              omega
            exact h2 a b c q r hq hr hq5 (by omega) hqr.ne ha hb hc3 hbe hco eqn
        · have hb3 : 3 ≤ b := by
            obtain ⟨k, hk⟩ := hbo
            omega
          rcases Nat.even_or_odd c with hce | hco
          · exact h2 a c b r q hr hq (by omega) hq5 hqr.ne' ha hc hb3 hce hbo
              (by linear_combination eqn)
          · have hc3 : 3 ≤ c := by
              obtain ⟨k, hk⟩ := hco
              omega
            exact h1 a b c q r hq hr hq5 hqr ha hb3 hc3 hbo hco eqn
    · rcases Nat.lt_or_ge q 7 with hq7 | hq7
      · interval_cases q
        · exact absurd hq (by norm_num)
        · rcases Nat.lt_or_ge r 17 with hr17 | hr17
          · interval_cases r <;> first
              | exact odd7 ha hb hc (sigma_geom hp) (sigma_geom hq) (sigma_geom hr) eqn
              | exact odd11 ha hb hc (sigma_geom hp) (sigma_geom hq) (sigma_geom hr) eqn
              | exact odd13 hb hc (sigma_geom hp) (sigma_geom hq) (sigma_geom hr) eqn
              | norm_num at hr
          · exact absurd (upper (local_bound (k := 2) hp (by omega)).le
              (local_bound (k := 4) hq (by omega)).le (local_bound (k := 16) hr (by omega)).le
              eqn pos) (by norm_num)
        · exact absurd hq (by norm_num)
      · rcases Nat.lt_or_ge r 9 with hr9 | hr9
        · obtain rfl : r = 8 := by omega
          exact absurd hr (by norm_num)
        · exact absurd (upper (local_bound (k := 2) hp (by omega)).le
            (local_bound (k := 6) hq (by omega)).le (local_bound (k := 8) hr (by omega)).le
            eqn pos) (by norm_num)
    · exact absurd hp (by norm_num)
  · exact absurd (upper (local_bound (k := 4) hp (by omega)).le
      (local_bound (k := 5) hq (by omega)).le (local_bound (k := 6) hr (by omega)).le
      eqn pos) (by norm_num)

theorem unordered (h1 : H1) (h2 : H2) {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) : ¬ A (p^a * q^b * r^c) := by
  rcases lt_or_gt_of_ne hpq with pq | pq <;> rcases lt_or_gt_of_ne hpr with pr | pr <;>
    rcases lt_or_gt_of_ne hqr with qr | qr
  · exact ordered h1 h2 hp hq hr pq qr ha hb hc
  · rw [show p^a*q^b*r^c = p^a*r^c*q^b by ring]
    exact ordered h1 h2 hp hr hq pr qr ha hc hb
  · omega
  · rw [show p^a*q^b*r^c = r^c*p^a*q^b by ring]
    exact ordered h1 h2 hr hp hq pr pq hc ha hb
  · rw [show p^a*q^b*r^c = q^b*p^a*r^c by ring]
    exact ordered h1 h2 hq hp hr pq pr hb ha hc
  · omega
  · rw [show p^a*q^b*r^c = q^b*r^c*p^a by ring]
    exact ordered h1 h2 hq hr hp qr pr hb hc ha
  · rw [show p^a*q^b*r^c = r^c*q^b*p^a by ring]
    exact ordered h1 h2 hr hq hp qr pq hc hb ha

theorem main : H1 → H2 → OMA.R_OeisA63880_unique_primitive_108_R1.H1 := by
  intro h1 h2 n hcard hn
  have hA := hn.mem
  have hn0 := hA.1.ne'
  have fac := Nat.prod_primeFactors_pow_factorization hn0
  have expon {p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p :=
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn0).1
      (powerful_of_isPrimitiveTerm hn p hp)
  obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.1 hcard
  have pm : p ∈ n.primeFactors := by simp [hs]
  have qm : q ∈ n.primeFactors := by simp [hs]
  have rm : r ∈ n.primeFactors := by simp [hs]
  rw [hs, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr, ← mul_assoc] at fac
  rw [fac] at hA
  exact unordered h1 h2 (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)
    (Nat.prime_of_mem_primeFactors rm) hpq hpr hqr (expon pm) (expon qm) (expon rm) hA

end OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1
