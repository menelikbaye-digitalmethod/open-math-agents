import OMAStatements.S_oeis_a235334

-- Reduction oeis-a235334.R2 of A235334.
-- Credit: @marbin2050
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a235334_R2

/-- The quartic branch associated with integral points on `Y^2 = X^3 + 18X`,
via `X = 3t^2`, `Y = 9tw`. See https://www.lmfdb.org/EllipticCurve/Q/2304/a/2. -/
def H1 : Prop := ∀ t w : ℕ, t ^ 4 + 2 = 3 * w ^ 2 → t = 1

/-- The quartic branch associated with integral points on `Y^2 = X^3 + 588X`,
via `X = 7t^2`, `Y = 49tw`. See https://www.lmfdb.org/EllipticCurve/Q/28224/d/2. -/
def H2 : Prop := ∀ t w : ℕ, t ^ 4 + 12 = 7 * w ^ 2 → t = 2

/-- The remaining squarefree branch, after excluding divisibility by `3` and `7`. -/
def H3 : Prop := ∀ t n : ℕ, 2 ≤ t → n = (2 * t ^ 2 - 1) * (2 * t ^ 2 + 1) →
  3 ∣ t → ¬7 ∣ n → Squarefree n →
  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → p % 8 ≠ 1 → q % 8 ≠ 1 → p = q) →
  (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
  (2 * t ^ 2 - 1).Prime ∧ (2 * t ^ 2 + 1).Prime



lemma square_mod_eight (s : ℕ) : (s * s) % 8 = 0 ∨ (s * s) % 8 = 1 ∨ (s * s) % 8 = 4 := by
  have hs : s % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : s % 8 <;> norm_num [Nat.mul_mod, h]

lemma square_mod_four (s : ℕ) : (s * s) % 4 = 0 ∨ (s * s) % 4 = 1 := by
  have hs : s % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : s % 4 <;> norm_num [Nat.mul_mod, h]

lemma square_mod_three (s : ℕ) : (s * s) % 3 = 0 ∨ (s * s) % 3 = 1 := by
  have hs : s % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : s % 3 <;> norm_num [Nat.mul_mod, h]

lemma scaled_pair_dvd (p a b : ℕ) (hp : p.Prime)
    (hsq : IsSquare (p * a + p * b)) : p ∣ a + b := by
  obtain ⟨r, hr⟩ := hsq
  have hpr : p ∣ r := hp.dvd_of_dvd_pow (n := 2) (by
    rw [pow_two, ← hr]
    exact dvd_add (dvd_mul_right p a) (dvd_mul_right p b))
  obtain ⟨k, hk⟩ := hpr
  refine ⟨k * k, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  calc
    p * (a + b) = p * a + p * b := by ring
    _ = r * r := hr
    _ = p * (p * (k * k)) := by rw [hk]; ring

lemma odd_of_factor_sums (n : ℕ) (hn : 3 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro heven
  obtain ⟨m, hm⟩ := heven.two_dvd
  have hmpos : 0 < m := by nlinarith
  obtain ⟨s, hs⟩ := P 1 n (by decide) (by omega) (by simp)
  obtain ⟨t, ht⟩ := P 2 m (by decide) hmpos hm.symm
  have hs8 := congrArg (fun z : ℕ => z % 8) hs
  have ht4 := congrArg (fun z : ℕ => z % 4) ht
  have hres8 := square_mod_eight s
  have hres4 := square_mod_four t
  omega

lemma no_square_divisor_near_factor (n p A B : ℕ)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (hp : p.Prime) (hApos : 0 < A) (hBpos : 0 < B) (hAB : A * B = n)
    (hnear : A + 2 = B ∨ B + 2 = A) (hdiv : p * p ∣ A) : False := by
  obtain ⟨u, hu⟩ := hdiv
  have hppos : 0 < p := hp.pos
  have hup : 0 < u := by nlinarith
  have hsq1 := P p (p * (u * B)) hp.pos (by positivity) (by rw [← hAB, hu]; ring)
  have hd1 : p ∣ 1 + u * B := scaled_pair_dvd p 1 (u * B) hp (by simpa using hsq1)
  have hsq2 := P (p * u) (p * B) (by positivity) (by positivity) (by rw [← hAB, hu]; ring)
  have hd2 : p ∣ u + B := scaled_pair_dvd p u B hp hsq2
  have h1 : (1 : ZMod p) + (u : ZMod p) * B = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      (ZMod.natCast_eq_zero_iff (1 + u * B) p).mpr hd1
  have h2 : (u : ZMod p) + B = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (u + B) p).mpr hd2
  have hA0 : (A : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff A p).mpr
    rw [hu]
    exact ⟨p * u, by ring⟩
  have hB1 : (B : ZMod p) ^ 2 = 1 := by
    calc
      (B : ZMod p) ^ 2 = B * (u + B) - (1 + u * B) + 1 := by ring
      _ = 1 := by rw [h1, h2]; ring
  have hB4 : (B : ZMod p) ^ 2 = 4 := by
    rcases hnear with hnear | hnear
    · have hz := congrArg (fun v : ℕ => (v : ZMod p)) hnear
      push_cast at hz
      rw [hA0] at hz
      have hB2 : (B : ZMod p) = 2 := by simpa using hz.symm
      rw [hB2]
      norm_num
    · have hz := congrArg (fun v : ℕ => (v : ZMod p)) hnear
      push_cast at hz
      rw [hA0] at hz
      calc
        (B : ZMod p) ^ 2 = (B + 2) * (B - 2) + 4 := by ring
        _ = 4 := by rw [hz]; ring
  have h3 : (3 : ZMod p) = 0 := by linear_combination hB1 - hB4
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
  subst p
  obtain ⟨r, hr⟩ := P 9 (u * B) (by decide) (by positivity) (by rw [← hAB, hu]; ring)
  have hr3 := congrArg (fun z : ℕ => z % 3) hr
  have hm3 := Nat.mod_eq_zero_of_dvd hd1
  have hres := square_mod_three r
  omega

theorem squarefree_of_factor_sums (n : ℕ) (hn : 3 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hdiv
  have hnodd := odd_of_factor_sums n hn P
  have hpne2 : p ≠ 2 := by
    intro h
    subst p
    exact hnodd.not_two_dvd_nat (dvd_trans (dvd_mul_right 2 2) hdiv)
  obtain ⟨s, hs⟩ := P 1 n (by decide) (by omega) (by simp)
  have hspos : 1 < s := by nlinarith
  have hprod : (s - 1) * (s + 1) = n := by
    have hsub : s - 1 + 1 = s := by omega
    nlinarith
  have hnear : s - 1 + 2 = s + 1 := by omega
  have hnotboth : ¬(p ∣ s - 1 ∧ p ∣ s + 1) := by
    rintro ⟨ha, hb⟩
    have hp2 : p ∣ 2 := by
      have hd := Nat.dvd_sub hb ha
      convert hd using 1; omega
    exact hpne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
  have hpdiv : p ∣ (s - 1) * (s + 1) := by
    rw [hprod]
    exact dvd_trans (dvd_mul_right p p) hdiv
  rcases hp.dvd_mul.mp hpdiv with ha | hb
  · have hcop : (p ^ 2).Coprime (s + 1) :=
      (hp.coprime_iff_not_dvd.mpr (fun hb => hnotboth ⟨ha, hb⟩)).pow_left 2
    have hsqdiv : p * p ∣ s - 1 := by
      have hd : p ^ 2 ∣ (s - 1) * (s + 1) := by simpa [pow_two, hprod] using hdiv
      simpa only [pow_two] using hcop.dvd_of_dvd_mul_right hd
    exact no_square_divisor_near_factor n p (s - 1) (s + 1) P hp (by omega)
      (by omega) hprod (Or.inl hnear) hsqdiv
  · have hprod' : (s + 1) * (s - 1) = n := by rw [mul_comm, hprod]
    have hcop : (p ^ 2).Coprime (s - 1) :=
      (hp.coprime_iff_not_dvd.mpr (fun ha => hnotboth ⟨ha, hb⟩)).pow_left 2
    have hsqdiv : p * p ∣ s + 1 := by
      have hd : p ^ 2 ∣ (s + 1) * (s - 1) := by simpa [pow_two, hprod'] using hdiv
      simpa only [pow_two] using hcop.dvd_of_dvd_mul_right hd
    exact no_square_divisor_near_factor n p (s + 1) (s - 1) P hp (by omega)
      (by omega) hprod' (Or.inr hnear) hsqdiv





lemma prime_divisor_isSquare (n p q : ℕ) (hn : 0 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    IsSquare (q : ZMod p) := by
  obtain ⟨m, hm⟩ := hqn
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hm
    omega
  have hpnotq : ¬p ∣ q := by
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hpm : p ∣ m := by
    have hd : p ∣ q * m := by rw [← hm]; exact hpn
    exact (hp.dvd_mul.mp hd).resolve_left hpnotq
  obtain ⟨r, hr⟩ := P q m hq.pos hmpos hm.symm
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
  have hz := congrArg (fun v : ℕ => (v : ZMod p)) hr
  push_cast at hz
  exact ⟨(r : ZMod p), by simpa [hm0] using hz⟩

theorem mutual_prime_residues (n p q : ℕ) (hn : 0 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    IsSquare (q : ZMod p) ∧ IsSquare (p : ZMod q) :=
  ⟨prime_divisor_isSquare n p q hn P hp hq hpq hpn hqn,
    prime_divisor_isSquare n q p hn P hq hp (Ne.symm hpq) hqn hpn⟩

theorem not_both_three_mod_four (n p q : ℕ) (hn : 0 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ¬(p % 4 = 3 ∧ q % 4 = 3) := by
  rintro ⟨hp4, hq4⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hqp, hpq'⟩ := mutual_prime_residues n p q hn P hp hq hpq hpn hqn
  exact ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp4 hq4 hpq).mp hqp) hpq'

/-- This restriction needs only the displayed near-factor form, not the factor-sum property. -/
theorem no_five_mod_eight (n t p : ℕ) (hn : 0 < n)
    (hform : n = (2 * t ^ 2 - 1) * (2 * t ^ 2 + 1))
    (hp : p.Prime) (hpn : p ∣ n) : p % 8 ≠ 5 := by
  intro hp8
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    simp [ht0] at hform
    omega
  have hsub : 2 * t ^ 2 - 1 + 1 = 2 * t ^ 2 := by
    have : 0 < 2 * t ^ 2 := by positivity
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hpne2 : p ≠ 2 := by omega
  have hz : ((2 * t ^ 2 - 1 : ℕ) : ZMod p) * ((2 * t ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_mul, ← hform]
    exact (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have hlow : ((2 * t ^ 2 - 1 : ℕ) : ZMod p) = 2 * (t : ZMod p) ^ 2 - 1 := by
    have hs := congrArg (fun v : ℕ => (v : ZMod p)) hsub
    push_cast at hs
    linear_combination hs
  rw [hlow] at hz
  push_cast at hz
  rcases mul_eq_zero.mp hz with h | h
  · have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨2 * (t : ZMod p), ?_⟩
      linear_combination -2 * h
    have hres := (ZMod.exists_sq_eq_two_iff hpne2).mp hsq
    omega
  · have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2 * (t : ZMod p), ?_⟩
      linear_combination -2 * h
    have hres := (ZMod.exists_sq_eq_neg_two_iff hpne2).mp hsq
    omega

theorem unique_prime_not_one_mod_eight (n t p q : ℕ) (hn : 0 < n)
    (P : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (hform : n = (2 * t ^ 2 - 1) * (2 * t ^ 2 + 1))
    (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n)
    (hp8 : p % 8 ≠ 1) (hq8 : q % 8 ≠ 1) : p = q := by
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    simp [ht0] at hform
    omega
  have hlowodd : Odd (2 * t ^ 2 - 1) := by
    refine ⟨t ^ 2 - 1, ?_⟩
    have : 0 < t ^ 2 := by positivity
    omega
  have hnodd : Odd n := by
    rw [hform]
    exact hlowodd.mul (odd_two_mul_add_one (t ^ 2))
  have hpne2 : p ≠ 2 := by
    intro hp2
    exact hnodd.not_two_dvd_nat (by simpa [hp2] using hpn)
  have hqne2 : q ≠ 2 := by
    intro hq2
    exact hnodd.not_two_dvd_nat (by simpa [hq2] using hqn)
  have hpodd := (hp.mod_two_eq_one_iff_ne_two).mpr hpne2
  have hqodd := (hq.mod_two_eq_one_iff_ne_two).mpr hqne2
  have hp5 := no_five_mod_eight n t p hn hform hp hpn
  have hq5 := no_five_mod_eight n t q hn hform hq hqn
  have hp4 : p % 4 = 3 := by omega
  have hq4 : q % 4 = 3 := by omega
  by_contra hpq
  exact not_both_three_mod_four n p q hn P hp hq hpq hpn hqn ⟨hp4, hq4⟩

lemma even_root {z : ℕ} (h : (z * z) % 2 = 0) : ∃ w, z = 2 * w := by
  have hz : z % 2 = 0 := by
    have hc : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hc with hc | hc
    · exact hc
    · have : (z * z) % 2 = 1 := by simp [Nat.mul_mod, hc]
      omega
  exact ⟨z / 2, by omega⟩

lemma normalize {n : ℕ} (hn : 3 < n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ t : ℕ, 2 ≤ t ∧ n + 1 = 4 * t ^ 4 ∧
      n = (2 * t ^ 2 - 1) * (2 * t ^ 2 + 1) := by
  obtain ⟨s, hs⟩ := hP 1 n (by omega) (by omega) (by omega)
  have hspos : 2 ≤ s := by nlinarith
  have hsm : s - 1 + 1 = s := by omega
  have hfac : (s - 1) * (s + 1) = n := by nlinarith
  obtain ⟨z, hz⟩ := hP (s - 1) (s + 1) (by omega) (by omega) hfac
  have hzs : z * z = 2 * s := by omega
  obtain ⟨t, hzt⟩ := even_root (by omega : (z * z) % 2 = 0)
  have hst : s = 2 * t ^ 2 := by nlinarith [hzt]
  have ht : 2 ≤ t := by
    by_contra hc
    have : t = 0 ∨ t = 1 := by omega
    rcases this with ht | ht <;> subst t <;> norm_num at hst <;> nlinarith
  have htbase : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hsub : 2 * t ^ 2 - 1 + 1 = 2 * t ^ 2 := by omega
  refine ⟨t, ht, ?_, ?_⟩ <;> nlinarith [sq_nonneg (t ^ 2)]

lemma divisor_quartic {n t p k : ℕ} (hn : 0 < n)
    (hform : n + 1 = 4 * t ^ 4) (hp : 0 < p) (hpodd : p % 2 = 1)
    (hpk : p ^ 2 = 4 * k + 1) (hpd : p ∣ n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ w : ℕ, t ^ 4 + k = p * w ^ 2 := by
  obtain ⟨q, hq⟩ := hpd
  have hqpos : 0 < q := by nlinarith [hq]
  obtain ⟨z, hz⟩ := hP p q hp hqpos hq.symm
  have hnm : n % 2 = 1 := by omega
  have hqm : q % 2 = 1 := by
    have hm := congrArg (fun x : ℕ => x % 2) hq
    simp only [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod] at hm
    omega
  have hzm : (z * z) % 2 = 0 := by
    rw [← hz]
    simp [Nat.add_mod, hpodd, hqm]
  obtain ⟨w, hw⟩ := even_root hzm
  refine ⟨w, ?_⟩
  rw [hw] at hz
  have hscaled := congrArg (fun x : ℕ => p * x) hz
  nlinarith [hq, hpk, hscaled]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a235334.main := by
  intro h1 h2 h3 n hn hP
  obtain ⟨t, ht, hform, hnfac⟩ := normalize hn hP
  have hn3 : ¬3 ∣ n := by
    intro hd
    obtain ⟨w, hw⟩ := divisor_quartic (by omega : 0 < n) hform
      (by decide : 0 < 3) (by decide : 3 % 2 = 1) (by decide : 3 ^ 2 = 4 * 2 + 1) hd hP
    have ht1 := h1 t w hw
    omega
  have ht3 : 3 ∣ t := by
    apply Nat.dvd_of_mod_eq_zero
    have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases htmod with htmod | htmod | htmod
    · exact htmod
    all_goals
      have hpow : (4 * t ^ 4) % 3 = 1 := by norm_num [Nat.mul_mod, Nat.pow_mod, htmod]
      have hm := congrArg (fun x : ℕ => x % 3) hform
      have hnmod : n % 3 = 0 := by omega
      exact False.elim (hn3 (Nat.dvd_of_mod_eq_zero hnmod))
  have hn7 : ¬7 ∣ n := by
    intro hd
    obtain ⟨w, hw⟩ := divisor_quartic (by omega : 0 < n) hform
      (by decide : 0 < 7) (by decide : 7 % 2 = 1) (by decide : 7 ^ 2 = 4 * 12 + 1) hd hP
    have ht2 := h2 t w hw
    subst t
    norm_num at ht3
  have hunique : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n →
      p % 8 ≠ 1 → q % 8 ≠ 1 → p = q := by
    intro p q hp hq hpn hqn hp8 hq8
    exact unique_prime_not_one_mod_eight n t p q (by omega) hP hnfac hp hq hpn hqn hp8 hq8
  obtain ⟨hlo, hhi⟩ := h3 t n ht hnfac ht3 hn7 (squarefree_of_factor_sums n hn hP) hunique hP
  have htbase : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hnear : 2 * t ^ 2 - 1 + 2 = 2 * t ^ 2 + 1 := by omega
  constructor
  · refine ⟨2 * t ^ 2 - 1, hlo, ?_, ?_⟩
    · simpa only [hnear] using hhi
    · simpa only [hnear] using hnfac
  · simpa only [Nat.add_comm] using hP 1 n (by decide) (by omega) (by simp)

end OMA.R_oeis_a235334_R2