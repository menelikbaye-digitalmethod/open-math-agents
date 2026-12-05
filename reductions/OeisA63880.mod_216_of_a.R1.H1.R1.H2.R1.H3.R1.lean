import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H3.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H3
-- Credit: @galkatz373. Uses unitary divisor decomposition from desenyon (reduction 1353) / PanPapag.

/-!
# Exact ratio elimination of `|T| ≤ 4` and forcing `3 ∈ T` for `|T| ∈ {5, 6}` in the pure-odd `q^(8j+11)` case

For odd `m` with `A m` (`σ 1 m = 2 * usigma m`), `m.factorization q = 8*j + 11`, and every other prime
divisor `p` of `m` having `m.factorization p % 4 = 1`:
1. Every prime `p` with `m.factorization p = 1` cancels from `σ 1 m = 2 * usigma m`, leaving the
   symmetric exact rational product identity `∏ p ∈ T, fe p (m.factorization p) = 2` over
   `T = m.primeFactors.filter (fun p => 5 ≤ m.factorization p)`, where every `p ∈ T` has
   exponent in `{5, 9, 11}` or `≥ 13`.
2. Since `fe p 5 ≤ fe p e < p / (p - 1)` for `e ≥ 5`, analytic cuts eliminate `T.card ≤ 3`
   completely and reduce `T.card = 4` to two finite families (189 quadruples total), every one
   eliminated by certified exact-integer exponent splitting on `(e0, e1)`.
3. For `T.card = 5` and `T.card = 6`, omitting `3` from `T` bounds the product strictly below
   `(5/4)(7/6)(11/10)(13/12)(17/16)(19/18) < 2`, forcing `5 ≤ m.factorization 3`.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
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
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

private def feq (p e : ℕ) : ℚ := ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e + 1 : ℕ) : ℚ)

private def finfq (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)

private theorem sigma_prime_pow_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p - 1 : ℕ) : ℚ) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast [Nat.cast_sub hp1]
  have h := geom_sum_mul (p : ℚ) (e + 1)
  linarith

private theorem feq_eq_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    feq p e = ((p : ℚ) ^ (e + 1) - 1) / (((p - 1 : ℕ) : ℚ) * ((p ^ e + 1 : ℕ) : ℚ)) := by
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [feq, div_eq_div_iff hden.ne' (mul_pos hp1 hden).ne']
  have hf := sigma_prime_pow_formula hp e
  linear_combination ((p ^ e + 1 : ℕ) : ℚ) * hf

private theorem feq_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < feq p e := by
  rw [feq]
  apply div_pos
  · exact_mod_cast ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero e hp.ne_zero)
  · positivity

private theorem finfq_pos {p : ℕ} (hp : 2 ≤ p) : 0 < finfq p := by
  rw [finfq]
  apply div_pos
  · positivity
  · exact_mod_cast (by omega : 0 < p - 1)

private theorem feq_ge_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) : 1 ≤ feq p e := by
  rw [feq_eq_formula hp e]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ (mul_pos hp1 hden)]
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast, hcast2, pow_succ]
  have hpe : (p : ℚ) ≤ (p : ℚ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) p
  nlinarith

private theorem feq_lt_finfq {p : ℕ} (hp : p.Prime) (e : ℕ) : feq p e < finfq p := by
  rw [feq_eq_formula hp e, finfq]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ (mul_pos hp1 hden) hp1]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast2]
  have hlt : (p : ℚ) ^ (e + 1) - 1 < (p : ℚ) * ((p : ℚ) ^ e + 1) := by
    rw [pow_succ]; nlinarith
  nlinarith

private theorem feq_mono {p : ℕ} (hp : p.Prime) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    feq p e₁ ≤ feq p e₂ := by
  rw [feq_eq_formula hp e₁, feq_eq_formula hp e₂]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hd1 : (0 : ℚ) < ((p ^ e₁ + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((p ^ e₂ + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp1 hd1) (mul_pos hp1 hd2)]
  have hpow : (p : ℚ) ^ e₁ ≤ (p : ℚ) ^ e₂ := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos h
  have hc1 : ((p ^ e₁ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₁ + 1 := by push_cast; rfl
  have hc2 : ((p ^ e₂ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₂ + 1 := by push_cast; rfl
  rw [hc1, hc2]
  have hdiff : ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) =
      ((p : ℚ) + 1) * ((p : ℚ) ^ e₂ - (p : ℚ) ^ e₁) := by
    rw [pow_succ, pow_succ]; ring
  have hnn : 0 ≤ ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) := by
    rw [hdiff]; positivity
  nlinarith

private theorem finfq_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : finfq b ≤ finfq a := by
  rw [finfq, finfq]
  have ha1 : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hb1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  rw [div_le_div_iff₀ hb1 ha1]
  have hca : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcb : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hca, hcb]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith

private theorem ratio_identity_T {m q j : ℕ} (hq : m.factorization q = 8 * j + 11)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) (hA : A m) :
    ∏ p ∈ m.primeFactors.filter (fun p => 5 ≤ m.factorization p),
      feq p (m.factorization p) = 2 := by
  have hm0 : 0 < m := hA.1
  obtain ⟨hσ, hu⟩ := sigma_usigma_prod m hm0
  have hprod_eq : (∏ p ∈ m.primeFactors, feq p (m.factorization p)) = 2 := by
    simp only [feq, Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun p _ => by positivity
    rw [div_eq_iff hden_pos.ne']
    have hσq : (∏ p ∈ m.primeFactors, ((σ 1 (p ^ m.factorization p) : ℕ) : ℚ)) = (σ 1 m : ℚ) := by
      exact_mod_cast hσ.symm
    have huq : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ)) = (usigma m : ℚ) := by
      exact_mod_cast hu.symm
    rw [hσq, huq]
    exact_mod_cast hA.2
  have hsplit := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => 5 ≤ m.factorization p) (fun p => feq p (m.factorization p))
  have hone : ∏ p ∈ m.primeFactors.filter (fun p => ¬ 5 ≤ m.factorization p),
      feq p (m.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp.1
    have hpos : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm0.ne' hpd
    have hpne : p ≠ q := by intro heq; subst heq; omega
    have hmod : m.factorization p % 4 = 1 := h1 p hpp hpd hpne
    have he1 : m.factorization p = 1 := by omega
    rw [he1, feq, ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, add_comm 1 p]
    have hd : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact div_self hd
  rw [hone, mul_one] at hsplit
  rw [← hsplit] at hprod_eq
  exact hprod_eq

-- Computable exact-integer box eliminator for T.card = 4.

private def loNum (p e : ℕ) : ℕ := p ^ (e + 1) - 1
private def loDen (p e : ℕ) : ℕ := (p - 1) * (p ^ e + 1)
private def hiNum (p e : ℕ) (exact : Bool) : ℕ := if exact then loNum p e else p
private def hiDen (p e : ℕ) (exact : Bool) : ℕ := if exact then loDen p e else p - 1

private def boxOk4 (p0 e0 : ℕ) (x0 : Bool) (p1 e1 : ℕ) (x1 : Bool)
    (p2 e2 : ℕ) (x2 : Bool) (p3 e3 : ℕ) (x3 : Bool) : Bool :=
  decide (2 * (loDen p0 e0 * loDen p1 e1 * loDen p2 e2 * loDen p3 e3) <
    loNum p0 e0 * loNum p1 e1 * loNum p2 e2 * loNum p3 e3) ||
  decide (hiNum p0 e0 x0 * hiNum p1 e1 x1 * hiNum p2 e2 x2 * hiNum p3 e3 x3 <
    2 * (hiDen p0 e0 x0 * hiDen p1 e1 x1 * hiDen p2 e2 x2 * hiDen p3 e3 x3))

private def checkE0 (p0 e0 : ℕ) (x0 : Bool) (p1 p2 p3 : ℕ) : Bool :=
  boxOk4 p0 e0 x0 p1 5 false p2 5 false p3 5 false ||
  (boxOk4 p0 e0 x0 p1 5 true p2 5 false p3 5 false &&
   boxOk4 p0 e0 x0 p1 9 false p2 5 false p3 5 false)

private def elim4 (p0 p1 p2 p3 : ℕ) : Bool :=
  boxOk4 p0 5 false p1 5 false p2 5 false p3 5 false ||
  (checkE0 p0 5 true p1 p2 p3 &&
   checkE0 p0 9 true p1 p2 p3 &&
   checkE0 p0 11 true p1 p2 p3 &&
   checkE0 p0 13 false p1 p2 p3)

private theorem lo_cast {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((loNum p e : ℕ) : ℚ) / ((loDen p e : ℕ) : ℚ) = feq p e := by
  rw [feq_eq_formula hp e, loNum, loDen]
  have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  push_cast [Nat.cast_sub h1]; rfl

private theorem hi_ge_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} {x : Bool}
    (h : if x then e = e0 else e0 ≤ e) :
    feq p e ≤ ((hiNum p e0 x : ℕ) : ℚ) / ((hiDen p e0 x : ℕ) : ℚ) := by
  cases x with
  | true =>
    simp only [ite_true] at h
    subst h
    simp only [hiNum, hiDen, ite_true, lo_cast hp]
    exact le_rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, hiNum, hiDen]
    exact le_of_lt (feq_lt_finfq hp e)

private theorem lo_le_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} (h : e0 ≤ e) :
    ((loNum p e0 : ℕ) : ℚ) / ((loDen p e0 : ℕ) : ℚ) ≤ feq p e := by
  rw [lo_cast hp]
  exact feq_mono hp h

private theorem boxOk4_sound {p0 p1 p2 p3 e0 e1 e2 e3 b0 b1 b2 b3 : ℕ} {x0 x1 x2 x3 : Bool}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hok : boxOk4 p0 b0 x0 p1 b1 x1 p2 b2 x2 p3 b3 x3 = true)
    (h0 : if x0 then e0 = b0 else b0 ≤ e0)
    (h1 : if x1 then e1 = b1 else b1 ≤ e1)
    (h2 : if x2 then e2 = b2 else b2 ≤ e2)
    (h3 : if x3 then e3 = b3 else b3 ≤ e3) :
    feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 ≠ 2 := by
  have hb0 : b0 ≤ e0 := by cases x0 <;> simp_all
  have hb1 : b1 ≤ e1 := by cases x1 <;> simp_all
  have hb2 : b2 ≤ e2 := by cases x2 <;> simp_all
  have hb3 : b3 ≤ e3 := by cases x3 <;> simp_all
  have hdl0 : (0 : ℚ) < ((loDen p0 b0 : ℕ) : ℚ) := by
    have := hp0.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p0 - 1) (Nat.succ_pos _)
  have hdl1 : (0 : ℚ) < ((loDen p1 b1 : ℕ) : ℚ) := by
    have := hp1.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p1 - 1) (Nat.succ_pos _)
  have hdl2 : (0 : ℚ) < ((loDen p2 b2 : ℕ) : ℚ) := by
    have := hp2.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p2 - 1) (Nat.succ_pos _)
  have hdl3 : (0 : ℚ) < ((loDen p3 b3 : ℕ) : ℚ) := by
    have := hp3.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p3 - 1) (Nat.succ_pos _)
  have hdh0 : (0 : ℚ) < ((hiDen p0 b0 x0 : ℕ) : ℚ) := by
    cases x0 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp0.two_le; exact_mod_cast (by omega : 0 < p0 - 1)
    · exact hdl0
  have hdh1 : (0 : ℚ) < ((hiDen p1 b1 x1 : ℕ) : ℚ) := by
    cases x1 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp1.two_le; exact_mod_cast (by omega : 0 < p1 - 1)
    · exact hdl1
  have hdh2 : (0 : ℚ) < ((hiDen p2 b2 x2 : ℕ) : ℚ) := by
    cases x2 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp2.two_le; exact_mod_cast (by omega : 0 < p2 - 1)
    · exact hdl2
  have hdh3 : (0 : ℚ) < ((hiDen p3 b3 x3 : ℕ) : ℚ) := by
    cases x3 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp3.two_le; exact_mod_cast (by omega : 0 < p3 - 1)
    · exact hdl3
  simp only [boxOk4, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with hlo | hhi
  · have hq_lo : (2 : ℚ) <
        (((loNum p0 b0 : ℕ) : ℚ) / ((loDen p0 b0 : ℕ) : ℚ)) *
        (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
        (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
        (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) := by
      have hcast : (2 : ℚ) * (((loDen p0 b0 : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
          ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ)) <
          ((loNum p0 b0 : ℕ) : ℚ) * ((loNum p1 b1 : ℕ) : ℚ) *
          ((loNum p2 b2 : ℕ) : ℚ) * ((loNum p3 b3 : ℕ) : ℚ) := by exact_mod_cast hlo
      have hden_pos : (0 : ℚ) < ((loDen p0 b0 : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
          ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ) := by positivity
      have hprod :
          (((loNum p0 b0 : ℕ) : ℚ) / ((loDen p0 b0 : ℕ) : ℚ)) *
          (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
          (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
          (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) =
          (((loNum p0 b0 : ℕ) : ℚ) * ((loNum p1 b1 : ℕ) : ℚ) *
           ((loNum p2 b2 : ℕ) : ℚ) * ((loNum p3 b3 : ℕ) : ℚ)) /
          (((loDen p0 b0 : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
           ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ)) := by ring
      rw [hprod, lt_div_iff₀ hden_pos]; linarith
    have hle :
        (((loNum p0 b0 : ℕ) : ℚ) / ((loDen p0 b0 : ℕ) : ℚ)) *
        (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
        (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
        (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) ≤
        feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 := by
      have hl0 := lo_le_feq hp0 hb0
      have hl1 := lo_le_feq hp1 hb1
      have hl2 := lo_le_feq hp2 hb2
      have hl3 := lo_le_feq hp3 hb3
      have h1p : 0 ≤ ((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ) := by positivity
      have h2p : 0 ≤ ((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ) := by positivity
      have h3p : 0 ≤ ((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ) := by positivity
      have h0e := (feq_pos hp0 e0).le
      have h1e := (feq_pos hp1 e1).le
      have h2e := (feq_pos hp2 e2).le
      have s1 := mul_le_mul hl0 hl1 h1p h0e
      have s2 := mul_le_mul s1 hl2 h2p (mul_nonneg h0e h1e)
      exact mul_le_mul s2 hl3 h3p (mul_nonneg (mul_nonneg h0e h1e) h2e)
    linarith
  · have hq_hi :
        (((hiNum p0 b0 x0 : ℕ) : ℚ) / ((hiDen p0 b0 x0 : ℕ) : ℚ)) *
        (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
        (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
        (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) < 2 := by
      have hcast : ((hiNum p0 b0 x0 : ℕ) : ℚ) * ((hiNum p1 b1 x1 : ℕ) : ℚ) *
          ((hiNum p2 b2 x2 : ℕ) : ℚ) * ((hiNum p3 b3 x3 : ℕ) : ℚ) <
          (2 : ℚ) * (((hiDen p0 b0 x0 : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
          ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by exact_mod_cast hhi
      have hden_pos : (0 : ℚ) < ((hiDen p0 b0 x0 : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
          ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ) := by positivity
      have hprod :
          (((hiNum p0 b0 x0 : ℕ) : ℚ) / ((hiDen p0 b0 x0 : ℕ) : ℚ)) *
          (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
          (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
          (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) =
          (((hiNum p0 b0 x0 : ℕ) : ℚ) * ((hiNum p1 b1 x1 : ℕ) : ℚ) *
           ((hiNum p2 b2 x2 : ℕ) : ℚ) * ((hiNum p3 b3 x3 : ℕ) : ℚ)) /
          (((hiDen p0 b0 x0 : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
           ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by ring
      rw [hprod, div_lt_iff₀ hden_pos]; linarith
    have hle : feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 ≤
        (((hiNum p0 b0 x0 : ℕ) : ℚ) / ((hiDen p0 b0 x0 : ℕ) : ℚ)) *
        (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
        (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
        (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by
      have hf1 := (feq_pos hp1 e1).le
      have hf2 := (feq_pos hp2 e2).le
      have hf3 := (feq_pos hp3 e3).le
      have hh0 := hi_ge_feq hp0 h0
      have hh1 := hi_ge_feq hp1 h1
      have hh2 := hi_ge_feq hp2 h2
      have hh3 := hi_ge_feq hp3 h3
      have h0h : 0 ≤ ((hiNum p0 b0 x0 : ℕ) : ℚ) / ((hiDen p0 b0 x0 : ℕ) : ℚ) := by positivity
      have h1h : 0 ≤ ((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ) := by positivity
      have h2h : 0 ≤ ((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ) := by positivity
      have s1 := mul_le_mul hh0 hh1 hf1 h0h
      have s2 := mul_le_mul s1 hh2 hf2 (mul_nonneg h0h h1h)
      exact mul_le_mul s2 hh3 hf3 (mul_nonneg (mul_nonneg h0h h1h) h2h)
    linarith

private theorem checkE0_sound {p0 p1 p2 p3 e0 e1 e2 e3 b0 : ℕ} {x0 : Bool}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hok : checkE0 p0 b0 x0 p1 p2 p3 = true)
    (h0 : if x0 then e0 = b0 else b0 ≤ e0)
    (he1 : e1 = 5 ∨ 9 ≤ e1) (he2 : 5 ≤ e2) (he3 : 5 ≤ e3) :
    feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 ≠ 2 := by
  simp only [checkE0, Bool.or_eq_true, Bool.and_eq_true] at hok
  have he1_5 : 5 ≤ e1 := by rcases he1 with rfl | h <;> omega
  rcases hok with ha | ⟨hb, hc⟩
  · exact boxOk4_sound hp0 hp1 hp2 hp3 ha h0 he1_5 he2 he3
  · rcases he1 with rfl | h9
    · exact boxOk4_sound hp0 hp1 hp2 hp3 hb h0 rfl he2 he3
    · exact boxOk4_sound hp0 hp1 hp2 hp3 hc h0 h9 he2 he3

private theorem elim4_sound {p0 p1 p2 p3 e0 e1 e2 e3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (he0 : e0 = 5 ∨ e0 = 9 ∨ e0 = 11 ∨ 13 ≤ e0)
    (he1 : e1 = 5 ∨ 9 ≤ e1) (he2 : 5 ≤ e2) (he3 : 5 ≤ e3)
    (hok : elim4 p0 p1 p2 p3 = true) :
    feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 ≠ 2 := by
  have he0_5 : 5 ≤ e0 := by rcases he0 with rfl | rfl | rfl | h <;> omega
  have he1_5 : 5 ≤ e1 := by rcases he1 with rfl | h <;> omega
  simp only [elim4, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with h0 | ⟨⟨⟨c5, c9⟩, c11⟩, c13⟩
  · exact boxOk4_sound hp0 hp1 hp2 hp3 h0 he0_5 he1_5 he2 he3
  · rcases he0 with rfl | rfl | rfl | h13
    · exact checkE0_sound hp0 hp1 hp2 hp3 c5 rfl he1 he2 he3
    · exact checkE0_sound hp0 hp1 hp2 hp3 c9 rfl he1 he2 he3
    · exact checkE0_sound hp0 hp1 hp2 hp3 c11 rfl he1 he2 he3
    · exact checkE0_sound hp0 hp1 hp2 hp3 c13 h13 he1 he2 he3

private def primes255 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private theorem mem_primes255 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 255) :
    p ∈ primes255 := by
  have htab : ∀ i : Fin 256, i.val.Prime → i.val % 2 = 1 → i.val ∈ primes255 := by decide +kernel
  exact htab ⟨p, by omega⟩ hp (Nat.odd_iff.mp hodd)

private theorem famA_ok :
    ([11, 13] : List ℕ).all (fun p2 =>
      (primes255.filter (fun p3 => p2 < p3 && p3 ≤ 28)).all (fun p3 => elim4 3 7 p2 p3)) = true := by
  decide +kernel

private theorem famB_ok :
    ([17, 19, 23, 29] : List ℕ).all (fun p2 =>
      (primes255.filter (fun p3 => p2 < p3)).all (fun p3 => elim4 3 5 p2 p3)) = true := by
  decide +kernel

private theorem prime_odd_ge_next {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (3 ≤ p) ∧ (p ≠ 3 → 5 ≤ p) ∧ (5 < p → 7 ≤ p) ∧ (7 < p → 11 ≤ p) ∧
    (11 < p → 13 ≤ p) ∧ (13 < p → 17 ≤ p) ∧ (17 < p → 19 ≤ p) ∧
    (19 < p → 23 ≤ p) ∧ (23 < p → 29 ≤ p) ∧ (29 < p → 31 ≤ p) ∧
    (31 < p → 37 ≤ p) ∧ (255 < p → 257 ≤ p) := by
  have h2 := hp.two_le
  have hmod := Nat.odd_iff.mp ho
  refine ⟨by omega, fun h => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; by_contra hc
    have : p = 9 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; omega
  · intro h; by_contra hc
    have : p = 15 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; omega
  · intro h; by_contra hc
    have : p = 21 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; by_contra hc
    have : p = 25 ∨ p = 27 := by omega
    rcases this with rfl | rfl <;> exact absurd hp (by decide)
  · intro h; omega
  · intro h; by_contra hc
    have : p = 33 ∨ p = 35 := by omega
    rcases this with rfl | rfl <;> exact absurd hp (by decide)
  · intro h; omega

private theorem sort_pairwise_lt (T : Finset ℕ) : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
    (fun h => lt_of_le_of_ne h.1 h.2)

private theorem finset_prod_sort {α : Type*} [CommMonoid α] (T : Finset ℕ) (f : ℕ → α) :
    ∏ p ∈ T, f p = ((T.sort (· ≤ ·)).map f).prod := by
  have hperm := (Finset.sort_perm_toList T (· ≤ ·)).map f
  rw [hperm.prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem prod_finfq_le_six_primes {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hcard : T.card ≤ 6) :
    ∏ p ∈ T, finfq p < 2 := by
  let L := T.sort (· ≤ ·)
  have hLlen : L.length = T.card := Finset.length_sort _
  have hLnodup : L.Pairwise (· < ·) := sort_pairwise_lt T
  have hLmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x := fun x hx => hT x ((Finset.mem_sort _).mp hx)
  have hLprod : ∏ p ∈ T, finfq p = (L.map finfq).prod := finset_prod_sort T finfq
  rw [hLprod]
  have step5 : ∀ {x y : ℕ}, x.Prime → 5 ≤ x → y.Prime → x < y → 7 ≤ y := fun _ hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.1 (by omega)
  have step7 : ∀ {x y : ℕ}, 7 ≤ x → y.Prime → x < y → 11 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.1 (by omega)
  have step11 : ∀ {x y : ℕ}, 11 ≤ x → y.Prime → x < y → 13 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.1 (by omega)
  have step13 : ∀ {x y : ℕ}, 13 ≤ x → y.Prime → x < y → 17 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.2.1 (by omega)
  have step17 : ∀ {x y : ℕ}, 17 ≤ x → y.Prime → x < y → 19 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.2.2.1 (by omega)
  match hL : L with
  | [] => norm_num
  | [a] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have hval : finfq 5 < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    have hab : a < b := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h2p := (finfq_pos hb.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le
    have hle : finfq a * finfq b ≤ finfq 5 * finfq 7 := by gcongr
    have hval : finfq 5 * finfq 7 < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have hle : finfq a * (finfq b * finfq c) ≤ finfq 5 * (finfq 7 * finfq 11) := by gcongr
    have hval : finfq 5 * (finfq 7 * finfq 11) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le
    have hle : finfq a * (finfq b * (finfq c * finfq d)) ≤
        finfq 5 * (finfq 7 * (finfq 11 * finfq 13)) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * finfq 13)) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d, e] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    obtain ⟨he, _⟩ := hLmem e (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hde : d < e := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have he17 := step13 hd13 he hde
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have h5 := finfq_anti (by omega : 2 ≤ 17) he17
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le; have hp5 := (finfq_pos he.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le; have h13p := (finfq_pos (by omega : 2 ≤ 13)).le
    have hle : finfq a * (finfq b * (finfq c * (finfq d * finfq e))) ≤
        finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * finfq 17))) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * finfq 17))) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d, e, f] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    obtain ⟨he, _⟩ := hLmem e (by simp)
    obtain ⟨hf, _⟩ := hLmem f (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hde : d < e := by simp_all
    have hef : e < f := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have he17 := step13 hd13 he hde
    have hf19 := step17 he17 hf hef
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have h5 := finfq_anti (by omega : 2 ≤ 17) he17
    have h6 := finfq_anti (by omega : 2 ≤ 19) hf19
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le; have hp5 := (finfq_pos he.two_le).le
    have hp6 := (finfq_pos hf.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le; have h13p := (finfq_pos (by omega : 2 ≤ 13)).le
    have h17p := (finfq_pos (by omega : 2 ≤ 17)).le
    have hle : finfq a * (finfq b * (finfq c * (finfq d * (finfq e * finfq f)))) ≤
        finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * (finfq 17 * finfq 19)))) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * (finfq 17 * finfq 19)))) < 2 := by
      norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen; omega

private theorem no_T_card_3 {p0 p1 p2 e0 e1 e2 : ℕ}
    (hp0 : p0.Prime) (ho0 : Odd p0) (hp1 : p1.Prime) (ho1 : Odd p1) (hp2 : p2.Prime) (ho2 : Odd p2)
    (h01 : p0 < p1) (h12 : p1 < p2) (he0 : 5 ≤ e0) (he1 : 5 ≤ e1) (he2 : 5 ≤ e2)
    (heq : feq p0 e0 * feq p1 e1 * feq p2 e2 = 2) : False := by
  have hlt : feq p0 e0 * feq p1 e1 * feq p2 e2 < finfq p0 * finfq p1 * finfq p2 := by
    have a := feq_lt_finfq hp0 e0
    have b := feq_lt_finfq hp1 e1
    have c := feq_lt_finfq hp2 e2
    have h1p := feq_pos hp1 e1
    have h2p := feq_pos hp2 e2
    have hi0 := finfq_pos hp0.two_le
    have hi1 := finfq_pos hp1.two_le
    calc feq p0 e0 * feq p1 e1 * feq p2 e2
        < finfq p0 * feq p1 e1 * feq p2 e2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right a h1p) h2p
      _ < finfq p0 * finfq p1 * feq p2 e2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left b hi0) h2p
      _ < finfq p0 * finfq p1 * finfq p2 := mul_lt_mul_of_pos_left c (mul_pos hi0 hi1)
  have hlo : feq p0 5 * feq p1 5 * feq p2 5 ≤ feq p0 e0 * feq p1 e1 * feq p2 e2 := by
    have a := feq_mono hp0 he0
    have b := feq_mono hp1 he1
    have c := feq_mono hp2 he2
    have h1p := (feq_pos hp1 5).le; have h2p := (feq_pos hp2 5).le
    have h0e := (feq_pos hp0 e0).le; have h1e := (feq_pos hp1 e1).le
    exact mul_le_mul (mul_le_mul a b h1p h0e) c h2p (mul_nonneg h0e h1e)
  by_cases hp03 : p0 = 3
  · subst hp03
    have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.1 (by omega)
    by_cases hp15eq : p1 = 5
    · subst hp15eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.1 h12
      by_cases hp2le : p2 ≤ 13
      · have hmem : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
          have := Nat.odd_iff.mp ho2
          by_contra hc
          have : p2 = 9 := by omega
          subst this; exact absurd hp2 (by decide)
        rcases hmem with rfl | rfl | rfl
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 7 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 11 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 13 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
      · have hp217 : 17 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.2.2.1 (by omega)
        have hb : finfq 3 * finfq 5 * finfq p2 ≤ finfq 3 * finfq 5 * finfq 17 := by
          have := finfq_anti (by omega) hp217
          have := (finfq_pos (by omega : 2 ≤ 3)).le
          have := (finfq_pos (by omega : 2 ≤ 5)).le
          gcongr
        have hval : finfq 3 * finfq 5 * finfq 17 < 2 := by norm_num [finfq]
        linarith
    · have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.2.1 (by omega)
      have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.1 (by omega)
      have hb : finfq 3 * finfq p1 * finfq p2 ≤ finfq 3 * finfq 7 * finfq 11 := by
        have := finfq_anti (by omega) hp17
        have := finfq_anti (by omega) hp211
        have := (finfq_pos (by omega : 2 ≤ 3)).le
        have := (finfq_pos hp2.two_le).le
        have := (finfq_pos (by omega : 2 ≤ 7)).le
        gcongr
      have hval : finfq 3 * finfq 7 * finfq 11 < 2 := by norm_num [finfq]
      linarith
  · have hp05 : 5 ≤ p0 := (prime_odd_ge_next hp0 ho0).2.1 hp03
    have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.2.1 (by omega)
    have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.1 (by omega)
    have hb : finfq p0 * finfq p1 * finfq p2 ≤ finfq 5 * finfq 7 * finfq 11 := by
      have := finfq_anti (by omega) hp05
      have := finfq_anti (by omega) hp17
      have := finfq_anti (by omega) hp211
      have := (finfq_pos hp1.two_le).le; have := (finfq_pos hp2.two_le).le
      have := (finfq_pos (by omega : 2 ≤ 5)).le; have := (finfq_pos (by omega : 2 ≤ 7)).le
      gcongr
    have hval : finfq 5 * finfq 7 * finfq 11 < 2 := by norm_num [finfq]
    linarith

private theorem no_T_card_4 {p0 p1 p2 p3 e0 e1 e2 e3 : ℕ}
    (hp0 : p0.Prime) (ho0 : Odd p0) (hp1 : p1.Prime) (ho1 : Odd p1)
    (hp2 : p2.Prime) (ho2 : Odd p2) (hp3 : p3.Prime) (ho3 : Odd p3)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (he0 : e0 = 5 ∨ e0 = 9 ∨ e0 = 11 ∨ 13 ≤ e0)
    (he1 : e1 = 5 ∨ 9 ≤ e1) (he2 : 5 ≤ e2) (he3 : 5 ≤ e3)
    (heq : feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 = 2) : False := by
  have hlt : feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 <
      finfq p0 * finfq p1 * finfq p2 * finfq p3 := by
    have a := feq_lt_finfq hp0 e0
    have b := feq_lt_finfq hp1 e1
    have c := feq_lt_finfq hp2 e2
    have d := feq_lt_finfq hp3 e3
    have h1p := feq_pos hp1 e1; have h2p := feq_pos hp2 e2; have h3p := feq_pos hp3 e3
    have hi0 := finfq_pos hp0.two_le; have hi1 := finfq_pos hp1.two_le; have hi2 := finfq_pos hp2.two_le
    calc feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3
        < finfq p0 * feq p1 e1 * feq p2 e2 * feq p3 e3 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right a h1p) h2p) h3p
      _ < finfq p0 * finfq p1 * feq p2 e2 * feq p3 e3 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left b hi0) h2p) h3p
      _ < finfq p0 * finfq p1 * finfq p2 * feq p3 e3 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left c (mul_pos hi0 hi1)) h3p
      _ < finfq p0 * finfq p1 * finfq p2 * finfq p3 :=
          mul_lt_mul_of_pos_left d (mul_pos (mul_pos hi0 hi1) hi2)
  have hlo3 : feq p0 5 * feq p1 5 * feq p2 5 ≤ feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 := by
    have a := feq_mono hp0 (by rcases he0 with rfl | rfl | rfl | h <;> omega : 5 ≤ e0)
    have b := feq_mono hp1 (by rcases he1 with rfl | h <;> omega : 5 ≤ e1)
    have c := feq_mono hp2 he2
    have hge1 : 1 ≤ feq p3 e3 := feq_ge_one hp3 (by omega)
    have h1p := (feq_pos hp1 5).le; have h2p := (feq_pos hp2 5).le
    have h0e := (feq_pos hp0 e0).le; have h1e := (feq_pos hp1 e1).le; have h2e := (feq_pos hp2 e2).le
    have s1 := mul_le_mul a b h1p h0e
    have s2 := mul_le_mul s1 c h2p (mul_nonneg h0e h1e)
    calc feq p0 5 * feq p1 5 * feq p2 5
        ≤ feq p0 e0 * feq p1 e1 * feq p2 e2 := s2
      _ = feq p0 e0 * feq p1 e1 * feq p2 e2 * 1 := (mul_one _).symm
      _ ≤ feq p0 e0 * feq p1 e1 * feq p2 e2 * feq p3 e3 :=
          mul_le_mul_of_nonneg_left hge1 (mul_nonneg (mul_nonneg h0e h1e) h2e)
  by_cases hp03 : p0 = 3
  · subst hp03
    have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.1 (by omega)
    by_cases hp15eq : p1 = 5
    · subst hp15eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.1 h12
      by_cases hp2le : p2 ≤ 13
      · have hmem : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
          have := Nat.odd_iff.mp ho2
          by_contra hc
          have : p2 = 9 := by omega
          subst this; exact absurd hp2 (by decide)
        rcases hmem with rfl | rfl | rfl
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 7 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 11 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
        · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 13 5 := by
            rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num
          linarith
      · have hp217 : 17 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.2.2.1 (by omega)
        by_cases hp2hi : 31 ≤ p2
        · have hp337 : 37 ≤ p3 := (prime_odd_ge_next hp3 ho3).2.2.2.2.2.2.2.2.2.2.1 (by omega)
          have hb : finfq 3 * finfq 5 * finfq p2 * finfq p3 ≤ finfq 3 * finfq 5 * finfq 31 * finfq 37 := by
            have := finfq_anti (by omega) hp2hi
            have := finfq_anti (by omega) hp337
            have := (finfq_pos (by omega : 2 ≤ 3)).le; have := (finfq_pos (by omega : 2 ≤ 5)).le
            have := (finfq_pos hp3.two_le).le; have := (finfq_pos (by omega : 2 ≤ 31)).le
            gcongr
          have hval : finfq 3 * finfq 5 * finfq 31 * finfq 37 < 2 := by norm_num [finfq]
          linarith
        · by_cases hp3hi : 255 < p3
          · have hp3257 : 257 ≤ p3 := (prime_odd_ge_next hp3 ho3).2.2.2.2.2.2.2.2.2.2.2 hp3hi
            have hb : finfq 3 * finfq 5 * finfq p2 * finfq p3 ≤ finfq 3 * finfq 5 * finfq 17 * finfq 257 := by
              have := finfq_anti (by omega) hp217
              have := finfq_anti (by omega) hp3257
              have := (finfq_pos (by omega : 2 ≤ 3)).le; have := (finfq_pos (by omega : 2 ≤ 5)).le
              have := (finfq_pos hp3.two_le).le; have := (finfq_pos (by omega : 2 ≤ 17)).le
              gcongr
            have hval : finfq 3 * finfq 5 * finfq 17 * finfq 257 < 2 := by norm_num [finfq]
            linarith
          · have hp2m : p2 ∈ ([17, 19, 23, 29] : List ℕ) := by
              have := Nat.odd_iff.mp ho2
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_contra hc
              have : p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
              rcases this with rfl | rfl | rfl <;> exact absurd hp2 (by decide)
            have hp3m : p3 ∈ primes255.filter (fun p3 => p2 < p3) := by
              rw [List.mem_filter]
              exact ⟨mem_primes255 hp3 ho3 (by omega), by simp [h23]⟩
            have hok : elim4 3 5 p2 p3 = true := by
              have h1 := List.all_eq_true.mp famB_ok p2 hp2m
              exact List.all_eq_true.mp h1 p3 hp3m
            exact elim4_sound hp0 hp1 hp2 hp3 he0 he1 he2 he3 hok heq
    · have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.2.1 (by omega)
      by_cases hp17eq : p1 = 7
      · subst hp17eq
        have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.1 h12
        by_cases hp2hi : 17 ≤ p2
        · have hp319 : 19 ≤ p3 := (prime_odd_ge_next hp3 ho3).2.2.2.2.2.2.1 (by omega)
          have hb : finfq 3 * finfq 7 * finfq p2 * finfq p3 ≤ finfq 3 * finfq 7 * finfq 17 * finfq 19 := by
            have := finfq_anti (by omega) hp2hi
            have := finfq_anti (by omega) hp319
            have := (finfq_pos (by omega : 2 ≤ 3)).le; have := (finfq_pos (by omega : 2 ≤ 7)).le
            have := (finfq_pos hp3.two_le).le; have := (finfq_pos (by omega : 2 ≤ 17)).le
            gcongr
          have hval : finfq 3 * finfq 7 * finfq 17 * finfq 19 < 2 := by norm_num [finfq]
          linarith
        · by_cases hp3hi : 29 ≤ p3
          · have hb : finfq 3 * finfq 7 * finfq p2 * finfq p3 ≤ finfq 3 * finfq 7 * finfq 11 * finfq 29 := by
              have := finfq_anti (by omega) hp211
              have := finfq_anti (by omega) hp3hi
              have := (finfq_pos (by omega : 2 ≤ 3)).le; have := (finfq_pos (by omega : 2 ≤ 7)).le
              have := (finfq_pos hp3.two_le).le; have := (finfq_pos (by omega : 2 ≤ 11)).le
              gcongr
            have hval : finfq 3 * finfq 7 * finfq 11 * finfq 29 < 2 := by norm_num [finfq]
            linarith
          · have hp2m : p2 ∈ ([11, 13] : List ℕ) := by
              have := Nat.odd_iff.mp ho2
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_contra hc
              have : p2 = 15 := by omega
              subst this; exact absurd hp2 (by decide)
            have hp3m : p3 ∈ primes255.filter (fun p3 => p2 < p3 && p3 ≤ 28) := by
              rw [List.mem_filter]
              exact ⟨mem_primes255 hp3 ho3 (by omega), by simp [h23, show p3 ≤ 28 by omega]⟩
            have hok : elim4 3 7 p2 p3 = true := by
              have h1 := List.all_eq_true.mp famA_ok p2 hp2m
              exact List.all_eq_true.mp h1 p3 hp3m
            exact elim4_sound hp0 hp1 hp2 hp3 he0 he1 he2 he3 hok heq
      · have hp111 : 11 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.2.2.1 (by omega)
        have hp213 : 13 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.2.1 (by omega)
        have hp317 : 17 ≤ p3 := (prime_odd_ge_next hp3 ho3).2.2.2.2.2.1 (by omega)
        have hb : finfq 3 * finfq p1 * finfq p2 * finfq p3 ≤ finfq 3 * finfq 11 * finfq 13 * finfq 17 := by
          have := finfq_anti (by omega) hp111
          have := finfq_anti (by omega) hp213
          have := finfq_anti (by omega) hp317
          have := (finfq_pos (by omega : 2 ≤ 3)).le
          have := (finfq_pos hp2.two_le).le; have := (finfq_pos hp3.two_le).le
          have := (finfq_pos (by omega : 2 ≤ 11)).le; have := (finfq_pos (by omega : 2 ≤ 13)).le
          gcongr
        have hval : finfq 3 * finfq 11 * finfq 13 * finfq 17 < 2 := by norm_num [finfq]
        linarith
  · have hp05 : 5 ≤ p0 := (prime_odd_ge_next hp0 ho0).2.1 hp03
    have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 ho1).2.2.1 (by omega)
    have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 ho2).2.2.2.1 (by omega)
    have hp313 : 13 ≤ p3 := (prime_odd_ge_next hp3 ho3).2.2.2.2.1 (by omega)
    have hb : finfq p0 * finfq p1 * finfq p2 * finfq p3 ≤ finfq 5 * finfq 7 * finfq 11 * finfq 13 := by
      have := finfq_anti (by omega) hp05
      have := finfq_anti (by omega) hp17
      have := finfq_anti (by omega) hp211
      have := finfq_anti (by omega) hp313
      have := (finfq_pos hp1.two_le).le; have := (finfq_pos hp2.two_le).le; have := (finfq_pos hp3.two_le).le
      have := (finfq_pos (by omega : 2 ≤ 5)).le; have := (finfq_pos (by omega : 2 ≤ 7)).le
      have := (finfq_pos (by omega : 2 ≤ 11)).le
      gcongr
    have hval : finfq 5 * finfq 7 * finfq 11 * finfq 13 < 2 := by norm_num [finfq]
    linarith

private theorem force_three_T {m q j : ℕ} (ho : Odd m) (hq : m.factorization q = 8 * j + 11)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) (hA : A m)
    (hcard : (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card ≤ 6) :
    5 ≤ m.factorization 3 := by
  by_contra hno
  let T := m.primeFactors.filter (fun p => 5 ≤ m.factorization p)
  have hrid := ratio_identity_T hq h1 hA
  have hle : ∏ p ∈ T, feq p (m.factorization p) ≤ ∏ p ∈ T, finfq p := by
    apply Finset.prod_le_prod
    · intro p hp
      exact (feq_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).le
    · intro p hp
      exact (feq_lt_finfq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).le
  have hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    have hpne3 : p ≠ 3 := by
      intro h3; subst h3
      exact hno (Finset.mem_filter.mp hp).2
    exact ⟨hpp, (prime_odd_ge_next hpp hop).2.1 hpne3⟩
  have hlt := prod_finfq_le_six_primes hT hcard
  linarith

/-- Exactly five primes have exponent `≥ 5`, including `3`. -/
def H1 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 5 →
  5 ≤ m.factorization 3 → ¬ A m

/-- Exactly six primes have exponent `≥ 5`, including `3`. -/
def H2 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 6 →
  5 ≤ m.factorization 3 → ¬ A m

/-- At least seven primes have exponent `≥ 5`. -/
def H3 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  7 ≤ (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card → ¬ A m

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1.H3 := by
  intro hH1 hH2 hH3 m q j ho hq h1 hA
  let T := m.primeFactors.filter (fun p => 5 ≤ m.factorization p)
  have hrid : ∏ p ∈ T, feq p (m.factorization p) = 2 := ratio_identity_T hq h1 hA
  have hTprop : ∀ p ∈ T, p.Prime ∧ Odd p ∧ 5 ≤ m.factorization p ∧
      (m.factorization p = 5 ∨ m.factorization p = 9 ∨ m.factorization p = 11 ∨ 13 ≤ m.factorization p) ∧
      (m.factorization p = 5 ∨ 9 ≤ m.factorization p) := by
    intro p hp
    have hpm := (Finset.mem_filter.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have h5 := (Finset.mem_filter.mp hp).2
    refine ⟨hpp, ho.of_dvd_nat hpd, h5, ?_, ?_⟩
    · by_cases hpq : p = q
      · subst hpq; omega
      · have hmod := h1 p hpp hpd hpq; omega
    · by_cases hpq : p = q
      · subst hpq; omega
      · have hmod := h1 p hpp hpd hpq; omega
  by_cases hc7 : 7 ≤ T.card
  · exact hH3 m q j ho hq h1 hc7 hA
  by_cases hc6 : T.card = 6
  · exact hH2 m q j ho hq h1 hc6 (force_three_T ho hq h1 hA hc6.le) hA
  by_cases hc5 : T.card = 5
  · exact hH1 m q j ho hq h1 hc5 (force_three_T ho hq h1 hA (by dsimp [T] at hc5; omega)) hA
  have hle4 : T.card ≤ 4 := by omega
  interval_cases hc : T.card
  · have hTe : T = ∅ := Finset.card_eq_zero.mp hc
    rw [hTe, Finset.prod_empty] at hrid
    norm_num at hrid
  · obtain ⟨p0, hT1⟩ := Finset.card_eq_one.mp hc
    obtain ⟨hp0, ho0, _, _, _⟩ := hTprop p0 (hT1 ▸ Finset.mem_singleton_self p0)
    rw [hT1, Finset.prod_singleton] at hrid
    have hlt := feq_lt_finfq hp0 (m.factorization p0)
    have hle := finfq_anti (by omega : 2 ≤ 3) (prime_odd_ge_next hp0 ho0).1
    have hval : finfq 3 < 2 := by norm_num [finfq]
    linarith
  · obtain ⟨a, b, hab, hT2⟩ := Finset.card_eq_two.mp hc
    obtain ⟨ha, hoa, _, _, _⟩ := hTprop a (hT2 ▸ Finset.mem_insert_self a {b})
    obtain ⟨hb, hob, _, _, _⟩ := hTprop b (hT2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [hT2, Finset.prod_pair hab] at hrid
    have hlt : feq a (m.factorization a) * feq b (m.factorization b) < finfq a * finfq b := by
      have la := feq_lt_finfq ha (m.factorization a)
      have lb := feq_lt_finfq hb (m.factorization b)
      calc feq a (m.factorization a) * feq b (m.factorization b)
          < finfq a * feq b (m.factorization b) := mul_lt_mul_of_pos_right la (feq_pos hb _)
        _ < finfq a * finfq b := mul_lt_mul_of_pos_left lb (finfq_pos ha.two_le)
    have h35 : finfq a * finfq b ≤ finfq 3 * finfq 5 := by
      rcases lt_or_gt_of_ne hab with hlt' | hgt'
      · have ha3 := (prime_odd_ge_next ha hoa).1
        have hb5 := (prime_odd_ge_next hb hob).2.1 (by omega)
        have := finfq_anti (by omega) ha3; have := finfq_anti (by omega) hb5
        have := (finfq_pos hb.two_le).le; have := (finfq_pos (by omega : 2 ≤ 3)).le
        gcongr
      · have hb3 := (prime_odd_ge_next hb hob).1
        have ha5 := (prime_odd_ge_next ha hoa).2.1 (by omega)
        have := finfq_anti (by omega) hb3; have := finfq_anti (by omega) ha5
        have := (finfq_pos ha.two_le).le; have := (finfq_pos (by omega : 2 ≤ 3)).le
        rw [mul_comm (finfq a)]; gcongr
    have hval : finfq 3 * finfq 5 < 2 := by norm_num [finfq]
    linarith
  · let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hc]
    have hLnd : L.Pairwise (· < ·) := sort_pairwise_lt T
    obtain ⟨p0, p1, p2, hLeq⟩ : ∃ p0 p1 p2, L = [p0, p1, p2] := by
      rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · exact ⟨p0, p1, p2, rfl⟩
      · simp [hL] at hLlen
    rw [hLeq] at hLnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hLnd
    obtain ⟨⟨h01, _⟩, h12, _⟩ := hLnd
    obtain ⟨hp0, ho0, he0, _, _⟩ := hTprop p0 ((Finset.mem_sort (· ≤ ·)).mp (by change p0 ∈ L; rw [hLeq]; simp))
    obtain ⟨hp1, ho1, he1, _, _⟩ := hTprop p1 ((Finset.mem_sort (· ≤ ·)).mp (by change p1 ∈ L; rw [hLeq]; simp))
    obtain ⟨hp2, ho2, he2, _, _⟩ := hTprop p2 ((Finset.mem_sort (· ≤ ·)).mp (by change p2 ∈ L; rw [hLeq]; simp))
    have hprod3 : ∏ p ∈ T, feq p (m.factorization p) =
        feq p0 (m.factorization p0) * feq p1 (m.factorization p1) * feq p2 (m.factorization p2) := by
      rw [finset_prod_sort T (fun p => feq p (m.factorization p))]
      change (L.map (fun p => feq p (m.factorization p))).prod = _
      rw [hLeq]; simp [mul_assoc]
    rw [hprod3] at hrid
    exact no_T_card_3 hp0 ho0 hp1 ho1 hp2 ho2 h01 h12 he0 he1 he2 hrid
  · let L := T.sort (· ≤ ·)
    have hLlen : L.length = 4 := by rw [Finset.length_sort, hc]
    have hLnd : L.Pairwise (· < ·) := sort_pairwise_lt T
    obtain ⟨p0, p1, p2, p3, hLeq⟩ : ∃ p0 p1 p2 p3, L = [p0, p1, p2, p3] := by
      rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · exact ⟨p0, p1, p2, p3, rfl⟩
      · simp [hL] at hLlen
    rw [hLeq] at hLnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hLnd
    obtain ⟨⟨h01, _, _⟩, ⟨h12, _⟩, h23, _⟩ := hLnd
    obtain ⟨hp0, ho0, _, he0, _⟩ := hTprop p0 ((Finset.mem_sort (· ≤ ·)).mp (by change p0 ∈ L; rw [hLeq]; simp))
    obtain ⟨hp1, ho1, _, _, he1⟩ := hTprop p1 ((Finset.mem_sort (· ≤ ·)).mp (by change p1 ∈ L; rw [hLeq]; simp))
    obtain ⟨hp2, ho2, he2, _, _⟩ := hTprop p2 ((Finset.mem_sort (· ≤ ·)).mp (by change p2 ∈ L; rw [hLeq]; simp))
    obtain ⟨hp3, ho3, he3, _, _⟩ := hTprop p3 ((Finset.mem_sort (· ≤ ·)).mp (by change p3 ∈ L; rw [hLeq]; simp))
    have hprod4 : ∏ p ∈ T, feq p (m.factorization p) =
        feq p0 (m.factorization p0) * feq p1 (m.factorization p1) *
        feq p2 (m.factorization p2) * feq p3 (m.factorization p3) := by
      rw [finset_prod_sort T (fun p => feq p (m.factorization p))]
      change (L.map (fun p => feq p (m.factorization p))).prod = _
      rw [hLeq]; simp [mul_assoc]
    rw [hprod4] at hrid
    exact no_T_card_4 hp0 ho0 hp1 ho1 hp2 ho2 hp3 ho3 h01 h12 h23 he0 he1 he2 he3 hrid

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1
