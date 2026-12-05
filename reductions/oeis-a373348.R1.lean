import OMAStatements.S_oeis_a373348

-- Reduction oeis-a373348.R1. Credit: @mkieffer1107.
-- The divisor-pattern observation and the near-10^p search were suggested by
-- @smacarth. The following gives integer proofs and an explicit finite window.
namespace OMA.R_oeis_a373348_R1

open OMA.S_oeis_a373348

private theorem prime_card_pow (p a : ℕ) (hp : Nat.Prime p) :
    (p ^ a).divisors.card = a + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem pair_factors {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ha : 1 < a) (hb : 1 < b) (e : a * b = p * q) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have oriented {x y : ℕ} (hy : 1 < y) (he : x * y = p * q) (hx : p ∣ x) :
      x = p ∧ y = q := by
    obtain ⟨v, rfl⟩ := hx
    have hv : v * y = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [Nat.mul_assoc] using he)
    have hd : y ∣ q := hv ▸ Nat.dvd_mul_left y v
    have hyq : y = q := (hq.eq_one_or_self_of_dvd y hd).resolve_left (by omega)
    exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos (hyq ▸ he), hyq⟩
  have hd : p ∣ a * b := e ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl (oriented hb e h)
  · have z := oriented ha (show b * a = p * q by simpa only [Nat.mul_comm b a] using e) h
    exact Or.inr ⟨z.2, z.1⟩

private theorem complementary_one {p c b : ℕ} (hp : Nat.Prime p) (hb : 1 < b)
    (h : b * c = p) : b = p ∧ c = 1 := by
  have hd : b ∣ p := h ▸ dvd_mul_right b c
  have hb' := (hp.eq_one_or_self_of_dvd b hd).resolve_left (by omega)
  refine ⟨hb', Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  simpa only [hb', mul_one] using h

/-- The divisor count and the two forced primes determine all possible witnesses. -/
theorem witness_form {p q m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hm : m ≠ 0) (hdiv : p * q ∣ m) (hcard : m.divisors.card = p * q) :
    m = p ^ (p-1) * q ^ (q-1) ∨ m = p ^ (q-1) * q ^ (p-1) := by
  let a := m.factorization p
  let u := ordCompl[p] m
  let b := u.factorization q
  let v := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p hm
  have hv : 0 < v := Nat.ordCompl_pos q hu.ne'
  have hs : p ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have ht : q ^ b * v = u := Nat.ordProj_mul_ordCompl_eq_self u q
  have pp := (dvd_mul_right p q).trans hdiv
  have qq := (Nat.dvd_mul_left q p).trans hdiv
  have cp : p.Coprime u := Nat.coprime_ordCompl hp hm
  have cq : q.Coprime v := Nat.coprime_ordCompl hq hu.ne'
  have qu : q ∣ u := by
    rw [←hs] at qq
    exact (((Nat.coprime_primes hq hp).mpr (Ne.symm hne)).pow_right a).dvd_of_dvd_mul_left qq
  have ha : 0 < a := hp.factorization_pos_of_dvd hm pp
  have hb : 0 < b := hq.factorization_pos_of_dvd hu.ne' qu
  have hc : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hv.ne'⟩
  have e : (a+1)*((b+1)*v.divisors.card) = p*q := by
    calc
      _ = (p^a).divisors.card * ((q^b).divisors.card * v.divisors.card) := by
        rw [prime_card_pow _ _ hp, prime_card_pow _ _ hq]
      _ = m.divisors.card := by
        rw [← (cq.pow_left b).card_divisors_mul, ht, ← (cp.pow_left a).card_divisors_mul, hs]
      _ = _ := hcard
  have htwo : 1 < (b+1)*v.divisors.card := (show 1 < b+1 by omega).trans_le (Nat.le_mul_of_pos_right _ hc)
  have factors := pair_factors hp hq (by omega) htwo e
  rcases factors with ⟨hap, hbq⟩ | ⟨haq, hbp⟩
  · obtain ⟨hb', hv'⟩ := complementary_one hq (by omega) hbq
    have hv1 := (Nat.divisors_card_eq_one_iff v).mp hv'
    left
    rw [←hs, ←ht, hv1, mul_one, show a = p-1 by omega, show b = q-1 by omega]
  · obtain ⟨hb', hv'⟩ := complementary_one hp (by omega) hbp
    have hv1 := (Nat.divisors_card_eq_one_iff v).mp hv'
    right
    rw [←hs, ←ht, hv1, mul_one, show a = q-1 by omega, show b = p-1 by omega]

/-- In the crossed assignment the witness is strictly below the first k-digit number. -/
theorem crossed_small {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    p^(q-1)*q^(p-1) < 10^(p*q-1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have hip : i+1 ≤ 2^i := Nat.lt_two_pow_self
  have hjp : j+1 ≤ 2^j := Nat.lt_two_pow_self
  simp only [Nat.succ_sub_one]
  calc
    _ ≤ (2^i)^j * (2^j)^i := Nat.mul_le_mul (Nat.pow_le_pow_left hip _) (Nat.pow_le_pow_left hjp _)
    _ = 4^(i*j) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j i, ← mul_pow]; norm_num
    _ ≤ 10^(i*j) := Nat.pow_le_pow_left (by decide) _
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)

/-- Digit window for the only possible divisor pattern of a semiprime term. -/
private def Window (p q : ℕ) : Prop :=
  10^(p*q-1) ≤ p^(p-1)*q^(q-1) ∧ p^(p-1)*q^(q-1) < 10^(p*q)


private def witness (p q : ℕ) : ℕ := p^(p-1)*q^(q-1)

/-- Once the larger prime has reached 10^p, the upper threshold stays crossed. -/
private theorem above_mono {p s : ℕ} (hs : 10^p ≤ s) (initial : 10^(p*s) ≤ witness p s) :
    ∀ q, s ≤ q → 10^(p*q) ≤ witness p q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact initial
  | succ q hq ih =>
    have hpos : 0 < q := (pow_pos (by decide : 0 < 10) p).trans_le (hs.trans hq)
    have hform : witness p q * q = p^(p-1) * q^q := by
      simp only [witness, mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
    calc
      10^(p*(q+1)) = 10^(p*q)*10^p := by rw [Nat.mul_succ, pow_add]
      _ ≤ witness p q * q := Nat.mul_le_mul ih (hs.trans hq)
      _ = p^(p-1) * q^q := hform
      _ ≤ witness p (q+1) := by
        simp only [witness, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ q) q)

/-- For small base primes p a single inequality excludes every q up to 10^p. -/
private theorem below_threshold {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : q ≤ 10^p)
    (hc : p^(p-1) < 10^(p-1)) : witness p q < 10^(p*q-1) := by
  have h1 := Nat.pow_le_pow_left h (q-1)
  have hpos : 0 < (10^p)^(q-1) := by positivity
  have hexp : p-1+p*(q-1) = p*q-1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  calc
    witness p q ≤ p^(p-1)*(10^p)^(q-1) := Nat.mul_le_mul_left _ h1
    _ < 10^(p-1)*(10^p)^(q-1) := Nat.mul_lt_mul_of_pos_right hc hpos
    _ = _ := by rw [← pow_mul, ← pow_add, hexp]

/-- Writing an exponent in base 100 keeps each individual kernel power small. -/
private lemma pow_chunks (x e a b c : ℕ) (he : e = (a*100+b)*100+c) :
    x^e = (((x^a)^100*x^b)^100)*x^c := by
  rw [he, pow_add, pow_mul, pow_add, pow_mul]

private theorem bound_five : 10^(5*100006) ≤ witness 5 100006 := by
  unfold witness
  rw [pow_chunks 10 (5*100006) 50 0 30 (by decide),
    pow_chunks 100006 (100006-1) 10 0 5 (by decide)]
  decide +kernel

private theorem hit_five : Window 5 100003 := by
  unfold Window
  rw [pow_chunks 10 (5*100003-1) 50 0 14 (by decide),
    pow_chunks 100003 (100003-1) 10 0 2 (by decide),
    pow_chunks 10 (5*100003) 50 0 15 (by decide)]
  decide +kernel

private theorem bound_two : 10^(2*104) ≤ witness 2 104 := by decide +kernel

private theorem miss_101 : ¬ Window 2 101 := by
  change ¬ (10^201 ≤ 2*101^100 ∧ 2*101^100 < 10^202)
  decide +kernel

private theorem hit_two : Window 2 103 := by
  change 10^205 ≤ 2*103^102 ∧ 2*103^102 < 10^206
  decide +kernel

theorem window_two {q : ℕ} (hq : Nat.Prime q) : Window 2 q ↔ q = 103 := by
  refine ⟨fun h => ?_, fun e => e ▸ hit_two⟩
  have lo : 100 < q := by
    by_contra! hlo
    exact (below_threshold (p:=2) (by decide) hq.pos hlo (by decide)).not_ge h.1
  have hi : q < 104 := by
    by_contra! hhi
    exact h.2.not_ge (above_mono (by decide) bound_two q hhi)
  interval_cases q <;> first | rfl | exact False.elim (miss_101 h) | norm_num at hq

theorem window_five {q : ℕ} (hq : Nat.Prime q) : Window 5 q ↔ q = 100003 := by
  refine ⟨fun h => ?_, fun e => e ▸ hit_five⟩
  have lo : 100000 < q := by
    by_contra! hlo
    exact (below_threshold (p:=5) (by decide) hq.pos hlo (by decide)).not_ge h.1
  have hi : q < 100006 := by
    by_contra! hhi
    exact h.2.not_ge (above_mono (by decide) bound_five q hhi)
  interval_cases q <;> first | rfl | norm_num at hq

/-- A block of t powers gains a factor of two when the base grows by d and td ≥ q. -/
private lemma block_double {q d t : ℕ} (ht : 0 < t) (hd : q ≤ t*d) :
    2 * q^t ≤ (q+d)^t := by
  have b := pow_add_mul_le_add_pow (a:=q) (b:=d) (Nat.zero_le _) (Nat.zero_le _) t
  have e : q^(t-1)*q = q^t := by rw [← pow_succ, Nat.sub_add_cancel ht]
  have h := Nat.mul_le_mul_left (q^(t-1)) hd
  rw [e] at h
  nlinarith only [b, h]

/-- A gap of two units per block yields one doubling per block. -/
private lemma amplified {r q B : ℕ} (hr : 0 < r) (hq : 2*r+2 ≤ q) (hB : q+2*r ≤ B) :
    2^r * q^(q-1) ≤ B^(q-1) := by
  let t := (q-1)/r
  let s := (q-1)%r
  have hs : s < r := Nat.mod_lt _ hr
  have he : s+r*t = q-1 := Nat.mod_add_div (q-1) r
  have htd : q ≤ t*(2*r) := by rw [show t*(2*r) = 2*(r*t) by ring]; omega
  have ht : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at htd; omega
  have hb := (block_double ht htd).trans (Nat.pow_le_pow_left hB t)
  have qB : q ≤ B := by omega
  rw [←he, pow_add, pow_add]
  calc
    _ = q^s * (2*q^t)^r := by rw [mul_pow, ←pow_mul, Nat.mul_comm r t]; ring
    _ ≤ B^s * (B^t)^r := Nat.mul_le_mul (Nat.pow_le_pow_left qB s) (Nat.pow_le_pow_left hb r)
    _ = _ := by rw [←pow_mul, Nat.mul_comm r t]

private lemma quadratic_le_three_pow {p : ℕ} (hp : 5 ≤ p) : 2*p^2+2 ≤ 3^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ 3]; nlinarith [Nat.mul_le_mul_left p hp]

private lemma small_q {p q : ℕ} (hp : 5 ≤ p) (hpq : p < q) (hq : q < 2*p^2+2) :
    p^(p-1)*q^(q-1) < 10^(p*q-1) := by
  have hq3 := hq.le.trans (quadratic_le_three_pow hp)
  have hp3 := hpq.le.trans hq3
  have ex : p*(q-1) < p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  calc
    _ ≤ (3^p)^(q-1) * (3^p)^(q-1) := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      (Nat.pow_le_pow_left hq3 _)
    _ = 9^(p*(q-1)) := by rw [← pow_mul, ← mul_pow]; norm_num
    _ ≤ 10^(p*(q-1)) := Nat.pow_le_pow_left (by decide) _
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide)).mpr ex

private lemma coefficient_bound {p : ℕ} (hp : 1 ≤ p) : p^(p-1) < 2^(p^2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  simp only [Nat.succ_sub_one]
  calc
    _ ≤ (2^i)^i := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=i)) i
    _ = 2^(i*i) := (pow_mul _ _ _).symm
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by nlinarith)

private lemma coefficient_large {p : ℕ} (hp : 13 ≤ p) : 10^p ≤ p^(p-1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ, Nat.succ_sub_one]
    calc
      _ ≤ p^(p-1) * p := Nat.mul_le_mul ih (by omega)
      _ = p^p := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ p) p

/-- The polynomial-width lower bound also applies to the small primes from five onwards. -/
theorem lower_location {p q : ℕ} (hp : 5 ≤ p) (hpq : p < q) (h : Window p q) :
    10^p < q + 2*p^2 := by
  have hq : 1 ≤ q := by omega
  by_contra! hlow
  by_cases hsmall : q < 2*p^2+2
  · exact (small_q (by omega) hpq hsmall).not_ge h.1
  have gain := amplified (show 0 < p^2 by positivity) (by omega : 2*p^2+2 ≤ q) hlow
  have hcoef := Nat.mul_lt_mul_of_pos_right (coefficient_bound (show 1 ≤ p by omega))
    (pow_pos (show 0 < q by omega) (q-1))
  have bound := hcoef.trans_le gain
  rw [←pow_mul] at bound
  have hexp : p*(q-1) ≤ p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  exact (bound.trans_le (Nat.pow_le_pow_right (by decide) hexp)).not_ge h.1

/-- Every remaining prime q is within 2p² of 10^p, on its lower side. -/
theorem window_location {p q : ℕ} (hp : 13 ≤ p) (hpq : p < q) (h : Window p q) :
    q < 10^p ∧ 10^p < q + 2*p^2 := by
  have hq : 1 ≤ q := by omega
  constructor
  · by_contra! hhigh
    have upper := Nat.mul_le_mul (coefficient_large hp) (Nat.pow_le_pow_left hhigh (q-1))
    have e : 10^p * (10^p)^(q-1) = 10^(p*q) := by
      rw [←pow_succ', Nat.sub_add_cancel hq, ←pow_mul]
    rw [e] at upper
    exact h.2.not_ge upper
  · exact lower_location (by omega) hpq h

private theorem primes_of_shape {k : ℕ} (hk : Squarefree k) (hc : k.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ k = p*q := by
  obtain ⟨p,q,hn,hs⟩ := Finset.card_eq_two.mp hc
  have pp : p.Prime := Nat.prime_of_mem_primeFactors (show p ∈ k.primeFactors by rw [hs]; simp)
  have qq : q.Prime := Nat.prime_of_mem_primeFactors (show q ∈ k.primeFactors by rw [hs]; simp)
  have hprod := Nat.prod_primeFactors_of_squarefree hk
  rw [hs, Finset.prod_insert (by simpa using hn), Finset.prod_singleton] at hprod
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨p,q,pp,qq,h,hprod.symm⟩
  · exact ⟨q,p,qq,pp,h,by rw [←hprod, Nat.mul_comm]⟩

private theorem of_window {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : Window p q) :
    IsTerm (p*q) ∧ (p*q).primeFactors.card = 2 := by
  have co := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  constructor
  · refine ⟨?_, p^(p-1)*q^(q-1), Finset.mem_Ico.mpr h, ?_, ?_⟩
    · exact (Nat.squarefree_mul co).mpr ⟨Irreducible.squarefree hp, Irreducible.squarefree hq⟩
    · exact Nat.mul_dvd_mul (dvd_pow_self p (by omega : p - 1 ≠ 0)) (dvd_pow_self q (by omega : q - 1 ≠ 0))
    · rw [(Nat.coprime_pow_primes _ _ hp hq hpq.ne).card_divisors_mul,
        ← ArithmeticFunction.sigma_zero_apply (p^(p-1)), ← ArithmeticFunction.sigma_zero_apply (q^(q-1)),
        ArithmeticFunction.sigma_zero_apply_prime_pow hp, ArithmeticFunction.sigma_zero_apply_prime_pow hq,
        Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ q)]
  · rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp [hpq.ne]

private lemma gain {x d s r : ℕ} (_hr : 0 < r) (ht : 0 < s/r) (hd : x ≤ (s/r)*d) :
    2^r * x^s ≤ (x+d)^s := by
  let t := s/r
  let b := s%r
  have he : b+r*t = s := Nat.mod_add_div s r
  have hh := block_double ht hd
  calc
    _ = x^b * (2*x^t)^r := by
      conv_lhs => rw [←he, pow_add]
      rw [mul_pow, ←pow_mul, Nat.mul_comm r t]; ring
    _ ≤ (x+d)^b * ((x+d)^t)^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) b)
      (Nat.pow_le_pow_left hh r)
    _ = _ := by rw [←pow_mul, ←pow_add, Nat.mul_comm t r, he]

/-- Between consecutive possible suffixes, the witness grows by at least 10^p once 2q ≥ 10^p. -/
private lemma grow {p q : ℕ} (hq : 0 < q) (h : 10^p ≤ 2*q) :
    witness p q * 10^p ≤ witness p (q+1) := by
  have hb := block_double (q:=q) (d:=1) (t:=q) hq (by simp)
  have h1 := Nat.mul_le_mul_left (q^(q-1)) h
  have hs : q^(q-1)*q = q^q := by rw [←pow_succ, Nat.sub_add_cancel hq]
  have hh : q^(q-1) * 10^p ≤ (q+1)^q := by
    refine h1.trans (le_trans (le_of_eq ?_) hb)
    rw [show q^(q-1)*(2*q)=2*(q^(q-1)*q) by ring, hs]
  simpa [witness, Nat.mul_assoc] using (Nat.mul_le_mul_left (p^(p-1)) hh)

private theorem propagate {p s e : ℕ} (hs : 0 < s) (hm : 10^p ≤ 2*s)
    (he : e ≤ p*s) (h : 10^(p*s-e) ≤ witness p s) :
    ∀ q, s ≤ q → 10^(p*q-e) ≤ witness p q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact h
  | succ q hq ih =>
    have hn : e ≤ p*q := he.trans (Nat.mul_le_mul_left p hq)
    calc
      _ = 10^(p*q-e) * 10^p := by rw [←pow_add, Nat.mul_succ]; congr 1; omega
      _ ≤ witness p q * 10^p := Nat.mul_le_mul_right _ ih
      _ ≤ _ := grow (hs.trans_le hq) (hm.trans (Nat.mul_le_mul_left 2 hq))

private theorem upper_from_gain {p q d r : ℕ} (hq : q = 10^p+d) (hr : 0 < r)
    (ht : 0 < (q-1)/r) (hd : 10^p ≤ (q-1)/r*d) (hc : 10^p ≤ p^(p-1)*2^r) :
    10^(p*q) ≤ witness p q := by
  have hqpos : 0 < q := by rw [hq]; positivity
  have h := gain (x:=10^p) (s:=q-1) (d:=d) hr ht hd
  have he : (10^p)*(10^p)^(q-1) = 10^(p*q) := by rw [←pow_succ', Nat.sub_add_cancel hqpos, ←pow_mul]
  calc
    _ = (10^p)*(10^p)^(q-1) := he.symm
    _ ≤ p^(p-1)*2^r*(10^p)^(q-1) := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by rw [←hq] at h; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h

private theorem lower_from_gain {p q d r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : q+d = 10^p) (hr : 0 < r) (ht : 0 < (q-1)/r) (hd : q ≤ (q-1)/r*d)
    (hc : p^(p-1) < 10^(p-1)*2^r) : witness p q < 10^(p*q-1) := by
  have h := gain (s:=q-1) hr ht hd
  rw [he] at h
  have e : p-1+p*(q-1) = p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  calc
    _ < (10^(p-1)*2^r)*q^(q-1) := Nat.mul_lt_mul_of_pos_right hc (pow_pos hq _)
    _ ≤ 10^(p-1)*(10^p)^(q-1) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = _ := by rw [←pow_mul, ←pow_add, e]

private theorem upper_seven : 10^(7*10000008) ≤ witness 7 10000008 :=
  upper_from_gain (d:=8) (r:=7) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem upper_eleven : 10^(11*100000000003) ≤ witness 11 100000000003 :=
  upper_from_gain (d:=3) (r:=2) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem lower_eleven : witness 11 99999999997 < 10^(11*99999999997-1) :=
  lower_from_gain (d:=3) (r:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The first three terms of the binomial expansion, with denominators cleared. -/
private lemma first_three (x n : ℕ) :
    2*x^(n+2) + 2*(n+2)*x^(n+1) + (n+2)*(n+1)*x^n ≤ 2*(x+1)^(n+2) := by
  induction n with
  | zero => simp; ring_nf; omega
  | succ n ih =>
    calc
      _ ≤ (2*x^(n+2) + 2*(n+2)*x^(n+1) + (n+2)*(n+1)*x^n)*(x+1) := by
        simp only [pow_succ]
        ring_nf
        omega
      _ ≤ _ := by
        rw [show 2*(x+1)^(n+1+2) = (2*(x+1)^(n+2))*(x+1) by rw [show n+1+2=n+2+1 by omega, pow_succ]; ring]
        exact Nat.mul_le_mul_right _ ih

/-- For q at least nine tenths of 10^p the normalized witness grows by at least 11/5. -/
private lemma fast_growth {p q : ℕ} (hq : 10 ≤ q) (near : 9*10^p ≤ 10*q) :
    11*(witness p q*10^p) ≤ 5*witness p (q+1) := by
  obtain ⟨n,eq⟩ : ∃ n : ℕ, q=n+2 := ⟨q-2,by omega⟩
  have h := first_three q n
  have h1 : 22*10^p ≤ 5*(5*q-1) := by omega
  have he : n+1=q-1 := by omega
  have hn : 1 ≤ q := by omega
  have heq : n+2=q := by omega
  have e : (n+2)*(n+1)*q^n = (q-1)*q^(q-1) := by
    rw [← he, pow_succ, heq]; ring
  rw [e,he,heq,show q^q = q^(q-1)*q by rw [←pow_succ, Nat.sub_add_cancel hn]] at h
  have scale := Nat.mul_le_mul_right (q^(q-1)) h1
  have poly : (5*q-1)*q^(q-1) = 2*(q^(q-1)*q) + 2*q*q^(q-1) + (q-1)*q^(q-1) := by
    have e' : 5*q-1 = 2*q+2*q+(q-1) := by omega
    rw [e']; ring
  have hh : 22*10^p*q^(q-1) ≤ 10*(q+1)^q := by nlinarith only [h, scale, poly]
  have hh' : 11*(q^(q-1)*10^p) ≤ 5*(q+1)^q := by nlinarith only [hh]
  simpa only [witness, Nat.add_sub_cancel, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
    (Nat.mul_le_mul_left (p^(p-1)) hh')

private lemma width_near {p q r : ℕ} (hp : 1 ≤ p) (hq : 10 ≤ q)
    (near : 9*10^p ≤ 10*q) (spacing : q+3 ≤ r) (low : Window p q) (high : Window p r) : False := by
  let B := 10^p
  have hmono (s : ℕ) (hs : q ≤ s) : 11*(witness p s*B) ≤ 5*witness p (s+1) :=
    fast_growth (by omega) (near.trans (Nat.mul_le_mul_left 10 hs))
  have h0 := hmono q (le_refl q)
  have h1 := hmono (q+1) (by omega)
  have h2 := hmono (q+2) (by omega)
  have d2 := Nat.mul_le_mul_right (B*B) h0
  have d3 := Nat.mul_le_mul_right B h1
  have three : 1331*witness p q*(B^3) ≤ 125*witness p (q+3) := by
    nlinarith only [d2,d3,h2]
  have heq : 10^(p*(q+3)) = 10*10^(p*q-1)*B^3 := by
    have e : 10*10^(p*q-1) = 10^(p*q) := by
      rw [←pow_succ', Nat.sub_add_cancel (Nat.mul_pos hp (by omega))]
    dsimp [B]; rw [e, Nat.mul_add, pow_add, pow_mul 10 p 3]
  have positive : 0 < 10^(p*q-1)*B^3 := by dsimp [B]; positivity
  have step : 10^(p*(q+3)) ≤ witness p (q+3) := by
    have hm := Nat.mul_le_mul_right (B^3) (show 10^(p*q-1) ≤ witness p q from low.1)
    nlinarith only [hm,three,positive,heq]
  have propagate' : ∀ s, q+3 ≤ s → 10^(p*s) ≤ witness p s := by
    intro s hs
    induction s,hs using Nat.le_induction with
    | base => exact step
    | succ s hs ih =>
      have hh := hmono s (by omega)
      have hmul := Nat.mul_le_mul_right B ih
      rw [Nat.mul_succ, pow_add]
      change 10^(p*s)*B ≤ _
      omega
  exact high.2.not_ge (propagate' r spacing)

private lemma margin {p : ℕ} (hp : 5 ≤ p) : 20*p^2 ≤ 10^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ 10]; nlinarith [Nat.mul_le_mul_left p hp]

/-- At most three consecutive integers can have the required digit length at a fixed p. -/
theorem at_most_three {p q r : ℕ} (hp : 13 ≤ p) (hpq : p < q)
    (hq : Window p q) (hr : Window p r) : r ≤ q+2 := by
  by_contra! h
  have loc := lower_location (by omega) hpq hq
  have bound := margin (p:=p) (by omega)
  exact width_near (by omega) (by omega) (by omega) (by omega) hq hr

/-- For two distinct primes the decimal test for a single explicit integer is exact. -/
theorem term_iff_window {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsTerm (p*q) ↔ Window p q := by
  constructor
  · rintro ⟨_,m,hm,hdv,hc⟩
    have h := Finset.mem_Ico.mp hm
    have hm0 : m ≠ 0 := ((pow_pos (by decide : 0 < 10) _).trans_le h.1).ne'
    rcases witness_form hp hq hpq.ne hm0 hdv hc with e | e
    · rw [e] at h
      exact h
    · rw [e] at h
      exact False.elim ((crossed_small hp.one_lt hq.one_lt).not_ge h.1)
  · exact fun h => (of_window hp hq hpq h).1

private theorem bound_three : 10^(3*1006) ≤ witness 3 1006 := by
  unfold witness
  rw [pow_chunks 10 (3*1006) 0 30 18 (by decide),
    pow_chunks 1006 (1006-1) 0 10 5 (by decide)]
  decide +kernel

private theorem no_three {q : ℕ} (hq : q.Prime) (h : Window 3 q) : False := by
  have lo : 1000 < q := by
    by_contra! hlow
    exact (below_threshold (p:=3) (by decide) hq.pos hlow (by decide)).not_ge h.1
  have hi : q < 1006 := by
    by_contra! hhigh
    exact h.2.not_ge (above_mono (by decide) bound_three q hhigh)
  interval_cases q <;> norm_num at hq

private theorem no_seven {q : ℕ} (hq : q.Prime) (h : Window 7 q) : False := by
  have lo : 10000000 < q := by
    by_contra! hlow
    exact (below_threshold (p:=7) (by decide) hq.pos hlow (by decide)).not_ge h.1
  have hi : q < 10000008 := by
    by_contra! hhigh
    exact h.2.not_ge (above_mono (by decide) upper_seven q hhigh)
  interval_cases q <;> norm_num at hq

private theorem no_eleven {q : ℕ} (hq : q.Prime) (hpq : 11 < q) (h : Window 11 q) : False := by
  have loc := lower_location (by decide : 5 ≤ 11) hpq h
  norm_num at loc
  have lo : 99999999997 < q := by
    by_contra! hlow
    have hg := propagate (p:=11) (e:=1) hq.pos (by norm_num; omega)
      (by omega) h.1 99999999997 hlow
    exact lower_eleven.not_ge hg
  have hi : q < 100000000003 := by
    by_contra! hhigh
    exact h.2.not_ge (above_mono (by decide) upper_eleven q hhigh)
  interval_cases q <;> norm_num at hq

private theorem small_prime_list {p : ℕ} (hp : p.Prime) (hlt : p < 13) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> first | decide | norm_num at hp

/-- The first odd integer above p with the required digit length, or zero if there is none.
Its definition uses only the digit inequality and contains no primality test. -/
private noncomputable def firstOddCandidate (p : ℕ) : ℕ :=
  sInf {q : ℕ | p < q ∧ Odd q ∧ Window p q}

/-- Every possible larger prime is one of at most two odd candidates. -/
theorem odd_candidates {p q : ℕ} (hp : 13 ≤ p) (hpq : p < q) (hq : Odd q) (h : Window p q) :
    p < firstOddCandidate p ∧ (q = firstOddCandidate p ∨ q = firstOddCandidate p+2) := by
  let S : Set ℕ := {r | p < r ∧ Odd r ∧ Window p r}
  have hm : q ∈ S := ⟨hpq,hq,h⟩
  have hf : p < firstOddCandidate p ∧ Odd (firstOddCandidate p) ∧ Window p (firstOddCandidate p) :=
    Nat.sInf_mem (s:=S) ⟨q,hm⟩
  have hlo : firstOddCandidate p ≤ q := Nat.sInf_le hm
  have hi := at_most_three hp hf.1 hf.2.2 h
  refine ⟨hf.1, ?_⟩
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := hf.2.1
  omega

/-- Exclude the first odd candidate by an ordinary primality test. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 13 ≤ p →
  let f := sInf {q : ℕ | p < q ∧ Odd q ∧
    10^(p*q-1) ≤ p^(p-1)*q^(q-1) ∧ p^(p-1)*q^(q-1) < 10^(p*q)}
  ¬ f.Prime

/-- Exclude its only possible odd neighbor when the neighbor also has the right digit length. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 13 ≤ p →
  let f := sInf {q : ℕ | p < q ∧ Odd q ∧
    10^(p*q-1) ≤ p^(p-1)*q^(q-1) ∧ p^(p-1)*q^(q-1) < 10^(p*q)}
  let q := f+2
  p < f → 10^(p*q-1) ≤ p^(p-1)*q^(q-1) ∧ p^(p-1)*q^(q-1) < 10^(p*q) → ¬ q.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373348.main := by
  intro first_candidate second_candidate k
  constructor
  · rintro ⟨ht, hc⟩
    obtain ⟨p,q,hp,hq,hpq,rfl⟩ := primes_of_shape ht.1 hc
    have h := (term_iff_window hp hq hpq).mp ht
    by_cases hsmall : p < 13
    · rcases small_prime_list hp hsmall with rfl | rfl | rfl | rfl | rfl
      · left; rw [(window_two hq).mp h]
      · exact False.elim (no_three hq h)
      · right; rw [(window_five hq).mp h]
      · exact False.elim (no_seven hq h)
      · exact False.elim (no_eleven hq hpq h)
    · have hp13 : 13 ≤ p := by omega
      have hodd := hq.odd_of_ne_two (by omega)
      obtain ⟨hfirst,hcases⟩ := odd_candidates hp13 hpq hodd h
      rcases hcases with e | e
      · rw [e] at hq
        exact False.elim ((first_candidate p hp hp13) hq)
      · rw [e] at h hq
        exact False.elim ((second_candidate p hp hp13 hfirst h) hq)
  · rintro (rfl | rfl)
    · exact of_window (by norm_num) (by norm_num) (by decide) hit_two
    · exact of_window (by norm_num) (by norm_num) (by decide) hit_five

end OMA.R_oeis_a373348_R1
