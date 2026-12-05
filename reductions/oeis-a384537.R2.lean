import OMAStatements.S_oeis_a384537

/-!
# A reduction of the Davis-base uniqueness conjecture

Credit: @YizhiJiao.
Let p < q be primes. For p*q², the place-value equation forces q to have exactly
two digits. Three digits would give q = b²+t with q dividing p*t²+2, an integer
strictly between zero and q. For p*q^e with e ≥ 3, both q and e occupy one digit,
so the value is strictly increasing in the base.

For p^e*q, reduction modulo q identifies any base below q once the exponent
occupies one digit. The digit bounds handle the exceptional small exponents.
Any two distinct bases would have to straddle q and satisfy q < p^(e-1).
-/

-- Uses note #593001

namespace OMA.R_oeis_a384537_R2

open OMA.S_oeis_a384537

private theorem read_left {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 2 ≤ e) (h : IsDavisIn (p ^ e * q) b) :
    (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q = p ^ e * q := by
  have hprimes : (p ^ e * q).primeFactors = insert p {q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_pow _ (by omega), hp.primeFactors, hq.primeFactors]
    simp
  have hsort : (insert p {q} : Finset ℕ).sort (· ≤ ·) = [p, q] := by
    rw [Finset.sort_insert]
    · simp
    · simpa using hpq.le
    · simpa using hpq.ne
  simpa [factorTokens, hprimes, hsort, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    hq.ne_zero, hp.factorization_pow, hq.factorization, Finsupp.single_apply, hpq.ne,
    Ne.symm hpq.ne, show 1 < e by omega, concatenate] using h.2.2.2

/-- The two binary digits of the exponent force q = 2p+1 and then leave no solution. -/
private theorem not_binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsDavisIn (p ^ 2 * q) 2) : False := by
  let B := 2 ^ (Nat.digits 2 q).length
  have he : (4 * p + 2) * B + q = p ^ 2 * q := by
    simpa [B, show (Nat.digits 2 2).length = 2 by decide, Nat.mul_comm p 4] using
      read_left hp hq hpq (by decide : 2 ≤ 2) h
  have h2q : 2 < q := lt_of_le_of_lt hp.two_le hpq
  have hnot2 : ¬q ∣ 2 := fun hd => (not_le_of_gt h2q) (Nat.le_of_dvd (by decide) hd)
  have hd : q ∣ (4 * p + 2) * B := by
    apply (Nat.dvd_add_iff_left (dvd_refl q)).mpr
    rw [he]
    exact dvd_mul_left _ _
  have hd' : q ∣ 2 * (2 * p + 1) := by
    have hh := (hq.dvd_mul.mp hd).resolve_right (fun hb => hnot2 (hq.dvd_of_dvd_pow hb))
    convert! hh using 1
    ring
  have hqdiv := (hq.dvd_mul.mp hd').resolve_left hnot2
  have hqeq : q = 2 * p + 1 := by
    obtain ⟨s, hs⟩ := hqdiv
    rcases s with _ | _ | s
    · simp at hs
    · simpa using hs.symm
    · have impossible : 2 * p + 1 < 2 * p + 1 := calc
        2 * p + 1 < q * 2 := by omega
        _ ≤ q * (s + 2) := Nat.mul_le_mul_left q (by omega)
        _ = 2 * p + 1 := hs.symm
      exact (lt_irrefl _ impossible).elim
  have hsq : p ^ 2 = 2 * B + 1 := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    calc
      p ^ 2 * q = (4 * p + 2) * B + q := he.symm
      _ = (2 * B + 1) * q := by rw [hqeq]; ring
  have hB : B ≤ 2 * q := Nat.base_pow_length_digits_le 2 q (by decide) hq.ne_zero
  have hp8 : p ≤ 8 := by
    by_contra! h9
    have hh := Nat.mul_le_mul_left p (show 9 ≤ p by omega)
    nlinarith
  change p ^ 2 = 2 * 2 ^ (Nat.digits 2 q).length + 1 at hsq
  rw [hqeq] at hsq
  interval_cases p <;> revert hsq <;> decide

private theorem tokens_right {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 2 ≤ e) : factorTokens (p * q ^ e) = [p, q, e] := by
  have hne := hpq.ne
  have hprimes : (p * q ^ e).primeFactors = insert p {q} := by
    rw [Nat.primeFactors_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow _ (by omega), hp.primeFactors, hq.primeFactors]
    simp
  have hsort : (insert p {q} : Finset ℕ).sort (· ≤ ·) = [p, q] := by
    rw [Finset.sort_insert]
    · simp
    · simpa using hpq.le
    · simpa using hne
  simp [factorTokens, hprimes, hsort, Nat.factorization_mul hp.ne_zero
    (pow_ne_zero _ hq.ne_zero), hp.factorization, hq.factorization_pow,
    Finsupp.single_apply, hne, Ne.symm hne, show 1 < e by omega]

private theorem read_right {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 2 ≤ e) (h : IsDavisIn (p * q ^ e) b) :
    (p * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b e).length + e = p * q ^ e := by
  simpa [tokens_right hp hq hpq he, concatenate] using h.2.2.2

private theorem right_not_binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsDavisIn (p * q ^ 2) 2) : False := by
  let B := 2 ^ (Nat.digits 2 q).length
  have he : (p * B + q) * 4 + 2 = p * q ^ 2 := by
    simpa [B, show (Nat.digits 2 2).length = 2 by decide] using
      read_right hp hq hpq (e := 2) (by decide) h
  have hdiv : 2 ∣ p * q ^ 2 := by rw [← he]; omega
  have h2q : 2 < q := lt_of_le_of_lt hp.two_le hpq
  have hqnot : ¬2 ∣ q := fun hd => h2q.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd)
  have hpdiv := (Nat.prime_two.dvd_mul.mp hdiv).resolve_right fun hi =>
    hqnot (Nat.prime_two.dvd_of_dvd_pow hi)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hpdiv
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  rw [← hp2, hk] at he
  have : 4 * k ^ 2 = 4 * B + 2 := by nlinarith
  omega

/-- For p < q with q squared, q always has exactly two digits in a Davis base. -/
private theorem right_square_formula {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : IsDavisIn (p * q ^ 2) b) :
    p * b ^ 3 + q * b + 2 = p * q ^ 2 := by
  have h2b : 2 < b := by
    have hmin := h.1
    have hne : b ≠ 2 := fun he => right_not_binary hp hq hpq (he ▸ h)
    omega
  have hp2 := hp.two_le
  have hq2 := lt_of_le_of_lt hp2 hpq
  have he := read_right hp hq hpq (e := 2) (by decide) h
  rw [Nat.digits_of_lt b 2 (by decide) h2b] at he
  simp only [List.length_cons, List.length_nil, zero_add, pow_one] at he
  have hbq : b ≤ q := by
    by_contra! hqb
    rw [Nat.digits_of_lt b q hq.ne_zero hqb] at he
    simp only [List.length_cons, List.length_nil, zero_add, pow_one] at he
    have hh := Nat.mul_le_mul_left p (Nat.mul_self_le_mul_self hqb.le)
    nlinarith
  have hR := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
  have hupper : p * q ^ 2 ≤ p * b ^ 2 * q + q * b + 2 := by
    have hh := Nat.mul_le_mul_left (p * b) hR
    nlinarith
  have hq3 : q < b ^ 3 := by
    by_contra! hn
    have hc : b ^ 2 + b + 2 ≤ q := by
      have h1 := Nat.mul_le_mul_left (b^2) (show 3 ≤ b by omega)
      have h2 := Nat.mul_le_mul_left b (show 3 ≤ b by omega)
      nlinarith
    have hx := Nat.mul_le_mul_left (p*q) hc
    have hy := Nat.mul_le_mul_left (q*b) hp.one_le
    have hz := Nat.mul_le_mul_left q hp.one_le
    nlinarith
  have hqB : q < b ^ 2 := by
    by_contra! hlarge
    have hl : (Nat.digits b q).length = 3 := by
      have hu := (Nat.digits_length_le_iff (by omega : 1 < b) q).mpr hq3
      have hlow := (Nat.lt_digits_length_iff (k := 2) (by omega : 1 < b) q).mpr hlarge
      omega
    rw [hl] at he
    let t := q - b ^ 2
    have ht : q = b ^ 2 + t := by dsimp [t]; omega
    have hprod : p * t * (q + b ^ 2) = b * q + 2 := by
      rw [ht] at he ⊢
      nlinarith
    have hpt : p * t ≤ b := by
      by_contra! hn
      have hbad := Nat.mul_le_mul (show b+1 ≤ p*t by omega)
        (show q ≤ q+b^2 by omega)
      nlinarith
    have htb : t < b := by
      have hh := Nat.mul_le_mul_right t hp2
      omega
    have hsmall : p * t ^ 2 + 2 < q := by
      have hh := Nat.mul_le_mul_right t hpt
      have hi := Nat.mul_le_mul_left b (show t+1 ≤ b by omega)
      nlinarith
    have heq : b*q + (p*t^2+2) = (2*p*t)*q := by
      rw [ht] at hprod ⊢
      nlinarith
    have hd : q ∣ p*t^2+2 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_left q b)).mpr
      rw [heq]
      exact dvd_mul_left _ _
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (by omega) hd)
  have hl : (Nat.digits b q).length = 2 := by
    have hu := (Nat.digits_length_le_iff (by omega : 1 < b) q).mpr hqB
    have hlow := (Nat.lt_digits_length_iff (k := 1) (by omega : 1 < b) q).mpr
      (by simpa using hbq)
    omega
  rw [hl] at he
  nlinarith

theorem larger_prime_square_unique {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : IsDavisIn (p * q ^ 2) b) (hc : IsDavisIn (p * q ^ 2) c) : b = c := by
  have h1 := right_square_formula hp hq hpq hb
  have h2 := right_square_formula hp hq hpq hc
  have hmono : StrictMono (fun x : ℕ => p * x ^ 3 + q * x + 2) := by
    intro x y hxy
    change p * x ^ 3 + q * x + 2 < p * y ^ 3 + q * y + 2
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hxy.le 3)
    have := Nat.mul_lt_mul_of_pos_left hxy hq.pos
    omega
  exact hmono.injective (h1.trans h2.symm)


private theorem seven_growth (k : ℕ) : (k+3)^3+(k+3)^2+(k+3) < 7^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, pow_succ 7 (k+2)]
    nlinarith only [ih, Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]

/-- An exponent at least three cannot occupy multiple digits in a Davis base
of a number of the form p * q^e with p < q prime. -/
private theorem exponent_lt_base {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (h : IsDavisIn (p * q ^ e) b) : e < b := by
  by_contra! hbe
  have hb := h.1
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have hr := read_right hp hq hpq (by omega : 2 ≤ e) h
  have hQ := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
  have hE := Nat.base_pow_length_digits_le b e (by omega) (by omega)
  have h1 : p * b ^ (Nat.digits b q).length + q ≤ p * (e * q) + q := by
    have hh := Nat.mul_le_mul_left p (hQ.trans (Nat.mul_le_mul_right q hbe))
    omega
  have h2 := Nat.mul_le_mul h1 (hE.trans (Nat.mul_le_mul_right e hbe))
  have hup : q ^ (e-1) ≤ e^3+e^2+e := by
    apply Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hp.pos hq.pos)
    have heq : p*q * q^(e-1) = p*q^e := by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      ring
    rw [heq]
    have h3 := Nat.mul_le_mul_left (q*e^2) hp.one_le
    have pq : 1 ≤ p*q := Nat.mul_pos hp.pos hq.pos
    have h4 := Nat.mul_le_mul_right e pq
    nlinarith
  have largeE (k : ℕ) : (k+7)^3+(k+7)^2+(k+7) < 3^(k+6) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+6 = (k+6)+1 by omega, pow_succ 3 (k+6)]
      nlinarith [Nat.zero_le (k^3)]
  have he6 : e ≤ 6 := by
    by_contra! hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 7 ≤ e by omega)
    have hbig := largeE k
    have hpow := Nat.pow_le_pow_left hq3 (e-1)
    rw [show k+7=e by omega, show k+6=e-1 by omega] at hbig
    omega
  have hq6 : q ≤ 6 := by
    by_contra! hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
    have hbig := seven_growth k
    have hpow := Nat.pow_le_pow_left (show 7 ≤ q by omega) (e-1)
    rw [show k+3=e by omega, show k+2=e-1 by omega] at hbig
    omega
  have finiteCheck : ∀ (p q e b : Fin 7),
      p.val.Prime → q.val.Prime → p.val < q.val → 3 ≤ e.val → 2 ≤ b.val → b.val ≤ e.val →
      (p.val * b.val ^ (Nat.digits b.val q.val).length + q.val) *
        b.val ^ (Nat.digits b.val e.val).length + e.val ≠ p.val * q.val ^ e.val := by
    decide
  exact finiteCheck ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩ hp hq hpq he hb hbe hr

private theorem larger_power_formula {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (h : IsDavisIn (p * q ^ e) b) :
    p * b ^ 2 + q * b + e = p * q ^ e := by
  have heb := exponent_lt_base hp hq hpq he h
  have hR := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
  have hr := read_right hp hq hpq (by omega : 2 ≤ e) h
  rw [Nat.digits_of_lt b e (by omega) heb] at hr
  simp only [List.length_cons, List.length_nil, zero_add, pow_one] at hr
  have hqb : q < b := by
    by_contra! hbq
    rcases lt_or_eq_of_le hbq with hlt | hbase
    · have hx := Nat.mul_le_mul_left (p*b) hR
      have hs := Nat.mul_le_mul_left (p*q) (Nat.mul_self_le_mul_self (show b+1 ≤ q by omega))
      have ht := Nat.mul_le_mul_left (q*b) hp.one_le
      have hu := Nat.mul_le_mul_left q hp.one_le
      have hz := Nat.mul_le_mul_left p (Nat.pow_le_pow_right hq.pos he)
      nlinarith
    · subst b
      have hd : q ∣ e := by
        apply (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr
        rw [hr]
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega : e ≠ 0)) p
      exact (not_le_of_gt heb) (Nat.le_of_dvd (by omega) hd)
  rw [Nat.digits_of_lt b q hq.ne_zero hqb] at hr
  simp only [List.length_cons, List.length_nil, zero_add, pow_one] at hr
  nlinarith

/-- The base is unique whenever the smaller of two primes has exponent one. -/
theorem larger_prime_power_unique {p q e b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 2 ≤ e)
    (hb : IsDavisIn (p * q ^ e) b) (hc : IsDavisIn (p * q ^ e) c) : b = c := by
  rcases eq_or_lt_of_le he with hh | hh
  · subst e
    exact larger_prime_square_unique hp hq hpq hb hc
  have h1 := larger_power_formula hp hq hpq hh hb
  have h2 := larger_power_formula hp hq hpq hh hc
  have hm : StrictMono (fun x : ℕ => p*x^2+q*x+e) := by
    intro x y hxy
    change p*x^2+q*x+e < p*y^2+q*y+e
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hxy.le 2)
    have := Nat.mul_lt_mul_of_pos_left hxy hq.pos
    omega
  exact hm.injective (h1.trans h2.symm)



/-- For a simple terminal prime, the preceding exponent cannot span multiple digits. -/
private theorem left_exponent_lt {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 2 ≤ e) (h : IsDavisIn (p ^ e * q) b) : e < b := by
  rcases eq_or_lt_of_le he with hh | he
  · subst e
    have hmin := h.1
    have hne : b ≠ 2 := fun heq => not_binary hp hq hpq (heq ▸ h)
    omega
  by_contra! hbe
  have hb := h.1
  have hr := read_left hp hq hpq (by omega : 2 ≤ e) h
  have hE := Nat.base_pow_length_digits_le b e hb (by omega)
  have hQ := Nat.base_pow_length_digits_le b q hb hq.ne_zero
  have h1 := Nat.mul_le_mul_left p (hE.trans (Nat.mul_le_mul_right e hbe))
  have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 e) (hQ.trans (Nat.mul_le_mul_right q hbe))
  have hpow : p*p^(e-1) = p^e := by rw [← pow_succ']; congr 1; omega
  have hup : p^(e-1) ≤ e^3+e^2+e := by
    apply Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hp.pos hq.pos)
    have hx : p*q*p^(e-1) = p^e*q := by rw [← hpow]; ring
    rw [hx]
    have h3 := Nat.mul_le_mul_left (e^2*q) hp.one_le
    have h4 : q ≤ p*q*e :=
      (show q ≤ p*q by simpa using Nat.mul_le_mul_right q hp.one_le).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith only [hr, h2, h3, h4]
  have he11 : e ≤ 11 := by
    by_contra! hh
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
    have grow (t : ℕ) : (t+12)^3+(t+12)^2+(t+12) < 2^(t+11) := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show t+1+11=(t+11)+1 by omega, pow_succ 2 (t+11)]
        nlinarith only [ih, Nat.zero_le (t^3), Nat.zero_le (t^2), Nat.zero_le t]
    have hbig := grow k
    rw [show k+12=e by omega, show k+11=e-1 by omega] at hbig
    have := Nat.pow_le_pow_left hp.two_le (e-1)
    omega
  have hp6 : p ≤ 6 := by
    by_contra! hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
    have hg := seven_growth k
    rw [show k+3=e by omega, show k+2=e-1 by omega] at hg
    have := Nat.pow_le_pow_left (show 7 ≤ p by omega) (e-1)
    omega
  let A := p*b^(Nat.digits b e).length+e
  have hdiv : q ∣ A*b^(Nat.digits b q).length := by
    apply (Nat.dvd_add_iff_left (dvd_refl q)).mpr
    rw [show A*b^(Nat.digits b q).length+q=p^e*q from hr]
    exact dvd_mul_left _ _
  have hmem : q ∈ (b*A).primeFactors := by
    apply hq.mem_primeFactors _ (by dsimp [A]; positivity)
    rcases hq.dvd_mul.mp hdiv with ha | hh
    · exact dvd_mul_of_dvd_right ha b
    · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hh) A
  have finiteCheck : ∀ (p : Fin 7) (e b : Fin 12), p.val.Prime →
      3 ≤ e.val → 2 ≤ b.val → b.val ≤ e.val →
      ∀ q ∈ (b.val*(p.val*b.val^(Nat.digits b.val e.val).length+e.val)).primeFactors,
        p.val < q → (p.val*b.val^(Nat.digits b.val e.val).length+e.val) *
          b.val^(Nat.digits b.val q).length+q ≠ p.val^e.val*q := by
    decide +kernel
  exact finiteCheck ⟨p, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩ hp he hb hbe q hmem hpq hr

/-- Two distinct bases with a simple terminal prime must straddle that prime,
and the prime is smaller than p^(e-1). -/
private theorem straddles {p q e b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : 2 ≤ e) (hb : IsDavisIn (p^e*q) b) (hc : IsDavisIn (p^e*q) c) (hne : b ≠ c) :
    q < p^(e-1) ∧ e < min b c ∧ min b c ≤ q ∧ q ≤ max b c := by
  have read (x : ℕ) (hx : IsDavisIn (p^e*q) x) :
      (p*x+e)*x^(Nat.digits x q).length+q = p^e*q := by
    have he' := left_exponent_lt hp hq hpq he hx
    simpa [Nat.digits_of_lt x e (by omega) he'] using
      read_left hp hq hpq (by omega : 2 ≤ e) hx
  have residue (x : ℕ) (hx : IsDavisIn (p^e*q) x) (hsmall : x < q) : q ∣ p*x+e := by
    have hd : q ∣ (p*x+e)*x^(Nat.digits x q).length := by
      apply (Nat.dvd_add_iff_left (dvd_refl q)).mpr
      rw [read x hx]
      exact dvd_mul_left _ _
    exact (hq.dvd_mul.mp hd).resolve_right fun hh =>
      (not_le_of_gt hsmall) (Nat.le_of_dvd (by have := hx.1; omega) (hq.dvd_of_dvd_pow hh))
  have hmax : q ≤ max b c := by
    by_contra! hh
    have hbq : b < q := lt_of_le_of_lt (le_max_left b c) hh
    have hcq : c < q := lt_of_le_of_lt (le_max_right b c) hh
    have hmod := (residue b hb hbq).modEq_zero_nat.trans (residue c hc hcq).zero_modEq_nat
    have hcop := hq.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos hd))
    exact hne ((Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' e hmod)).eq_of_lt_of_lt hbq hcq)
  have bound (x : ℕ) (hx : IsDavisIn (p^e*q) x) (hqx : q ≤ x) : q < p^(e-1) := by
    by_contra! hh
    have hpow : p^e = p*p^(e-1) := by rw [← pow_succ']; congr 1; omega
    have hle : p^e ≤ p*x+e := by
      rw [hpow]
      exact (Nat.mul_le_mul_left p (hh.trans hqx)).trans (Nat.le_add_right _ _)
    have hval := read x hx
    have hplace := Nat.lt_base_pow_length_digits (m := q) hx.1
    have hh' := Nat.mul_le_mul hle hplace.le
    have hqpos := hq.pos
    omega
  have hgap : q < p^(e-1) := by
    rcases le_total b c with hbc | hcb
    · exact bound c hc (by simpa [max_eq_right hbc] using hmax)
    · exact bound b hb (by simpa [max_eq_left hcb] using hmax)
  refine ⟨hgap, lt_min (left_exponent_lt hp hq hpq he hb) (left_exponent_lt hp hq hpq he hc), ?_, hmax⟩
  by_contra! hh
  have formula (x : ℕ) (hx : IsDavisIn (p^e*q) x) (hqx : q < x) :
      p*x^2+e*x+q = p^e*q := by
    have hi := read x hx
    rw [Nat.digits_of_lt x q hq.ne_zero hqx] at hi
    simp only [List.length_cons, List.length_nil, zero_add, pow_one] at hi
    nlinarith
  have hm : StrictMono (fun x : ℕ => p*x^2+e*x+q) := by
    intro x y hxy
    change p*x^2+e*x+q < p*y^2+e*y+q
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hxy.le 2)
    have := Nat.mul_lt_mul_of_pos_left hxy (by omega : 0 < e)
    omega
  exact hne (hm.injective ((formula b hb (lt_of_lt_of_le hh (min_le_left _ _))).trans
    (formula c hc (lt_of_lt_of_le hh (min_le_right _ _))).symm))

/-- Squaring the smaller of two distinct prime factors also permits at most one base. -/
theorem smaller_prime_square_unique {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : IsDavisIn (p^2*q) b) (hc : IsDavisIn (p^2*q) c) : b = c := by
  by_contra hne
  have hg := (straddles hp hq hpq (by decide : 2 ≤ 2) hb hc hne).1
  norm_num at hg
  omega

private theorem prime_power_unique {p e b c : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hb : IsDavisIn (p ^ e) b) (hc : IsDavisIn (p ^ e) c) : b = c := by
  have ht : factorTokens (p ^ e) = [p, e] := by
    simp [factorTokens, Nat.primeFactors_pow p (show e ≠ 0 by omega), hp.primeFactors,
      hp.factorization_pow, show 1 < e by omega]
  have read (x : ℕ) (hx : IsDavisIn (p ^ e) x) : p*x+e = p^e := by
    have hr : p * x ^ (Nat.digits x e).length + e = p ^ e := by
      simpa [ht, concatenate] using hx.2.2.2
    have hxe : e < x := by
      by_contra! hle
      have hx2 := hx.1
      have hu := Nat.base_pow_length_digits_le x e hx2 (by omega)
      have hpe : p ∣ e := by
        apply (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr
        rw [hr]
        exact dvd_pow_self p (by omega)
      have hp_le := Nat.le_of_dvd (by omega : 0 < e) hpe
      have bound : p ^ (e-1) ≤ e ^ 2 + e := by
        apply Nat.le_of_mul_le_mul_left ?_ hp.pos
        have hpow : p*p^(e-1) = p^e := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow]
        have hi := Nat.mul_le_mul_left p (hu.trans (Nat.mul_le_mul_right e hle))
        have hj := Nat.mul_le_mul_right e hp.one_le
        nlinarith
      have grow (k : ℕ) : (k+7)^2+(k+7) < 2^(k+6) := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [show k+1+6=(k+6)+1 by omega, pow_succ 2 (k+6)]
          nlinarith
      have he6 : e ≤ 6 := by
        by_contra! hh
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
        have hg := grow k
        rw [show k+7=e by omega, show k+6=e-1 by omega] at hg
        have := Nat.pow_le_pow_left hp.two_le (e-1)
        omega
      have finiteCheck : ∀ p e x : Fin 7, p.val.Prime → 2 ≤ e.val → 2 ≤ x.val → x.val ≤ e.val →
          p.val * x.val ^ (Nat.digits x.val e.val).length + e.val ≠ p.val ^ e.val := by decide
      exact finiteCheck ⟨p, by omega⟩ ⟨e, by omega⟩ ⟨x, by omega⟩ hp he hx2 hle hr
    simpa [Nat.digits_of_lt x e (by omega) hxe] using hr
  have heq := (read b hb).trans (read c hc).symm
  exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)

/-- After a positive prefix, appending positive tokens never decreases the
value below the prefix times their product. -/
private theorem fold_ge (b : ℕ) (hb : 1 < b) (xs : List ℕ) (a : ℕ) :
    a * xs.prod ≤ xs.foldl (fun v t => v * b ^ (Nat.digits b t).length + t) a := by
  induction xs generalizing a with
  | nil => simp
  | cons t ts ih =>
    simp only [List.prod_cons, List.foldl_cons]
    have hle := Nat.mul_le_mul_left a (Nat.lt_base_pow_length_digits (m := t) hb).le
    calc
      a * (t * ts.prod) = (a*t)*ts.prod := by ring
      _ ≤ (a*b^(Nat.digits b t).length+t)*ts.prod :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := ih _

private theorem not_squarefree {n b : ℕ} (h : IsDavisIn n b) (hcard : 2 ≤ n.primeFactors.card) :
    ¬ Squarefree n := by
  intro hsf
  let xs := n.primeFactors.sort (· ≤ ·)
  have ht : factorTokens n = xs := by
    unfold factorTokens
    calc
      _ = xs.flatMap (fun p => [p]) := by
        apply List.flatMap_congr
        intro p hp
        have hmem : p ∈ n.primeFactors := (Finset.mem_sort _).mp hp
        have he := Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hmem)
          (Nat.dvd_of_mem_primeFactors hmem)
        simp [he]
      _ = xs := by simp
  have hprod : xs.prod = n :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).prod_eq.trans n.primeFactors.prod_toList).trans
      (Nat.prod_primeFactors_of_squarefree hsf)
  have hpos (t : ℕ) (hts : t ∈ xs) : 0 < t :=
    Nat.pos_of_mem_primeFactors ((Finset.mem_sort _).mp hts)
  have hlen : 2 ≤ xs.length := by simpa [xs] using hcard
  have hval : concatenate b xs = n := ht ▸ h.2.2.2
  obtain _ | ⟨a, ts⟩ := xs
  · simp at hlen
  obtain _ | ⟨t, rest⟩ := ts
  · simp at hlen
  have ha := hpos a (by simp)
  have htpos := hpos t (by simp)
  have hrest : 0 < rest.prod := List.prod_pos (fun y hy => hpos y (by simp [hy]))
  have hplace := Nat.mul_lt_mul_of_pos_left (Nat.lt_base_pow_length_digits (m := t) h.1) ha
  have strict := Nat.mul_lt_mul_of_pos_right
    (show a*t < a*b^(Nat.digits b t).length+t by omega) hrest
  have base := fold_ge b h.1 rest (a*b^(Nat.digits b t).length+t)
  simp [concatenate] at hval
  simp only [List.prod_cons] at hprod
  rw [← Nat.mul_assoc] at hprod
  omega

/-- The unresolved two-prime case has a repeated smaller prime and at least
four prime factors counted with multiplicity. -/
def H1 : Prop := ∀ p q i j b c : ℕ, p.Prime → q.Prime → p < q → 2 ≤ i → 1 ≤ j →
  4 ≤ i + j → (j = 1 → q < p^(i-1) ∧ i < min b c ∧ min b c ≤ q ∧ q ≤ max b c) →
  IsDavisIn (p ^ i * q ^ j) b → IsDavisIn (p ^ i * q ^ j) c → b = c

/-- The remaining numbers with more distinct prime factors have a repeated prime. -/
def H2 : Prop := ∀ n b c : ℕ, 3 ≤ n.primeFactors.card → ¬ Squarefree n →
  IsDavisIn n b → IsDavisIn n c → b = c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384537.main := by
  intro h1 h2 n b c hb hc
  have hn1 := hb.2.1
  have hn : n ≠ 0 := by omega
  have hm := Nat.prod_primeFactors_pow_factorization hn
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn1)
  by_cases hthree : 3 ≤ n.primeFactors.card
  · exact h2 n b c hthree (not_squarefree hb (by omega)) hb hc
  by_cases hone : n.primeFactors.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    have hmem : p ∈ n.primeFactors := by simp [hp]
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have he := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
    have hpow : n = p ^ n.factorization p := by simpa [hp] using hm
    have hnprime := hb.2.2.1
    have hge : 2 ≤ n.factorization p := by
      by_contra! ha
      rw [show n.factorization p = 1 by omega, pow_one] at hpow
      exact hnprime (hpow ▸ hprime)
    exact prime_power_unique hprime hge (hpow ▸ hb) (hpow ▸ hc)
  have htwo : n.primeFactors.card = 2 := by omega
  have pair (p q : ℕ) (hpq : p < q) (hs : n.primeFactors = {p,q}) : b = c := by
    have hpm : p ∈ n.primeFactors := by simp [hs]
    have hqm : q ∈ n.primeFactors := by simp [hs]
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hep := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpm)
    have heq := hq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqm)
    have hnprod : n = p ^ n.factorization p * q ^ n.factorization q := by
      simpa [hs, hpq.ne] using hm
    have hb' : IsDavisIn (p^n.factorization p * q^n.factorization q) b := hnprod ▸ hb
    have hc' : IsDavisIn (p^n.factorization p * q^n.factorization q) c := hnprod ▸ hc
    by_cases hs1 : n.factorization p = 1
    · rw [hs1, pow_one] at hb' hc'
      by_cases hl1 : n.factorization q = 1
      · have hh : n = p*q := by simpa [hs1, hl1] using hnprod
        have hsf : Squarefree (p*q) :=
          (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr
            (fun hd => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)))).mpr
              ⟨hp.squarefree, hq.squarefree⟩
        exact ((not_squarefree hb htwo.ge) (hh ▸ hsf)).elim
      exact larger_prime_power_unique hp hq hpq (by omega) hb' hc'
    by_cases htotal : 4 ≤ n.factorization p + n.factorization q
    · by_cases hsame : b = c
      · exact hsame
      apply h1 p q _ _ b c hp hq hpq (by omega) heq htotal ?_ hb' hc'
      intro hj
      rw [hj, pow_one] at hb' hc'
      exact straddles hp hq hpq (by omega) hb' hc' hsame
    rw [show n.factorization p = 2 by omega, show n.factorization q = 1 by omega, pow_one] at hb' hc'
    exact smaller_prime_square_unique hp hq hpq hb' hc'
  obtain ⟨p, q, hne, hs⟩ := Finset.card_eq_two.mp htwo
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact pair p q hlt hs
  · exact pair q p hgt (hs.trans (Finset.pair_comm _ _))

end OMA.R_oeis_a384537_R2
