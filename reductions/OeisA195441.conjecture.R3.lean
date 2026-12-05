import FormalConjectures.OEIS.«195441»

/-!
Reduction OeisA195441.conjecture.R3 of the Bernoulli polynomial denominator conjecture.

Credit: @julianibarz

The parity and prime-neighbour arguments are adapted from @desenyon's R1.
The count of unusable digit bases near the cube root is adapted from @MrSeizy's R2.
-/

namespace OMA.R_OeisA195441_conjecture_R3

private theorem ofDigits_zero_sum {b : ℕ} (L : List ℕ) (h : L.sum = 0) :
    Nat.ofDigits b L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
    simp [Nat.ofDigits_cons, h.1, ih h.2]

private theorem power_of_one_digit_sum {b n : ℕ} (h : (b.digits n).sum = 1) :
    ∃ e : ℕ, n = b ^ e := by
  suffices aux : ∀ L : List ℕ, L.sum = 1 → ∃ e : ℕ, Nat.ofDigits b L = b ^ e by
    simpa only [Nat.ofDigits_digits] using aux (b.digits n) h
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    intro hx
    by_cases h0 : x = 0
    · obtain ⟨e, he⟩ := ih (by omega)
      exact ⟨e + 1, by simp [h0, he, pow_succ']⟩
    · exact ⟨0, by rw [ofDigits_zero_sum L (by omega)]; simp; omega⟩

/-- With digit sum at most two and a nonzero units digit, a multi-digit
number is one more than a power of the base. -/
private theorem one_add_power {p n : ℕ} (hp : 1 < p) (hn : p ≤ n)
    (hu : n % p ≠ 0) (hs : (p.digits n).sum ≤ 2) :
    ∃ j : ℕ, n = 1 + p ^ j := by
  rw [Nat.digits_eq_cons_digits_div hp (by omega), List.sum_cons] at hs
  have hq : 0 < n / p := Nat.div_pos hn (by omega)
  have nz : (p.digits (n / p)).sum ≠ 0 := by
    intro hz
    have hh := ofDigits_zero_sum (b := p) _ hz
    rw [Nat.ofDigits_digits] at hh
    omega
  obtain ⟨e, he⟩ := power_of_one_digit_sum (show (p.digits (n/p)).sum = 1 by omega)
  refine ⟨e+1, ?_⟩
  have hh := Nat.mod_add_div n p
  rw [pow_succ', ← he]
  omega

private theorem two_pow_mod_seven (e : ℕ) :
    2 ^ e % 7 = 1 ∨ 2 ^ e % 7 = 2 ∨ 2 ^ e % 7 = 4 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

private theorem three_pow_mod_eight (e : ℕ) :
    3 ^ e % 8 = 1 ∨ 3 ^ e % 8 = 3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

private theorem seven_pow_mod_sixteen (e : ℕ) :
    7 ^ e % 16 = 1 ∨ 7 ^ e % 16 = 7 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- No even integer above eight can pass the three prime tests. -/
private theorem exclude_even {n : ℕ} (hn : 8 < n) (he : 2 ∣ n)
    (h : ∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) : False := by
  have h2 : (Nat.digits 2 n).sum < 2 := by
    by_contra! hge
    have := h 2 (by norm_num) hge
    omega
  have hpos : (Nat.digits 2 n).sum ≠ 0 := by
    intro hz
    have hh := ofDigits_zero_sum (b := 2) _ hz
    rw [Nat.ofDigits_digits] at hh
    omega
  obtain ⟨e, rfl⟩ := power_of_one_digit_sum (show (Nat.digits 2 n).sum = 1 by omega)
  have ee : 4 ≤ e := by
    by_contra! hsmall
    interval_cases e <;> contradiction
  have h16 : 16 ∣ 2 ^ e := by exact pow_dvd_pow 2 ee
  by_cases h3 : 3 ∣ 2 ^ e + 1
  · have hm := two_pow_mod_seven e
    have h7 : (Nat.digits 7 (2 ^ e)).sum < 7 := by
      by_contra! hh
      have hd := h 7 (by norm_num) hh
      omega
    have hc := Nat.modEq_digits_sum 6 7 (by norm_num) (2 ^ e)
    change 2 ^ e % 6 = _ at hc
    obtain ⟨j, hj⟩ := one_add_power (p := 7) (n := 2^e) (by norm_num) (by omega)
      (by omega) (by omega)
    have := seven_pow_mod_sixteen j
    omega
  · have hsmall : (Nat.digits 3 (2^e)).sum < 3 := by
      by_contra! hh
      exact h3 (h 3 (by norm_num) hh)
    have hu : 2 ^ e % 3 ≠ 0 := by
      exact fun hh => (by norm_num : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hh))
    obtain ⟨j, hj⟩ := one_add_power (p := 3) (n := 2^e) (by norm_num) (by omega) hu (by omega)
    have := three_pow_mod_eight j
    omega

private theorem digit_sum_pos {b n : ℕ} (hn : 0 < n) : 0 < (b.digits n).sum := by
  by_contra! hz
  have hh := ofDigits_zero_sum (b := b) _ (Nat.eq_zero_of_le_zero hz)
  rw [Nat.ofDigits_digits] at hh
  omega

/-- A modular period starting at exponent b persists after every further
multiplication by a. This allows prime and digit-base congruences to be
tested on a finite table of exponents. -/
private theorem power_period {a b T M : ℕ} (step : a^(b+T) ≡ a^b [MOD M]) (r t : ℕ) :
    a^(b+r+T*t) ≡ a^(b+r) [MOD M] := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; rfl
  | succ t ih =>
    have hs := step.mul_right (a^(r+T*t))
    rw [← pow_add, ← pow_add, ← Nat.add_assoc b r (T*t)] at hs
    simpa only [show b+r+T*(t+1) = b+T+(r+T*t) by ring] using hs.trans ih

/-- If n has more than one base-p digit, its digit sum strictly exceeds
the units digit. Its residue modulo p-1 can then force the sum past p-1. -/
private theorem units_witness {p n : ℕ} (hp : 2 < p) (hn : p ≤ n)
    (hpos : 0 < n % (p-1)) (hle : n % (p-1) ≤ n % p) : p ≤ (p.digits n).sum := by
  have hc : n % (p-1) = (p.digits n).sum % (p-1) := by
    apply Nat.modEq_digits_sum
    conv_lhs => lhs; rw [show p = 1 + (p-1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hu : n % p < (p.digits n).sum := by
    rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) (by omega), List.sum_cons]
    exact Nat.lt_add_of_pos_right (digit_sum_pos (b := p) (Nat.div_pos hn (by omega)))
  by_contra! hsmall
  have hs : (p.digits n).sum < p-1 := by
    by_contra! hh
    have hh' : (p.digits n).sum = p-1 := by omega
    rw [hh', Nat.mod_self] at hc
    omega
  rw [Nat.mod_eq_of_lt hs] at hc
  omega

private theorem power_witness_of_table {a b T M P e : ℕ} (ha : 0 < a) (hT : 0 < T)
    (step : a^(b+T) ≡ a^b [MOD M])
    (table : ∀ r : Fin T, ∃ i : Fin P, let p := i.val
      p.Prime ∧ 2 < p ∧ p ≤ a^b ∧ p ∣ M ∧ (p-1) ∣ M ∧ ¬p ∣ a^(b+r.val)+1 ∧
      0 < a^(b+r.val) % (p-1) ∧ a^(b+r.val) % (p-1) ≤ a^(b+r.val) % p)
    (he : b ≤ e) : ∃ p : ℕ, p.Prime ∧ ¬p ∣ a^e+1 ∧ p ≤ (p.digits (a^e)).sum := by
  let r : Fin T := ⟨(e-b)%T, Nat.mod_lt _ hT⟩
  have ee : b+r.val+T*((e-b)/T) = e := by
    have hh := Nat.mod_add_div (e-b) T
    dsimp [r]
    omega
  have heq := power_period step r.val ((e-b)/T)
  rw [ee] at heq
  obtain ⟨i,hp,hp2,hpb,hd,hd',hno,hpos,hle⟩ := table r
  have hu : a^e % i.val = a^(b+r.val) % i.val := Nat.ModEq.of_dvd hd heq
  have hv : a^e % (i.val-1) = a^(b+r.val) % (i.val-1) := Nat.ModEq.of_dvd hd' heq
  exact ⟨i.val,hp, fun h => hno (((heq.add_right 1).dvd_iff hd).mp h),
    units_witness hp2 (hpb.trans (Nat.pow_le_pow_right ha he)) (hv ▸ hpos) (hv ▸ hu ▸ hle)⟩

/-- The five bases 5, 7, 13, 41, 73 cover exponents modulo 24. -/
private theorem three_power_witness {e : ℕ} (he : 4 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ 3^e+1 ∧ p ≤ (p.digits (3^e)).sum := by
  apply power_witness_of_table (b := 4) (T := 24) (M := 98050680) (P := 74)
  · norm_num
  · norm_num
  · norm_num [Nat.ModEq]
  · intro r
    fin_cases r
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨41, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨13, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨73, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨41, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨7, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨13, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨41, by norm_num⟩, by norm_num⟩
  · exact he

/-- If an odd n has composite n+2, a prime factor of n+2 is a witness.
the units digit is p-2 and the remaining positive even quotient has
positive even digit sum in this odd base. -/
private theorem prime_neighbor {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1)
    (h : ∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) : (n+2).Prime := by
  by_contra hnp
  let p := (n+2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n+2 := Nat.minFac_dvd _
  have hl : p < n+2 := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
  obtain ⟨t,ht⟩ := hd
  have hodd : p % 2 = 1 ∧ t % 2 = 1 := by
    have hm := congrArg (· % 2) ht
    rw [Nat.mul_mod] at hm
    rcases Nat.mod_two_eq_zero_or_one p with h0|h1 <;>
      rcases Nat.mod_two_eq_zero_or_one t with ht0|ht1 <;> simp_all <;> omega
  have ht2 : 1 < t := by
    by_contra! hh
    interval_cases t <;> simp_all
  have hp2 := hp.two_le
  have hn' : n = (p-2) + p*(t-1) := by
    have ht' : t = (t-1)+1 := by omega
    nth_rw 1 [ht'] at ht
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hs : p ≤ (p.digits n).sum := by
    rw [hn', Nat.digits_add p hp.one_lt _ _ (by omega) (Or.inr (by omega)), List.sum_cons]
    have hpos := digit_sum_pos (b := p) (n := t-1) (by omega)
    have hc := Nat.modEq_digits_sum 2 p hodd.1 (t-1)
    change (t-1)%2 = (p.digits (t-1)).sum%2 at hc
    omega
  have hd1 := h p hp hs
  have hd2 : p ∣ n+1+1 := ht ▸ dvd_mul_right p t
  have hone : p ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
  exact hp.not_dvd_one hone

private theorem digitSum_step {p : ℕ} (hp : 1 < p) (n : ℕ) :
    (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_eq_cons_digits_div hp hn, List.sum_cons]

/- For m the integer cube root of n, distinct odd bases with digit sum below
p have distinct integer parts of n/p² + 2p - 3m on [m+4, m+L]. This gives
the bound 3L²/m + 4 on such bases. At most two further primes divide n+1. -/

private theorem phase_lower {n m p : ℕ} (hn : m^3 ≤ n) (hmp : m ≤ p) (hp : 0 < p) :
    0 ≤ (n : ℝ)/(p : ℝ)^2 + 2*p - 3*m := by
  have hn' : (m : ℝ)^3 ≤ n := by exact_mod_cast hn
  have hmp' : (m : ℝ) ≤ p := by exact_mod_cast hmp
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ (n : ℝ) + (p-m)^2*(2*p+m) - (m : ℝ)^3 := by
    have : 0 ≤ ((p:ℝ)-m)^2*(2*p+m) := by positivity
    linarith
  apply (nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos h0))
  rw [mul_comm]
  calc
    ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m)*(p : ℝ)^2 =
      (n : ℝ) + (p-m)^2*(2*p+m) - (m : ℝ)^3 := by field_simp; ring
    _ ≥ 0 := hx

private theorem real_div_bounds (n p : ℕ) (hp : 0 < p) :
    ((n/p^2 : ℕ) : ℝ) ≤ (n : ℝ)/(p : ℝ)^2 ∧
    (n : ℝ)/(p : ℝ)^2 < ((n/p^2 : ℕ) : ℝ) + 1 := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    exact_mod_cast Nat.div_mul_le_self n (p^2)
  · apply (div_lt_iff₀ (sq_pos_of_pos hpos)).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul (pow_pos hp 2)).mp (Nat.lt_succ_self (n/p^2))

private theorem phaseIndex_cast {n m p : ℕ} (hn : m^3 ≤ n) (hmp : m ≤ p) (hp : 0 < p) :
    (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) = ((n/p^2 : ℕ) : ℝ) + 2*p - 3*m := by
  have hge : 3*m ≤ n/p^2 + 2*p := by
    by_contra! hx
    have hy : (↑(n/p^2) : ℝ) + 2*p + 1 ≤ 3*m := by exact_mod_cast hx
    linarith [phase_lower hn hmp hp, (real_div_bounds n p hp).2]
  rw [Nat.cast_sub hge]
  push_cast
  rfl

private theorem phaseIndex_le {n m p : ℕ} (hn : m^3 ≤ n) (hmp : m ≤ p) (hp : 0 < p) :
    (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) ≤ ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) := by
  rw [phaseIndex_cast hn hmp hp]
  linarith [(real_div_bounds n p hp).1]

private theorem phaseIndex_bound {n m p L : ℕ} (hm : 0 < m)
    (hn : m^3 ≤ n) (hn' : n < (m+1)^3) (hmp : m+1 ≤ p) (hpL : p ≤ m+L) :
    (n/p^2 + 2*p - 3*m) ≤ 3 + 3*L^2/m := by
  have hp : 0 < p := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hmpR : (m : ℝ)+1 ≤ p := by exact_mod_cast hmp
  have hnR : (n : ℝ) < ((m : ℝ)+1)^3 := by exact_mod_cast hn'
  have hpLR : (p : ℝ) ≤ m+L := by exact_mod_cast hpL
  have hsq : ((m:ℝ)+1)^2 ≤ (p:ℝ)^2 := by gcongr
  have hpart₁ : ((n:ℝ)-(m:ℝ)^3)/(p:ℝ)^2 ≤ 3 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp0)).mpr
    linarith only [hnR, (show ((m:ℝ)+1)^3-(m:ℝ)^3 ≤ 3*((m:ℝ)+1)^2 by nlinarith), hsq]
  have hpart₂ : ((p:ℝ)-m)^2*(2*p+m)/(p:ℝ)^2 ≤ 3*(L:ℝ)^2/m := by
    calc
      _ ≤ (L:ℝ)^2*(3*p)/(p:ℝ)^2 := by
        have hh : 0 ≤ (p:ℝ)-m := by linarith
        gcongr <;> linarith
      _ = 3*(L:ℝ)^2/p := by field_simp
      _ ≤ 3*(L:ℝ)^2/m := by
        apply div_le_div_of_nonneg_left (by positivity) hm0
        linarith
  have hx : ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) = ((n:ℝ)-(m:ℝ)^3)/(p:ℝ)^2 +
      ((p:ℝ)-m)^2*(2*p+m)/(p:ℝ)^2 := by
    field_simp
    ring
  have hbound := phaseIndex_le hn (show m ≤ p by omega) hp
  have hr : (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) ≤ 3 + 3*(L:ℝ)^2/m := by linarith
  let w : ℕ := 3*L^2/m
  have hd : 3*(L:ℝ)^2/m < (w : ℝ)+1 := by
    apply (div_lt_iff₀ hm0).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (show 3*L^2/m < w+1 by exact Nat.lt_succ_self w)
  have hh : (n/p^2 + 2*p - 3*m) < 3 + w + 1 := by
    exact_mod_cast (show (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) < 3 + (w : ℝ)+1 by linarith)
  change (n/p^2 + 2*p - 3*m) ≤ 3 + w
  omega

private theorem phase_close_of_bad {n m p : ℕ}
    (hn : m^3 ≤ n) (hn' : n < (m+1)^3) (hmp : m+1 ≤ p) (hp : 1 < p)
    (hbad : (p.digits n).sum < p) :
    ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) < (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) + 3*((p:ℝ)-m)/p := by
  let a := n/p^2
  let b := (n/p)%p
  let c := n%p
  have hlt : n < p^3 := hn'.trans_le (Nat.pow_le_pow_left hmp 3)
  have ha : a < p := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    simpa [pow_succ'] using hlt)
  have hc : c < p := Nat.mod_lt _ (by omega)
  have hval : n = a*p^2 + b*p + c := by
    have hn₁ := Nat.mod_add_div n p
    have hn₂ := Nat.mod_add_div (n/p) p
    rw [Nat.div_div_eq_div_mul, ← pow_two] at hn₂
    change b + p*a = n/p at hn₂
    rw [← hn₂] at hn₁
    change c + p*(b + p*a) = n at hn₁
    rw [← hn₁]
    ring
  have hdigs : (p.digits n).sum = c+b+a := by
    rw [digitSum_step hp n, digitSum_step hp (n/p), Nat.div_div_eq_div_mul, ← pow_two]
    have ht : (p.digits a).sum = a := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [Nat.digits_of_lt p a ha0 ha, List.sum_singleton]
    change c+(b+(p.digits a).sum) = _
    rw [ht, Nat.add_assoc]
  rw [hdigs] at hbad
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hf := phaseIndex_cast hn (show m ≤ p by omega) (show 0 < p by omega)
  have haR : (0:ℝ) ≤ (↑(n/p^2 + 2*p - 3*m : ℕ) : ℝ) := by positivity
  have hbr : (b:ℝ)+1 ≤ (p:ℝ)-a := by
    have h : b+1+a ≤ p := by omega
    have h' : (b:ℝ)+1+a ≤ p := by exact_mod_cast h
    linarith
  have hcR : (c:ℝ) < p := by exact_mod_cast hc
  have hvR : (n:ℝ) = a*(p:ℝ)^2 + b*p + c := by exact_mod_cast hval
  have he : (n:ℝ) < a*(p:ℝ)^2 + (p-a)*p := by
    nlinarith [mul_le_mul_of_nonneg_right hbr hp0.le]
  have hfrac : (n:ℝ)/(p:ℝ)^2 < (a:ℝ)+((p:ℝ)-a)/p := by
    apply (div_lt_iff₀ (sq_pos_of_pos hp0)).mpr
    have heq : ((a:ℝ)+((p:ℝ)-a)/p)*(p:ℝ)^2 = a*(p:ℝ)^2+(p-a)*p := by
      field_simp
    rwa [heq]
  have hbnd : ((p:ℝ)-a)/p ≤ 3*((p:ℝ)-m)/p := by
    apply div_le_div_of_nonneg_right _ hp0.le
    change _ = (a:ℝ) + 2*p - 3*m at hf
    linarith
  rw [hf]
  change (n:ℝ)/(p:ℝ)^2 + 2*p - 3*m < (a:ℝ) + 2*p - 3*m + _
  linarith

private theorem phase_separation {n m q p : ℕ}
    (hn' : n < (m+1)^3) (hq : m+1 ≤ q) (hp : m+4 ≤ p) (hgap : q+2 ≤ p) :
    ((n : ℝ)/(q : ℝ)^2 + 2*q - 3*m) + 3*((p:ℝ)-m)/p ≤ ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqR : (m:ℝ)+1 ≤ q := by exact_mod_cast hq
  have hpR : (m:ℝ)+4 ≤ p := by exact_mod_cast hp
  have hgapR : (q:ℝ)+2 ≤ p := by exact_mod_cast hgap
  have hnR : (n:ℝ) < ((m:ℝ)+1)^3 := by exact_mod_cast hn'
  have hnq : (n:ℝ)/(q:ℝ)^2 ≤ (m:ℝ)+1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hq0)).mpr
    calc
      _ ≤ ((m:ℝ)+1)^3 := hnR.le
      _ = ((m:ℝ)+1)*((m:ℝ)+1)^2 := by ring
      _ ≤ _ := by gcongr
  have hratio : ((p:ℝ)+q)/(p:ℝ)^2 ≤ 2/p := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hp0) hp0).mpr
    have hle : (q:ℝ) ≤ p := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hp0.le]
  have he : ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) - ((n : ℝ)/(q : ℝ)^2 + 2*q - 3*m) =
      2*((p:ℝ)-q) - ((n:ℝ)/(q:ℝ)^2)*(((p:ℝ)+q)/(p:ℝ)^2)*((p:ℝ)-q) := by
    field_simp
    ring
  have hprod : ((n:ℝ)/(q:ℝ)^2)*(((p:ℝ)+q)/(p:ℝ)^2)*((p:ℝ)-q) ≤
      ((m:ℝ)+1)*(2/(p:ℝ))*((p:ℝ)-q) := by
    have hle : (0:ℝ) ≤ (p:ℝ)-q := by linarith
    gcongr
  have hdiff : ((n : ℝ)/(p : ℝ)^2 + 2*p - 3*m) - ((n : ℝ)/(q : ℝ)^2 + 2*q - 3*m) ≥ 2*((p:ℝ)-q)*((p:ℝ)-m-1)/p := by
    rw [he]
    have hcalc : 2*((p:ℝ)-q) - ((m:ℝ)+1)*(2/(p:ℝ))*((p:ℝ)-q) =
        2*((p:ℝ)-q)*((p:ℝ)-m-1)/p := by field_simp; ring
    linarith
  have ht : (3*((p:ℝ)-m)/p) ≤ 2*((p:ℝ)-q)*((p:ℝ)-m-1)/p := by
    apply div_le_div_of_nonneg_right _ hp0.le
    have ht' : 4*((p:ℝ)-m-1) ≤ 2*((p:ℝ)-q)*((p:ℝ)-m-1) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith

private theorem bad_bases_bound {n m L : ℕ} (hm : 0 < m)
    (hn : m^3 ≤ n) (hn' : n < (m+1)^3) :
    ((Finset.Icc (m+4) (m+L)).filter fun p =>
      p%2 = 1 ∧ (p.digits n).sum < p).card ≤ 3*L^2/m+4 := by
  let S := (Finset.Icc (m+4) (m+L)).filter fun p =>
    p%2 = 1 ∧ (p.digits n).sum < p
  change S.card ≤ _
  rw [← Finset.card_range (3*L^2/m+4)]
  apply Finset.card_le_card_of_injOn (fun p => n/p^2 + 2*p - 3*m) (t := Finset.range (3*L^2/m+4))
  · intro p hp
    obtain ⟨hpL, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hplo, hphi⟩ := Finset.mem_Icc.mp hpL
    exact Finset.mem_range.mpr (by
      change n/p^2 + 2*p - 3*m < _
      have := phaseIndex_bound hm hn hn' (by omega) hphi
      omega)
  · intro q hq p hp he
    suffices hneq : ∀ a ∈ S, ∀ b ∈ S, a < b → (n/a^2 + 2*a - 3*m) < (n/b^2 + 2*b - 3*m) by
      rcases lt_trichotomy q p with hlt | heq | hgt
      · exact ((hneq q hq p hp hlt).ne he).elim
      · exact heq
      · exact ((hneq p hp q hq hgt).ne he.symm).elim
    intro a ha b hb hab
    obtain ⟨hal, hao, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbl, hbo, hbad⟩ := Finset.mem_filter.mp hb
    have hamin := (Finset.mem_Icc.mp hal).1
    have hbmin := (Finset.mem_Icc.mp hbl).1
    have hs := phase_separation hn' (show m+1 ≤ a by omega) hbmin (show a+2 ≤ b by omega)
    have hclose := phase_close_of_bad hn hn' (show m+1 ≤ b by omega) (show 1 < b by omega) hbad
    have hlo := phaseIndex_le hn (show m ≤ a by omega) (show 0 < a by omega)
    exact_mod_cast (show (↑(n/a^2 + 2*a - 3*m : ℕ) : ℝ) < (↑(n/b^2 + 2*b - 3*m : ℕ) : ℝ) by linarith)

private theorem dividing_primes_bound {n m L : ℕ} (hn' : n < (m+1)^3) :
    (((Finset.Icc (m+4) (m+L)).filter Nat.Prime).filter fun p => p ∣ n+1).card ≤ 2 := by
  let D := ((Finset.Icc (m+4) (m+L)).filter Nat.Prime).filter fun p => p ∣ n+1
  change D.card ≤ 2
  have hlower : (m+4)^D.card ≤ ∏ p ∈ D, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hdvd : (∏ p ∈ D, p) ∣ n+1 := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd (n+1))
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hprime, hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hprime).2, hpd, by omega⟩
  by_contra! hmore
  have ht : (m+4)^3 ≤ (m+4)^D.card := Nat.pow_le_pow_right (by omega) (by omega)
  have hle : (m+4)^3 ≤ n+1 := ht.trans (hlower.trans (Nat.le_of_dvd (by omega) hdvd))
  have hlt : (m+1)^3 < (m+4)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- A prime count in one interval above the cube root supplies a digit-sum witness. -/
private theorem witness_of_interval {n m L : ℕ} (hm : 0 < m)
    (hn : m^3 ≤ n) (hn' : n < (m+1)^3)
    (hc : 3*L^2/m+6 < ((Finset.Icc (m+4) (m+L)).filter Nat.Prime).card) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ n+1 ∧ p ≤ (p.digits n).sum := by
  classical
  let D := ((Finset.Icc (m+4) (m+L)).filter Nat.Prime).filter fun p => p ∣ n+1
  let B := (Finset.Icc (m+4) (m+L)).filter fun p => p%2 = 1 ∧ (p.digits n).sum < p
  by_contra! hw
  have hsub : (Finset.Icc (m+4) (m+L)).filter Nat.Prime ⊆ D ∪ B := by
    intro p hp
    obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hd : p ∣ n+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hd⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, ?_, hw p hprime hd⟩)
      have hpl := (Finset.mem_Icc.mp hI).1
      exact hprime.eq_two_or_odd.resolve_left (by omega)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le D B)
  have hB := bad_bases_bound (L := L) hm hn hn'
  have hD := dividing_primes_bound (L := L) hn'
  change B.card ≤ _ at hB
  change D.card ≤ _ at hD
  omega

private theorem exists_cube_root (n : ℕ) : ∃ m : ℕ, m^3 ≤ n ∧ n < (m+1)^3 := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨m, hlo, hhi⟩ := ih
    by_cases h : n+1 < (m+1)^3
    · exact ⟨m, by omega, h⟩
    · have hlt : (m+1)^3 < (m+1+1)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      exact ⟨m+1, by omega, by omega⟩

private theorem forces_prime_dvd {n p : ℕ}
    (formula : OeisA195441.a (n-1) =
      ∏ q ∈ (Nat.primesLE n).filter (fun q => q ≤ (q.digits n).sum), q)
    (heq : OeisA195441.a (n-1) = UniqueFactorizationMonoid.radical (n+1))
    (hp : p.Prime) (hs : p ≤ (p.digits n).sum) : p ∣ n+1 := by
  have hp1 : 1 ≤ p := Nat.le_of_lt hp.one_lt
  have hsum : (p.digits n).sum ≤ n := by
    simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (p.digits n) hp1
  have hmem : p ∈ (Nat.primesLE n).filter (fun q => q ≤ (q.digits n).sum) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hs.trans hsum, hp⟩, hs⟩
  have hdvd := Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem
  rw [← formula, heq] at hdvd
  exact hdvd.trans UniqueFactorizationMonoid.radical_dvd_self

private theorem odd_residue {n : ℕ} (hn : 59 < n) (ho : n % 2 = 1)
    (forces : ∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) :
    n % 6 = 5 := by
  suffices 3 ∣ n+1 by omega
  by_contra hnd
  have hd : (Nat.digits 3 n).sum < 3 := by
    by_contra! hlarge
    exact hnd (forces 3 Nat.prime_three hlarge)
  have hm := Nat.modEq_digits_sum 2 3 (by norm_num) n
  change n % 2 = (Nat.digits 3 n).sum % 2 at hm
  obtain ⟨e, rfl⟩ := power_of_one_digit_sum (show (Nat.digits 3 n).sum = 1 by omega)
  have he : 4 ≤ e := by
    by_contra! hsmall
    interval_cases e <;> norm_num at hn
  obtain ⟨p, hp, hmiss, hsum⟩ := three_power_witness he
  exact hmiss (forces p hp hsum)

private theorem small_cases (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 59) :
    ((∏ p ∈ (Nat.primesLE n).filter (fun p => p ≤ (p.digits n).sum), p) =
      ∏ p ∈ (n+1).primeFactors, p) ↔ n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  interval_cases n <;>
    norm_num [Finset.mem_insert, Finset.mem_singleton, Nat.primeFactors, Nat.primeFactorsList]
  · change 1 ≠ 3; norm_num
  · rfl
  · change 1 ≠ 5; norm_num
  · rfl
  · change 2 ≠ 7; norm_num
  · change 6 ≠ 2; norm_num
  · rfl
  · rfl
  · change 2 ≠ 11; norm_num
  · rfl
  · change 2 ≠ 13; norm_num
  · change 210 ≠ 14; norm_num
  · change 30 ≠ 15; norm_num
  · change 6 ≠ 2; norm_num
  · change 3 ≠ 17; norm_num
  · change 30 ≠ 6; norm_num
  · change 10 ≠ 19; norm_num
  · change 210 ≠ 10; norm_num
  · change 42 ≠ 21; norm_num
  · change 330 ≠ 22; norm_num
  · change 30 ≠ 23; norm_num
  · change 30 ≠ 6; norm_num
  · change 30 ≠ 5; norm_num
  · change 546 ≠ 26; norm_num
  · change 42 ≠ 3; norm_num
  · rfl
  · change 2 ≠ 29; norm_num
  · rfl
  · change 2 ≠ 31; norm_num
  · change 462 ≠ 2; norm_num
  · change 231 ≠ 33; norm_num
  · change 3570 ≠ 34; norm_num
  · change 210 ≠ 35; norm_num
  · rfl
  · change 2 ≠ 37; norm_num
  · change 51870 ≠ 38; norm_num
  · change 2730 ≠ 39; norm_num
  · change 210 ≠ 10; norm_num
  · change 42 ≠ 41; norm_num
  · change 2310 ≠ 42; norm_num
  · change 330 ≠ 43; norm_num
  · change 2310 ≠ 22; norm_num
  · change 210 ≠ 15; norm_num
  · change 4830 ≠ 46; norm_num
  · change 210 ≠ 47; norm_num
  · change 210 ≠ 6; norm_num
  · change 210 ≠ 7; norm_num
  · change 6630 ≠ 10; norm_num
  · change 1326 ≠ 51; norm_num
  · change 858 ≠ 26; norm_num
  · change 66 ≠ 53; norm_num
  · change 330 ≠ 6; norm_num
  · change 110 ≠ 55; norm_num
  · change 798 ≠ 14; norm_num
  · change 114 ≠ 57; norm_num
  · change 870 ≠ 58; norm_num
  · change 30 ≠ 59; norm_num
  · rfl

/-- The denominator is the product of the primes whose base-p digit sum
is at least p, by Kellner and Sondow (arXiv:1705.03857, Theorem 2). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → OeisA195441.a (n - 1) =
    ∏ p ∈ (Nat.primesLE n).filter (fun p => p ≤ (p.digits n).sum), p

/-- The finite digit sieve on the surviving progression and prime neighbours. -/
def H2 : Prop :=
  ∀ n : ℕ, 59 < n → n < 10000^3 → n % 6 = 5 → (n+2).Prime →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ n+1 ∧ p ≤ (p.digits n).sum

/-- The cube-root sieve needs only this prime count on one interval per m.
R2 gives finite interval certificates below 3594641 and derives the tail
from Dusart, Explicit estimates of some functions over primes (2018),
Theorem 4.2 with k = 2 and eta = 0.2. -/
def H3 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → ∃ L : ℕ, 3*L^2/m+6 <
    ((Finset.Icc (m+4) (m+L)).filter Nat.Prime).card

theorem main : H1 → H2 → H3 → type_of% @OeisA195441.conjecture := by
  intro formula finiteRange primeCount
  ext n
  change (1 ≤ n ∧ OeisA195441.a (n-1) = UniqueFactorizationMonoid.radical (n+1)) ↔
    n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ)
  by_cases hz : n = 0
  · subst n
    simp
  have hpos : 1 ≤ n := by omega
  by_cases hsmall : n ≤ 59
  · rw [and_iff_right hpos, formula n hpos, Nat.radical_eq_prod_primeFactors]
    exact small_cases n hpos hsmall
  constructor
  · rintro ⟨_, heq⟩
    exfalso
    have forces (p : ℕ) (hp : p.Prime) (hs : p ≤ (p.digits n).sum) : p ∣ n+1 :=
      forces_prime_dvd (formula n hpos) heq hp hs
    by_cases ho : n % 2 = 1
    · obtain ⟨p, hp, hmiss, hs⟩ :
        ∃ p : ℕ, p.Prime ∧ ¬p ∣ n+1 ∧ p ≤ (p.digits n).sum := by
        by_cases hbounded : n < 10000^3
        · exact finiteRange n (by omega) hbounded (odd_residue (by omega) ho forces)
            (prime_neighbor hpos ho forces)
        · obtain ⟨m, hlo, hhi⟩ := exists_cube_root n
          have hm : 10000 ≤ m := by
            by_contra! h
            have hpow := Nat.pow_le_pow_left (show m+1 ≤ 10000 by omega) 3
            omega
          obtain ⟨L, hL⟩ := primeCount m hm
          exact witness_of_interval (L := L) (by omega) hlo hhi hL
      exact hmiss (forces p hp hs)
    · exact exclude_even (by omega) (by omega) forces
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

end OMA.R_OeisA195441_conjecture_R3
