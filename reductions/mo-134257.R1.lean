import OMAStatements.S_mo_134257

/-!
For a fixed first prime power and a prime divisor of its predecessor, the
primitive divisors at index four determine the only possible second exponent.
Index eight gives an independent determination of the same exponent.

The argument uses the lifting-the-exponent lemma in Mathlib. The original
problem is due to BHZ (https://mathoverflow.net/questions/134257).
The published Lean statement credits @JeremyDevs. Reduction by @UlteriorAI.
The period formula also follows from the Bang–Zsigmondy theorem at index
`4 * n` for the odd base `r`.
-/

namespace OMA.R_mo_134257_R1

open OMA.S_mo_134257

private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma ppd_order {q n s : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private lemma order_two_pow {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ x ^ (2 ^ (k + 1)) = 1 ∧ x ^ (2 ^ k) ≠ 1 := by
  constructor
  · intro h
    obtain ⟨full, short⟩ := (orderOf_eq_iff (by positivity)).mp h
    exact ⟨full, short _ (by simp [pow_succ]) (by positivity)⟩
  · rintro ⟨full, short⟩
    exact orderOf_eq_prime_pow (p := 2) short full

private lemma four_factors {q s : ℕ} (hq : Odd q) :
    s ∈ ppd q 4 ↔ s ∈ ((q ^ 2 + 1) / 2).primeFactors := by
  have ⟨hh, ho⟩ := half_spec hq
  rw [ppd_order hq.pos (by decide), Nat.mem_primeFactors_of_ne_zero ho.pos.ne']
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have criterion : orderOf (q : ZMod s) = 4 ↔
      (q : ZMod s) ^ 4 = 1 ∧ (q : ZMod s) ^ 2 ≠ 1 := order_two_pow _ 1
  rw [criterion]
  by_cases h2 : s = 2
  · subst s
    have hq1 : (q : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hq
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hq1, ho.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm h2)⟩
    have hf : s ∣ (q ^ 2 + 1) / 2 ↔ s ∣ q ^ 2 + 1 := by
      conv_rhs => rw [← hh]
      rw [hs.dvd_mul, or_iff_right (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))]
    rw [hf, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨h4, hsq⟩
      exact (sq_eq_one_iff.mp (by simpa only [← pow_mul] using h4)).resolve_left hsq
    · intro h
      have hf' : (q : ZMod s) ^ 4 = ((q : ZMod s) ^ 2) ^ 2 := by rw [← pow_mul]
      exact ⟨by rw [hf', h]; norm_num, h ▸ ZMod.neg_one_ne_one⟩

private lemma eight_square {q : ℕ} (hq : 0 < q) : ppd q 8 = ppd (q ^ 2) 4 := by
  ext s
  rw [ppd_order hq (by decide), ppd_order (pow_pos hq _) (by decide), Nat.cast_pow]
  refine and_congr_right fun _ => ?_
  change (orderOf (q : ZMod s) = 2 ^ (2 + 1)) ↔ orderOf ((q : ZMod s) ^ 2) = 2 ^ (1 + 1)
  rw [order_two_pow, order_two_pow]
  simp only [← pow_mul]
  rfl

private lemma orderAt_eq (r : ℕ) {s : ℕ} (hs : s.Prime) :
    (let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
     if h : D.Nonempty then D.min' h else 0) = orderOf (r : ZMod s) := by
  have : Fact s.Prime := ⟨hs⟩
  let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
  change (if h : D.Nonempty then D.min' h else 0) = _
  by_cases hz : (r : ZMod s) = 0
  · have he : ¬ D.Nonempty := by
      rintro ⟨d, hd⟩
      obtain ⟨hdvd, hone⟩ := Finset.mem_filter.mp hd
      simp [hz, zero_pow (Nat.pos_of_mem_divisors hdvd).ne'] at hone
    rw [dif_neg he, hz, orderOf_zero]
  · have hm : orderOf (r : ZMod s) ∈ D := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨ZMod.orderOf_dvd_card_sub_one hz, Nat.sub_ne_zero_of_lt hs.one_lt⟩,
          pow_orderOf_eq_one _⟩
    have hD : D.Nonempty := ⟨_, hm⟩
    rw [dif_pos hD]
    obtain ⟨hd, hone⟩ := Finset.mem_filter.mp (Finset.min'_mem D hD)
    exact le_antisymm (Finset.min'_le _ _ hm)
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (orderOf_dvd_iff_pow_eq_one.mpr hone))

private lemma supported_dvd {A x t : ℕ} (hA : Odd A) (ht : Odd t)
    (hdiv : A ∣ x ^ t + 1) (cover : ∀ s ∈ A.primeFactors, s ∣ x + 1) :
    A ∣ (x + 1) * t := by
  apply (Nat.factorization_le_iff_dvd hA.pos.ne' (mul_ne_zero (Nat.succ_ne_zero x) ht.pos.ne')).mp
  intro s
  by_cases hm : s ∈ A.primeFactors
  · have hs := Nat.prime_of_mem_primeFactors hm
    have : Fact s.Prime := ⟨hs⟩
    have hsodd : Odd s := hs.odd_of_ne_two (fun e => hA.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hm))
    have hx : ¬s ∣ x := fun hd => hs.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (cover s hm))
    have hval := padicValNat.pow_add_pow (x := x) (y := 1) hsodd (cover s hm) hx ht
    have hle := (Nat.factorization_le_iff_dvd hA.pos.ne' (by positivity)).mpr hdiv s
    rw [Nat.factorization_mul (by omega : x + 1 ≠ 0) ht.pos.ne', Finsupp.add_apply]
    simp only [one_pow] at hval
    simpa only [Nat.factorization_def _ hs, hval] using hle
  · have hz : A.factorization s = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hm
    simp [hz]

private lemma growth {x n : ℕ} (hx : 6 ≤ x) (hn : 2 ≤ n) :
    2 * (x + 1) * n ≤ x ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right x hx]
  | succ n hn ih =>
    have hstep : 2 * (x + 1) ≤ 2 * (x + 1) * n :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [pow_succ, Nat.mul_succ]
    nlinarith [Nat.mul_le_mul_left (x ^ n) (show 2 ≤ x by omega)]

/-- The least common multiple of the orders at the odd primes dividing the
quadratic factor of an odd power base is four times its exponent. -/
theorem period_pow {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n) :
    (((r ^ n) ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  let A := ((r ^ n) ^ 2 + 1) / 2
  let L := A.primeFactors.lcm (fun s => orderOf (r : ZMod s))
  change L = 4 * n
  have ⟨hA, hodd⟩ := half_spec (hr.pow (n := n))
  change 2 * A = (r ^ n) ^ 2 + 1 at hA
  change Odd A at hodd
  have hbase : 3 ≤ r ^ n := hr3.trans (le_self_pow (by omega) hn.ne')
  have hlarge : 1 < A := by nlinarith [Nat.mul_le_mul hbase hbase]
  have hpow (s : ℕ) (hs : s ∈ A.primeFactors) :
      (r : ZMod s) ^ (4 * n) = 1 ∧ (r : ZMod s) ^ (2 * n) ≠ 1 := by
    have horder := ((ppd_order (pow_pos hr.pos n) (by decide : 0 < 4)).mp
      ((four_factors (hr.pow (n := n))).mpr hs)).2
    rw [Nat.cast_pow] at horder
    have htest := (order_two_pow ((r : ZMod s) ^ n) 1).mp horder
    simpa only [← pow_mul, Nat.mul_comm n, Nat.reducePow, Nat.reduceAdd] using htest
  have hfull : L ∣ 4 * n :=
    Finset.lcm_dvd fun s hs => orderOf_dvd_iff_pow_eq_one.mpr (hpow s hs).1
  have hlocal {s : ℕ} (hs : s ∈ A.primeFactors) : (r : ZMod s) ^ L = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hs)
  -- An even quotient would make r^(2*n) equal to one at a primitive prime.
  obtain ⟨t, ht⟩ := hfull
  have hot : Odd t := by
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd hlarge.ne'
    have hm := hs.mem_primeFactors hd hodd.pos.ne'
    have he : 2 * n = L * j := by rw [hj, Nat.mul_add] at ht; omega
    exact (hpow s hm).2 (by rw [he, pow_mul, hlocal hm, one_pow])
  have h4 : 4 ∣ L := by
    have hc : Nat.Coprime 4 t := (Nat.prime_two.coprime_iff_not_dvd.mpr hot.not_two_dvd_nat).pow_left 2
    exact hc.dvd_of_dvd_mul_right (ht ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4
  have hnt : n = d * t := by rw [hd, Nat.mul_assoc] at ht; omega
  have hdpos : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hnt; omega
  let x := r ^ (2 * d)
  have hx : 6 ≤ x := by
    have hd1 : r ≤ r ^ d := le_self_pow (by omega) hdpos.ne'
    change 6 ≤ r ^ (2 * d)
    rw [Nat.mul_comm, pow_mul]
    nlinarith [Nat.mul_le_mul (hr3.trans hd1) (hr3.trans hd1)]
  have hbig : 2 * A = x ^ t + 1 := by
    rw [hA, hnt]
    simp only [x, ← pow_mul]
    ring_nf
  have ha : A ∣ x ^ t + 1 := hbig ▸ dvd_mul_left A 2
  -- Since t is odd and r^(4*d) is one locally, every prime of A divides x+1.
  have hcover (s : ℕ) (hs : s ∈ A.primeFactors) : s ∣ x + 1 := by
    have htop := (Nat.dvd_of_mem_primeFactors hs).trans ha
    have hp : (r : ZMod s) ^ (4 * d) = 1 := hd ▸ hlocal hs
    obtain ⟨u, hu⟩ := hot
    have he : (2 * d) * t = (4 * d) * u + 2 * d := by rw [hu]; ring
    rw [← ZMod.natCast_eq_zero_iff] at htop ⊢
    dsimp only [x] at htop ⊢
    push_cast at htop ⊢
    rwa [← pow_mul, he, pow_add, pow_mul (r : ZMod s) (4 * d) u, hp, one_pow, one_mul] at htop
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x) hot.pos) (supported_dvd hodd hot ha hcover)
  -- Lifting the exponent bounds A by (x+1)*t. Exponential growth forces t=1.
  have ht1 : t = 1 := by
    by_contra h
    have hgrowth := growth hx (show 2 ≤ t by have := hot.pos; omega)
    nlinarith
  simpa [ht1] using ht.symm

/-- Agreement at index four recovers the exponent of the partner from the
first prime power and the partner base alone. -/
theorem period_of_agreement {q r n : ℕ} (hq : Odd q) (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n)
    (same : ppd q 4 = ppd (r ^ n) 4) :
    ((q ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  have hs : ((q ^ 2 + 1) / 2).primeFactors = (((r ^ n) ^ 2 + 1) / 2).primeFactors := by
    ext s
    rw [← four_factors hq, ← four_factors hr.pow, same]
  rw [hs]
  exact period_pow hr hr3 hn

private lemma indexFactors_spec {q m s : ℕ} (hq : 1 < q) (hm : 0 < m) :
    s ∈ (q ^ m - 1).primeFactors.filter (fun l => ∀ i ∈ Finset.Ico 1 m, ¬ l ∣ q ^ i - 1) ↔
      s ∈ ppd q m := by
  have hn := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq hm.ne')
  simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hn,
    Finset.mem_Ico, ppd, Set.mem_ofPred_eq]
  tauto

/-- For a smaller odd prime, test each odd prime divisor of its predecessor
at the exponent recovered from index four. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → Odd q → ∀ r ∈ (q - 1).primeFactors,
    Odd r →
    let ord (s : ℕ) :=
      let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
      if h : D.Nonempty then D.min' h else 0
    let L (x : ℕ) := ((x ^ 2 + 1) / 2).primeFactors.lcm ord
    let b := L q / 4
    let factors (x m : ℕ) :=
      (x ^ m - 1).primeFactors.filter (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ x ^ i - 1)
    L (q ^ 2) = 2 * L q → q < r ^ b → q ∣ r ^ b - 1 →
    ∃ m ∈ Finset.Icc 3 10, factors q m ≠ factors (r ^ b) m

/-- The smaller prime power is a proper power of an odd prime. -/
def H2 : Prop := ∀ q : ℕ, IsPrimePow q → ¬ q.Prime → Odd q → ∀ r ∈ (q - 1).primeFactors,
    Odd r →
    let ord (s : ℕ) :=
      let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
      if h : D.Nonempty then D.min' h else 0
    let L (x : ℕ) := ((x ^ 2 + 1) / 2).primeFactors.lcm ord
    let b := L q / 4
    let factors (x m : ℕ) :=
      (x ^ m - 1).primeFactors.filter (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ x ^ i - 1)
    L (q ^ 2) = 2 * L q → q < r ^ b → q.minFac ∣ r ^ b - 1 →
    ∃ m ∈ Finset.Icc 3 10, factors q m ≠ factors (r ^ b) m

lemma ordered_case (primes : H1) (powers : H2) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hop : Odd p) (hor : Odd r) (ha : 0 < a) (hb : 0 < b)
    (hp' : p ∣ r ^ b - 1) (hr' : r ∣ p ^ a - 1) (hlt : p ^ a < r ^ b)
    (same : ∀ m, 3 ≤ m → m ≤ 10 → ppd (p ^ a) m = ppd (r ^ b) m) : False := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := hor.not_two_dvd_nat; omega
  let ord (s : ℕ) :=
    let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
    if h : D.Nonempty then D.min' h else 0
  let L (x : ℕ) := ((x ^ 2 + 1) / 2).primeFactors.lcm ord
  let factors (x m : ℕ) :=
    (x ^ m - 1).primeFactors.filter (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ x ^ i - 1)
  have hL (x : ℕ) : L x = ((x ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) :=
    Finset.lcm_congr rfl (fun _ hs => orderAt_eq r (Nat.prime_of_mem_primeFactors hs))
  have h4 : L (p ^ a) = 4 * b := (hL _).trans
    (period_of_agreement hop.pow hor hr3 hb (same 4 (by decide) (by decide)))
  have h8 := same 8 (by decide) (by decide)
  rw [eight_square (pow_pos hp.pos a), eight_square (pow_pos hr.pos b)] at h8
  rw [← pow_mul r b 2] at h8
  have h8' : L ((p ^ a) ^ 2) = 4 * (b * 2) := (hL _).trans
    (period_of_agreement hop.pow.pow hor hr3 (Nat.mul_pos hb (by decide)) h8)
  have hq := hp.one_lt.trans_le (le_self_pow hp.one_lt.le ha.ne')
  have hm := hr.mem_primeFactors hr' (by omega : p ^ a - 1 ≠ 0)
  let e := L (p ^ a) / 4
  have he : e = b := by simp [e, h4]
  have reduce : L ((p ^ a) ^ 2) = 2 * L (p ^ a) → p ^ a < r ^ e → p ∣ r ^ e - 1 →
      ∃ m ∈ Finset.Icc 3 10, factors (p ^ a) m ≠ factors (r ^ e) m := by
    by_cases hprime : (p ^ a).Prime
    · have hchar : p ^ a = p := hprime.minFac_eq.symm.trans (hp.pow_minFac ha.ne')
      intro hperiod hlt' hd
      exact primes _ hprime hop.pow r hm hor hperiod hlt' (hchar.dvd.trans hd)
    · intro hperiod hlt' hd
      exact powers _ (hp.isPrimePow.pow ha.ne') hprime hop.pow r hm hor hperiod hlt'
        (by simpa only [hp.pow_minFac ha.ne'] using hd)
  rw [he] at reduce
  obtain ⟨m, hm', hne⟩ := reduce (by omega) hlt hp'
  obtain ⟨hm3, hm10⟩ := Finset.mem_Icc.mp hm'
  apply hne
  ext s
  dsimp only [factors]
  rw [indexFactors_spec hq (by omega), indexFactors_spec (hq.trans hlt) (by omega),
    same m hm3 hm10]

theorem main : H1 → H2 → type_of% @OMA.S_mo_134257.main := by
  intro primes powers p r a b hp hr hop hor ha hb hp' hr' same
  have hne : p ^ a ≠ r ^ b := by
    intro h
    have hpos := pow_pos hr.pos b
    have hd : r ∣ r ^ b - 1 := h ▸ hr'
    have hrpow : r ∣ r ^ b := dvd_pow_self r hb.ne'
    have hsum : r ∣ (r ^ b - 1) + 1 := by rwa [Nat.sub_add_cancel hpos]
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hsum)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered_case primes powers hp hr hop hor ha hb hp' hr' h same
  · exact ordered_case primes powers hr hp hor hop hb ha hr' hp' h (fun m hm hn => (same m hm hn).symm)

end OMA.R_mo_134257_R1
