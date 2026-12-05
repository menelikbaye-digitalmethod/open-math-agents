import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2

/-!
# Large odd prime divisors outside the seed

Write `a = v₂(n)` and `S = (2^a + 1).primeFactors`. For every fixed positive
integer `C`, all sufficiently large exponents in this branch force an odd
prime `p ∣ n` outside `S` with `p > C*a`. Thus two linear upper bounds for
primes outside `S`, one for exponent one and one for repeated primes,
would imply the requested uniform bound on `a`.

Taking two-adic valuations of the unitary balance gives total weight
`a + 1`. Each seed prime costs one unit, and the seed has at most `a/4`
prime factors. For a finite set of primes up to `x`, their total weight
is at most `k*π(x) + (x+1)/2^k` for every `k`. The second term bounds
the valuation of a factorial after removing the first `k` powers of two
from each `p+1`. Chebyshev's bound then makes the total weight of primes
up to `C*a` too small for large `a`.

The product formula is due to Subbarao and Warren (1966), formalized in
reduction R1 by @adammcarter. The valuation identity follows @SulkBash
(R1.H2.R2.H3.R2.H1), and the prime-power parity lemmas follow @Dolcruz
(R4.H2.R1). The cutoff for sums of `v₂(p+1)` and its use with Chebyshev's estimate
were formalized by @Acelogic in R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R2.H1.R1.
Here the cutoff is applied after removing every prime divisor of the seed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2_H1_R2

open Finset Filter

/-- Chebyshev's upper bound gives arbitrary saving over a linear prime count. -/
private lemma sparse_primes (L : ℕ) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → L * x.primeCounting ≤ x := by
  have hπ := (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one).filter_mono
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((L : ℝ) * (Real.log 4 + 1))
  apply eventually_atTop.mp
  filter_upwards [hπ, hlog, eventually_ge_atTop 2] with x hx hL hx2
  change ((⌊(x : ℝ)⌋₊).primeCounting : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x at hx
  rw [Nat.floor_natCast] at hx
  change (L : ℝ) * (Real.log 4 + 1) ≤ Real.log x at hL
  have hpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have h := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L : 0 ≤ (L : ℝ))
  have hbound : (L : ℝ) * x.primeCounting ≤ x := calc
    (L : ℝ) * x.primeCounting ≤ L * ((Real.log 4 + 1) * x / Real.log x) := h
    _ = (L * (Real.log 4 + 1)) * x / Real.log x := by ring
    _ ≤ x := (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg x))
  exact_mod_cast hbound

/-- Strip off the first k powers of two from each p+1. The surviving
quotients are distinct positive integers at most (x+1)/2^k. Their product
divides the factorial of that bound. -/
private lemma small_prime_weight (P : Finset ℕ) (x k : ℕ) (hP : P ⊆ x.primesLE) :
    ∑ p ∈ P, (p + 1).factorization 2 ≤ k * x.primeCounting + (x + 1) / 2 ^ k := by
  let D := 2 ^ k
  let T := P.filter (fun p => D ∣ p + 1)
  let Q := T.image (fun p => (p + 1) / D)
  let m := (x + 1) / D
  have hD : 0 < D := pow_pos (by decide) _
  have hT {p : ℕ} (hp : p ∈ T) : D * ((p + 1) / D) = p + 1 :=
    Nat.mul_div_cancel' (mem_filter.mp hp).2
  have hinj : Set.InjOn (fun p : ℕ => (p + 1) / D) T := by
    intro p hp q hq heq
    change (p + 1) / D = (q + 1) / D at heq
    have h := congrArg (D * ·) heq
    rw [hT hp, hT hq] at h
    omega
  have hQ : Q ⊆ Ico 1 (m + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpx := Nat.le_of_mem_primesLE (hP (mem_filter.mp hp).1)
    have hpos := Nat.le_of_dvd (Nat.succ_pos p) (mem_filter.mp hp).2
    exact mem_Ico.mpr ⟨Nat.div_pos hpos hD, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  have hsum : ∑ q ∈ Q, q.factorization 2 ≤ m := calc
    _ ≤ ∑ q ∈ Ico 1 (m + 1), q.factorization 2 := sum_le_sum_of_subset hQ
    _ = m.factorial.factorization 2 := by
      rw [← Finset.prod_Ico_id_eq_factorial m, Nat.factorization_prod_apply]
      exact fun q hq => by have := (mem_Ico.mp hq).1; omega
    _ ≤ m := by simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two m
  have hpart (p : ℕ) (hp : p ∈ P) :
      (p + 1).factorization 2 ≤ k + if p ∈ T then ((p + 1) / D).factorization 2 else 0 := by
    split_ifs with ht
    · have hqpos := (mem_Ico.mp (hQ (mem_image_of_mem _ ht))).1
      have h := congrArg (fun z : ℕ => z.factorization 2) (hT ht).symm
      change (p + 1).factorization 2 = (D * ((p + 1) / D)).factorization 2 at h
      rw [Nat.factorization_mul hD.ne' (by omega), Finsupp.add_apply] at h
      simpa only [D, Nat.factorization_pow_self Nat.prime_two] using h.le
    · have hd : ¬ D ∣ p + 1 := fun hd => ht (mem_filter.mpr ⟨hp, hd⟩)
      have : ¬ k ≤ (p + 1).factorization 2 :=
        mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := p + 1) (by omega)).mpr hd
      omega
  have hsub : T ⊆ P := filter_subset _ _
  calc
    _ ≤ ∑ p ∈ P, (k + if p ∈ T then ((p + 1) / D).factorization 2 else 0) :=
      sum_le_sum hpart
    _ = P.card * k + ∑ q ∈ Q, q.factorization 2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hsub]
      dsimp only [Q]
      rw [sum_image hinj]
      rfl
    _ ≤ _ := by
      have hc : P.card ≤ x.primeCounting := by simpa using card_le_card hP
      simpa [mul_comm, m, D] using Nat.add_le_add (Nat.mul_le_mul_right k hc) hsum


/-- The valuation calculation in the unitary balance, following @SulkBash
(R1.H2.R2.H3.R2.H1) and the product formula of Subbarao and Warren. -/
private theorem v2_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply',
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hfac
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at hfac
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : 0 < n.factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2)
      have h2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos.ne'
      generalize 2 ^ n.factorization 2 = w at h2d ⊢
      omega
    rw [hodd] at hfac
    omega
  · rw [Finset.erase_eq_of_notMem h2]
    have : n.factorization 2 = 0 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact padicValNat.eq_zero_of_not_dvd (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩))
    omega

/- The even- and odd-exponent calculations below are from @Dolcruz,
Erdos1052.erdos_1052.R4.H2.R1. -/
private lemma two_val_one_add_odd_pow_even {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hmod4 : ∀ j : ℕ, (2 * t + 1) ^ (j + j) % 4 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hstep : (2 * t + 1) ^ (j + 1 + (j + 1)) =
          (2 * t + 1) ^ (j + j) * (4 * (t * t + t) + 1) := by ring
      rw [hstep, Nat.mul_mod, ih]
      omega
  have h1mod4 : (1 + (2 * t + 1) ^ (m + m)) % 4 = 2 := by
    have := hmod4 m
    omega
  have hne : 1 + (2 * t + 1) ^ (m + m) ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have hge1 : 1 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt2 : ¬ 2 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 := fun h =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

private lemma one_add_pow_odd_eq_mul_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ 1 + q ^ e = (1 + q) * t := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨r, rfl⟩ := hq
  induction m with
  | zero =>
    exact ⟨1, ⟨0, by ring⟩, by ring⟩
  | succ m ih =>
    obtain ⟨t, ⟨k, rfl⟩, ht⟩ := ih
    refine ⟨(2 * k + 1) + (2 * r + 1) ^ (2 * m + 1) * (2 * r), ?_, ?_⟩
    · exact ⟨k + (2 * r + 1) ^ (2 * m + 1) * r, by ring⟩
    · have hid :
          1 + (2 * r + 1) ^ (2 * (m + 1) + 1) =
            (1 + (2 * r + 1) ^ (2 * m + 1)) +
              (1 + (2 * r + 1)) * ((2 * r + 1) ^ (2 * m + 1) * (2 * r)) := by ring
      rw [hid, ht]
      ring

private lemma two_val_one_add_odd_pow_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1 + q) ∣ 1 + q ^ e ∧ (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨t, ht_odd, ht_eq⟩ := one_add_pow_odd_eq_mul_odd hq he
  refine ⟨⟨t, ht_eq⟩, ?_⟩
  have hq0 : 1 + q ≠ 0 := by omega
  have ht0 : t ≠ 0 := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  have ht2 : ¬ 2 ∣ t := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  rw [ht_eq, Nat.factorization_mul hq0 ht0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ht2, add_zero]

private lemma shift_weight_le (p e : ℕ) (hp : Odd p) :
    (1 + p ^ e).factorization 2 ≤ (p + 1).factorization 2 := by
  rcases Nat.even_or_odd e with h | h
  · rw [two_val_one_add_odd_pow_even hp h]
    exact (Nat.prime_two.dvd_iff_one_le_factorization (n := p + 1) (by omega)).mp hp.add_one.two_dvd
  · simpa [add_comm] using (two_val_one_add_odd_pow_odd hp h).2.le

/-- The seed has at most a/4 distinct primes. Each is at least 17. -/
private lemma seed_count {a : ℕ} (ha : 1 ≤ a)
    (hmod : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1) :
    4 * (2 ^ a + 1).primeFactors.card ≤ a := by
  let S := (2 ^ a + 1).primeFactors
  have hlow (q : ℕ) (hq : q ∈ S) : 16 ≤ q := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have h₁ := hp.two_le
    have h₂ := hmod q hp (Nat.dvd_of_mem_primeFactors hq)
    have h₃ : q ≠ 9 := by rintro rfl; norm_num at hp
    omega
  have h : 2 ^ (4 * S.card) < 2 ^ (a + 1) := calc
    2 ^ (4 * S.card) = ∏ _q ∈ S, 16 := by rw [pow_mul]; simp
    _ ≤ ∏ q ∈ S, q := prod_le_prod' hlow
    _ ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
    _ < 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_lt_pow (by omega : a ≠ 0) (by decide : 1 < 2)
      omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

/-- Every seed prime costs at most one power of two. All other contributions
can be bounded using p+1 independently of the exponent of p in n. -/
private lemma offseed_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1)
    (hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2) :
    let S := (2 ^ padicValNat 2 n + 1).primeFactors
    padicValNat 2 n + 1 ≤ S.card + ∑ p ∈ n.primeFactors.erase 2 \ S, (p + 1).factorization 2 := by
  dsimp only
  let S := (2 ^ padicValNat 2 n + 1).primeFactors
  let U := n.primeFactors.erase 2
  let w := fun p : ℕ => (p + 1).factorization 2
  have hseed : ∑ q ∈ S, w q ≤ S.card := calc
    _ ≤ ∑ _q ∈ S, 1 := by
      apply sum_le_sum
      intro q hq
      have hq8 := hmod q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
      have h4 : ¬ 2 ^ 2 ∣ q + 1 := by norm_num; omega
      have : ¬ 2 ≤ (q + 1).factorization 2 :=
        mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := q + 1) (by omega)).mpr h4
      dsimp [w]
      omega
    _ = _ := by simp
  calc
    _ = ∑ p ∈ U, (1 + p ^ n.factorization p).factorization 2 := v2_sum hn
    _ ≤ ∑ p ∈ U, w p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hne, hmem⟩ := mem_erase.mp hp
      exact shift_weight_le _ _ ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne)
    _ = (∑ p ∈ S, w p) + ∑ p ∈ U \ S, w p := by
      rw [add_comm, sum_sdiff hsub]
    _ ≤ _ := Nat.add_le_add_right hseed _


/-- For each fixed C, a linear upper bound C*a on every odd prime outside
the seed forces a bounded exponent. Equivalently, above a threshold depending
only on C, some prime outside the seed exceeds C*a. -/
theorem bounded_of_offseed_linear_cap (C : ℕ) (hC : 1 ≤ C) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := padicValNat 2 n
      1 ≤ a →
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1) →
      (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2 →
      (∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ a + 1 → p ≤ C * a) →
      a ≤ A := by
  let k := 8 * C
  obtain ⟨A, hA⟩ := sparse_primes (C * (4 * k))
  refine ⟨A, ?_⟩
  intro n hn a ha hmod hsub hcap
  by_contra! hlarge
  let x := C * a
  let S := (2 ^ a + 1).primeFactors
  let P := n.primeFactors.erase 2 \ S
  have hax : a ≤ x := by dsimp [x]; simpa using Nat.mul_le_mul_right a hC
  have hP : P ⊆ x.primesLE := by
    intro p hp
    obtain ⟨hpn, hps⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hpn)
    have hd : ¬ p ∣ 2 ^ a + 1 := fun h => hps (Nat.mem_primeFactors.mpr ⟨hpr, h, by positivity⟩)
    exact Nat.mem_primesLE.mpr ⟨hcap p hpn hd, hpr⟩
  have hsmall : 4 * (k * x.primeCounting) ≤ a := by
    have h := hA x (le_trans (Nat.le_of_lt hlarge) hax)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C by omega)
    simpa only [x, Nat.mul_assoc] using h
  have htail : 4 * ((x + 1) / 2 ^ k) ≤ a := by
    have hden : 4 * C + 1 ≤ 2 ^ k := by
      have hg : k < 2 ^ k := Nat.lt_two_pow_self
      have : 4 * C ≤ k := by dsimp [k]; omega
      omega
    have hd := Nat.div_mul_le_self (x + 1) (2 ^ k)
    by_contra! bad
    have lower := Nat.mul_le_mul_left ((x + 1) / 2 ^ k) hden
    have hpos : 0 < (x + 1) / 2 ^ k := by omega
    dsimp only [x] at hd lower hpos bad
    nlinarith [Nat.mul_le_mul_left C (show a + 1 ≤ 4 * ((C * a + 1) / 2 ^ k) by omega)]
  have hprime := small_prime_weight P x k hP
  have hledger := offseed_budget hn hmod hsub
  change a + 1 ≤ S.card + ∑ p ∈ P, (p + 1).factorization 2 at hledger
  have hseed : 4 * S.card ≤ a := seed_count ha hmod
  omega

/-- A uniform linear upper bound on odd primes outside the seed that occur
to the first power in n. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → 1 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 0 →
    ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ padicValNat 2 n + 1 →
      n.factorization p = 1 → p ≤ C * padicValNat 2 n

/-- A uniform linear upper bound on odd primes outside the seed that occur
at least twice in n. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → 1 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 0 →
    ∀ p ∈ n.primeFactors.erase 2, ¬ p ∣ 2 ^ padicValNat 2 n + 1 →
      2 ≤ n.factorization p → p ≤ C * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2.H1 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  let C := max C₁ C₂ + 1
  obtain ⟨A, hA⟩ := bounded_of_offseed_linear_cap C (by dsimp [C]; omega)
  refine ⟨A, ?_⟩
  intro n hn hsq ha _ _ _ hmod _ hsub _ _ h8
  apply hA n hn ha hmod hsub
  intro p hp hd
  have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))
  by_cases he : n.factorization p = 1
  · exact (h₁ n hn hsq ha h8 p hp hd he).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  · exact (h₂ n hn hsq ha h8 p hp hd (by omega)).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2_H1_R2
