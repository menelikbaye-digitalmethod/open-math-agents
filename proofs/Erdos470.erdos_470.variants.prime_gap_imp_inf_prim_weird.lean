import FormalConjectures.ErdosProblems.«470»

-- Credit: @samuelkahessay (shorter proof; original credited in git history)

/-!
# Primitive weird numbers from short prime gaps

We use Theorem 1 of G. Melfi, *On the conditional infiniteness of primitive weird
numbers*, J. Number Theory 147 (2015), 508–514. For primes p = X − a and q = X + b
near X = 2^(k+2), the inequalities b + 3 < a and a(a + b) < X force the abundance
of 2^k p q into a gap between possible divisor sums.

Taking X = 4L² with L a power of two, the prime-gap assumption supplies a prime
just above X − L and one just above X. These satisfy Melfi's inequalities.
-/

namespace OMAMelfiGap

open Finset

-- The divisors of 2^k sum to 2^(k+1) - 1.
lemma sum_divisors_two_pow (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d + 1 = 2 ^ (k + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1 : ℕ) (k + 1)

lemma coprime_two_pow_of_prime {k r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : Nat.Coprime (2 ^ k) r :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))

-- sigma(2^k * r) for an odd prime r.
lemma sum_divisors_two_pow_mul_prime (k r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ d ∈ (2 ^ k * r).divisors, d + (r + 1) = 2 ^ (k + 1) * (r + 1) := by
  rw [Nat.Coprime.sum_divisors_mul (coprime_two_pow_of_prime hr hr2), Nat.Prime.sum_divisors hr]
  have h := sum_divisors_two_pow k
  rw [← h]
  ring

-- sigma(2^k * p * q) for distinct odd primes p, q.
lemma sum_divisors_two_pow_mul_mul (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ d ∈ (2 ^ k * p * q).divisors, d + (p + 1) * (q + 1) = 2 ^ (k + 1) * ((p + 1) * (q + 1)) := by
  have hcop1 : Nat.Coprime (2 ^ k) (p * q) :=
    Nat.Coprime.mul_right (coprime_two_pow_of_prime hp hp2) (coprime_two_pow_of_prime hq hq2)
  have hcop2 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [mul_assoc, Nat.Coprime.sum_divisors_mul hcop1, Nat.Coprime.sum_divisors_mul hcop2,
    Nat.Prime.sum_divisors hp, Nat.Prime.sum_divisors hq]
  have h := sum_divisors_two_pow k
  rw [← h]
  ring

-- 2^k * r is not abundant when r is an odd prime with 2^(k+1) <= r + 1.
lemma not_abundant_two_pow_mul_prime (k r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (hbig : 2 ^ (k + 1) ≤ r + 1) : ¬ (2 ^ k * r).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, not_lt]
  have h := sum_divisors_two_pow_mul_prime k r hr hr2
  have h2 : 2 * (2 ^ k * r) = 2 ^ (k + 1) * r := by ring
  rw [h2]
  nlinarith

-- 2^j * p * q is not abundant when p, q are distinct odd primes, both at least 2^(j+2).
lemma not_abundant_two_pow_mul_mul (j p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hpbig : 2 ^ (j + 2) ≤ p) (hqbig : 2 ^ (j + 2) ≤ q) :
    ¬ (2 ^ j * p * q).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, not_lt]
  have h := sum_divisors_two_pow_mul_mul j p q hp hq hp2 hq2 hpq
  set m := 2 ^ (j + 1) with hm
  have h2 : 2 * (2 ^ j * p * q) = m * (p * q) := by rw [hm]; ring
  have h4 : 2 ^ (j + 2) = 2 * m := by rw [hm]; ring
  rw [h2]
  obtain ⟨u, rfl⟩ : ∃ u, p = 2 * m + u := ⟨p - 2 * m, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, q = 2 * m + v := ⟨q - 2 * m, by omega⟩
  nlinarith [Nat.zero_le (u * v), Nat.zero_le (m * u), Nat.zero_le (m * v), Nat.zero_le m]

-- A proper divisor of 2^k * p * q divides one of the three maximal proper divisors.
lemma dvd_cases (k p q d : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hd : d ∈ (2 ^ k * p * q).properDivisors) :
    d ∣ 2 ^ (k - 1) * p * q ∨ d ∣ 2 ^ k * q ∨ d ∣ 2 ^ k * p := by
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨e, he⟩, hlt⟩ := hd
  have he1 : e ≠ 1 := by rintro rfl; simp_all
  obtain ⟨r, hr, e', rfl⟩ := Nat.exists_prime_and_dvd he1
  have hrd : r * d ∣ 2 ^ k * p * q := ⟨e', by rw [he]; ring⟩
  have hrn := (dvd_mul_right r d).trans hrd
  rcases hr.dvd_mul.mp hrn with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      have hk' : k = (k - 1) + 1 := by omega
      apply Or.inl
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      conv at hrd => rhs; rw [hk', pow_succ']
      simpa only [mul_assoc] using hrd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
      exact Or.inr (Or.inl (Nat.dvd_of_mul_dvd_mul_left hr.pos (by convert hrd using 1; ring)))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    exact Or.inr (Or.inr (Nat.dvd_of_mul_dvd_mul_left hr.pos (by convert hrd using 1; ring)))

-- Split off the multiples of a prime. Every remaining divisor already divides n.
lemma split_prime {n r : ℕ} (hr : r.Prime) {t : Finset ℕ}
    (ht : t ⊆ (n * r).divisors) :
    ∃ s ⊆ n.divisors, ∃ b : ℕ, ∑ d ∈ t, d = ∑ d ∈ s, d + r * b := by
  obtain ⟨b, hb⟩ : r ∣ ∑ d ∈ t.filter (r ∣ ·), d :=
    Finset.dvd_sum fun d hd => (Finset.mem_filter.mp hd).2
  refine ⟨t.filter (¬ r ∣ ·), ?_, b, ?_⟩
  · intro d hd
    obtain ⟨hdt, hrd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp (ht hdt)
    exact Nat.mem_divisors.mpr ⟨(hr.coprime_iff_not_dvd.mpr hrd).symm.dvd_of_dvd_mul_right hdn,
      left_ne_zero_of_mul hn⟩
  · rw [← hb, add_comm, Finset.sum_filter_add_sum_filter_not]

-- The abundance lies strictly between two consecutive blocks of divisor sums.
lemma gap (M p q b c A0 B C : ℕ) (hpa : p + (b + 4 + 2 * c) = 2 * M) (hqb : q = 2 * M + b)
    (hA0 : A0 + 1 ≤ M) (hsize : (b + 4 + 2 * c) * ((b + 4 + 2 * c) + b) < 2 * M)
    (heq : A0 + p * B + q * C = M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1)) : False := by
  have hpq : p ≤ q := by omega
  rcases Nat.lt_or_ge c (B + C) with h | h
  swap
  · have h1 : p * B ≤ q * B := Nat.mul_le_mul_right B hpq
    have h2 : q * (B + C) ≤ q * c := Nat.mul_le_mul_left q h
    subst hqb
    nlinarith
  · have h1 : p * C ≤ q * C := Nat.mul_le_mul_right C hpq
    have h2 : p * (c + 1) ≤ p * (B + C) := Nat.mul_le_mul_left p h
    have e : p * (c + 1) + (b + 4 + 2 * c) * (c + 1) = 2 * M * (c + 1) := by
      rw [← hpa]; ring
    nlinarith

-- Melfi's criterion, with the offsets expressed without truncated subtraction.
theorem melfi (k a b p q : ℕ) (hpa : p + a = 2 ^ (k + 2)) (hqb : q = 2 ^ (k + 2) + b)
    (hab : b + 3 < a) (hsize : a * (a + b) < 2 ^ (k + 2)) (hp : p.Prime) (hq : q.Prime) :
    Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  set M := 2 ^ (k + 1) with hM
  have hX : 2 ^ (k + 2) = 2 * M := by rw [hM]; ring
  rw [hX] at hpa hqb hsize
  have hM2 : 2 ≤ M := by rw [hM]; exact Nat.le_self_pow (by omega) 2
  have ha : a < M := by by_contra! h; nlinarith
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hM
    omega
  have hpM : M < p := by omega
  have hqM : 2 * M ≤ q := by omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpq : p ≠ q := by omega
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
  obtain ⟨c, rfl⟩ : ∃ c, a = b + 4 + 2 * c := ⟨(a - b - 4) / 2, by omega⟩
  have hσ := sum_divisors_two_pow_mul_mul k p q hp hq hp2 hq2 hpq
  rw [← hM] at hσ
  have h2n : 2 * (2 ^ k * p * q) = M * (p * q) := by rw [hM]; ring
  -- the key identity: (p + 1)(q + 1) + abundance = M (p + q + 1)
  have key : (p + 1) * (q + 1) + (M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1)) =
      M * (p + q + 1) := by
    rw [hqb]
    linear_combination (norm := ring_nf) (M + b + 1) * hpa
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- abundant
    rw [Nat.abundant_iff_sum_divisors, h2n]
    nlinarith
  · -- not pseudoperfect
    rintro ⟨-, s, hs, hsum⟩
    have hsd := Finset.sum_sdiff hs (f := fun x => x)
    have hpd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ k * p * q)
    set T := ∑ x ∈ (2 ^ k * p * q).properDivisors \ s, x with hT
    -- T + 2n = sigma(n), so T is the abundance
    have hTeq : T = M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1) := by
      nlinarith
    have htsub : (2 ^ k * p * q).properDivisors \ s ⊆ (2 ^ k * p * q).divisors :=
      (Finset.sdiff_subset).trans (Nat.properDivisors_subset_divisors)
    obtain ⟨u, hu, C, hC⟩ := split_prime hq htsub
    obtain ⟨v, hv, B, hB⟩ := split_prime hp hu
    apply gap M p q b c (∑ d ∈ v, d) B C hpa hqb _ hsize
    · rw [← hTeq, hT, hC, hB]
    · have := sum_divisors_two_pow k
      have := Finset.sum_le_sum_of_subset (f := fun d => d) hv
      omega
  · -- primitive: every proper divisor is non-abundant
    intro d hd hw
    have hab := hw.1
    rcases dvd_cases k p q d hk hp hq hd with h | h | h
    · have hk' : k - 1 + 2 = k + 1 := by omega
      have hnot := not_abundant_two_pow_mul_mul (k - 1) p q hp hq hp2 hq2 hpq
        (by rw [hk', ← hM]; omega) (by rw [hk', ← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h
        (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero))
    · have hnot := not_abundant_two_pow_mul_prime k q hq hq2 (by rw [← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h (Nat.mul_ne_zero (by positivity) hq.ne_zero))
    · have hnot := not_abundant_two_pow_mul_prime k p hp hp2 (by rw [← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h (Nat.mul_ne_zero (by positivity) hp.ne_zero))

-- From the gap hypothesis: every large Y has a prime r with Y < r and 100 (r - Y)^2 < Y.
lemma next_prime_close
    (h : ∀ᶠ n in Filter.atTop, (primeGap n : ℝ) < √ ((Nat.nth Nat.Prime n : ℕ) : ℝ) / 10) :
    ∃ N1 : ℕ, ∀ Y : ℕ, N1 ≤ Y → ∃ r, r.Prime ∧ Y < r ∧ 100 * (r - Y) ^ 2 < Y := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h
  have hinf := Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth Nat.Prime N0, fun Y hY => ?_⟩
  have hcount : N0 < Nat.count Nat.Prime (Y + 1) :=
    (Nat.lt_nth_iff_count_lt (p := Nat.Prime) hinf).2 (by omega)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.count Nat.Prime (Y + 1) ≠ 0 by omega)
  have hlow : Nat.nth Nat.Prime n < Y + 1 := (Nat.lt_nth_iff_count_lt (p := Nat.Prime) hinf).1 (by omega)
  have hhigh : Y + 1 ≤ Nat.nth Nat.Prime (n + 1) := (Nat.count_le_iff_le_nth (p := Nat.Prime) hinf).1 hn.le
  have hgap := hN0 n (by omega)
  have hs : (10 * (primeGap n : ℝ)) ^ 2 < (Nat.nth Nat.Prime n : ℝ) :=
    (Real.lt_sqrt (by positivity)).1 (by linarith)
  have bound : (10 * primeGap n) ^ 2 < Nat.nth Nat.Prime n := by exact_mod_cast hs
  refine ⟨_, Nat.prime_nth_prime (n + 1), hhigh, ?_⟩
  have hle : Nat.nth Nat.Prime (n + 1) - Y ≤ primeGap n := by unfold primeGap; omega
  calc 100 * (Nat.nth Nat.Prime (n + 1) - Y) ^ 2
      = (10 * (Nat.nth Nat.Prime (n + 1) - Y)) ^ 2 := by ring
    _ ≤ (10 * primeGap n) ^ 2 := by gcongr
    _ < Y := lt_of_lt_of_le bound (by omega)

theorem gap_imp_infinite
    (h : ∀ᶠ n in Filter.atTop, (primeGap n : ℝ) < √ ((Nat.nth Nat.Prime n : ℕ) : ℝ) / 10) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  obtain ⟨N1, hN1⟩ := next_prime_close h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set j := B + N1 + 3 with hj
  set L := 2 ^ j with hL
  have hjL : j < L := Nat.lt_two_pow_self
  have hL8 : 8 ≤ L := by
    rw [hL]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : 2 ^ (2 * j + 2) = 4 * L ^ 2 := by rw [hL]; ring
  have hLL : L ≤ L ^ 2 := by nlinarith
  have near (Y : ℕ) (hlo : N1 ≤ Y) (hhi : Y ≤ 4 * L ^ 2) :
      ∃ r, r.Prime ∧ Y < r ∧ 5 * (r - Y) < L := by
    obtain ⟨r, hr, hYr, hdist⟩ := hN1 Y hlo
    refine ⟨r, hr, hYr, ?_⟩
    by_contra! hfar
    nlinarith [Nat.pow_le_pow_left hfar 2]
  obtain ⟨q, hq, hXq, h5b⟩ := near (4 * L ^ 2) (by omega) le_rfl
  obtain ⟨r, hr, hYr, h5t⟩ := near (4 * L ^ 2 - L) (by omega) (Nat.sub_le _ _)
  set a := 4 * L ^ 2 - r
  set b := q - 4 * L ^ 2
  have hab : b + 3 < a := by omega
  have hsize : a * (a + b) < 4 * L ^ 2 := by
    calc a * (a + b) ≤ L * (2 * L) := Nat.mul_le_mul (by omega) (by omega)
      _ < 4 * L ^ 2 := by nlinarith
  have hpw := melfi (2 * j) a b r q (by rw [hX]; omega) (by rw [hX]; omega)
    hab (hX.symm ▸ hsize) hr hq
  have hle := hB hpw
  have hbig : 2 ^ (2 * j) ≤ 2 ^ (2 * j) * r * q :=
    (Nat.le_mul_of_pos_right _ hr.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)
  have hjj : 2 * j < 2 ^ (2 * j) := Nat.lt_two_pow_self
  omega

end OMAMelfiGap

theorem OMA.solution : type_of% @Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird :=
  OMAMelfiGap.gap_imp_infinite
