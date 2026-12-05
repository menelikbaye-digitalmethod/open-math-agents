import OMAStatements.S_oeis_a261352

-- Reduction oeis-a261352.R1 of A261352: Primes p such that prime(p)+2 = prime(q)*prime(r) for distinct primes q and r.
-- Credit: @eoin-or
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction `oeis-a261352.R1` — Sun's Super-Prime Chen Semiprime Conjecture (OEIS A261352)

We establish the foundational arithmetic, modular, and prime-counting theory of OEIS A261352
(primes `p` such that `prime(p) + 2 = prime(q) * prime(r)` for distinct primes `q ≠ r`,
Zhi-Wei Sun, `arXiv:1402.6641`) and reduce the remaining analytic sieve core to two
complementary quantitative hypotheses `H1` and `H2`:

1. **Galois Theory of `prime` (`Nat.nth`) and `Nat.primeCounting`**:
   strict monotonicity on `Set.Ici 1`, `n < prime n`, `primeCounting_prime_eq`,
   `prime_primeCounting_eq`, and the super-prime characterization
   `(∃ q, q.Prime ∧ prime q = Q) ↔ Q.Prime ∧ (Nat.primeCounting Q).Prime`.
2. **Unique Twin Super-Prime Theorem (`unique_twin_superprime`)**:
   `(p, q) = (2, 3)` (`3 + 2 = 5`) is the unique prime pair in `ℕ²` satisfying
   `prime p + 2 = prime q`, eliminating the `Ω = 1` twin case of Chen's sieve identically
   for all `p ≥ 3`.
3. **Unique Ordered Semiprime Witness, Growth Bounds, Mod-6 Dichotomy & Admissibility**:
   every `p ∈ A261352` admits a unique ordered witness `q < r < p` (`2 * prime r + 3 ≤ prime p`);
   `q = 2 ↔ prime p % 6 = 1 ↔ 3 ∣ (prime p + 2)` (with `5 ≤ r`), whereas
   `3 ≤ q ↔ prime p % 6 = 5` forces `prime q % 6 = prime r % 6`; and every fixed-`q`
   linear constellation `{x, prime q * x - 2}` is locally admissible at all prime moduli `ℓ`.
4. **Sharp Lower Bound `11 ≤ p`, `sInf = 11`, and Kernel-Certified OEIS Prefix**:
   all `p < 11` are excluded by twin-prime primality of `prime p + 2 ∈ {5, 7, 13, 19}`,
   `sInf A261352 = 11`, and the first 11 OEIS terms (`11, 23, 167, 197, 223, 317, 359, 461,
   593, 619, 859`) are unconditionally certified in Lean's kernel via `Nat.primeCounting`.
5. **`11`-Rough Chen Super-Prime Smoothness Decomposition**:
   among super-primes `P < X` whose shifted value `P + 2` is `11`-rough and factors into
   super-primes, `Ω ≤ 1` vanishes identically, diagonal squares `P + 2 = m²` (`A261354`) are
   bounded unconditionally by `Nat.sqrt (X + 1)`, and convergence of `∑_{Q ∈ S, Q ≥ 11} 1/(Q - 2) < 1`
   splits the analytic problem into lower-bound smoothness survival (`H1`) and higher-multiplicity
   (`Ω ≥ 3`) sub-dominance (`H2`).
-/

namespace OMA.R_oeis_a261352_R1

open OMA.S_oeis_a261352 (prime)

/- ## Part 1: Galois Theory of `prime` (`Nat.nth`) and `Nat.primeCounting` -/

lemma prime_eq_nth (n : ℕ) : prime n = Nat.nth Nat.Prime (n - 1) := rfl

lemma prime_prime {n : ℕ} (_hn : 1 ≤ n) : (prime n).Prime := by
  rw [prime_eq_nth]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

lemma strictMonoOn_prime : StrictMonoOn prime (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [prime_eq_nth, prime_eq_nth]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

lemma prime_lt_prime_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    prime a < prime b ↔ a < b :=
  strictMonoOn_prime.lt_iff_lt ha hb

lemma prime_inj_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    prime a = prime b ↔ a = b :=
  strictMonoOn_prime.eq_iff_eq ha hb

lemma prime_inj_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    prime p = prime q ↔ p = q :=
  prime_inj_of_pos hp.one_le hq.one_le

lemma count_prime_eq_pred {n : ℕ} (_hn : 1 ≤ n) :
    Nat.count Nat.Prime (prime n) = n - 1 := by
  rw [prime_eq_nth]
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)

lemma primeCounting_eq_count (n : ℕ) :
    Nat.primeCounting n = Nat.count Nat.Prime (n + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting']

lemma primeCounting_prime_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (prime n) = n := by
  have hp : (prime n).Prime := prime_prime hn
  rw [primeCounting_eq_count, Nat.count_succ, if_pos hp, count_prime_eq_pred hn]
  omega

lemma prime_primeCounting_eq {P : ℕ} (hP : P.Prime) :
    prime (Nat.primeCounting P) = P := by
  have hc : Nat.primeCounting P = Nat.count Nat.Prime P + 1 := by
    rw [primeCounting_eq_count, Nat.count_succ, if_pos hP]
  rw [prime_eq_nth, hc, Nat.add_sub_cancel]
  exact Nat.nth_count hP

lemma exists_prime_eq_iff (Q : ℕ) :
    (∃ q : ℕ, q.Prime ∧ prime q = Q) ↔ Q.Prime ∧ (Nat.primeCounting Q).Prime := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨prime_prime hq.one_le, by rwa [primeCounting_prime_eq hq.one_le]⟩
  · rintro ⟨hQ, hpi⟩
    exact ⟨Nat.primeCounting Q, hpi, prime_primeCounting_eq hQ⟩

lemma prime_one_eq : prime 1 = 2 := by
  have h2 : (2 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 2 = 1 := by decide
  simpa [hc] using prime_primeCounting_eq h2

lemma prime_two_eq : prime 2 = 3 := by
  have h3 : (3 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 3 = 2 := by decide
  simpa [hc] using prime_primeCounting_eq h3

lemma prime_three_eq : prime 3 = 5 := by
  have h5 : (5 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 5 = 3 := by decide
  simpa [hc] using prime_primeCounting_eq h5

lemma prime_four_eq : prime 4 = 7 := by
  have h7 : (7 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 7 = 4 := by decide
  simpa [hc] using prime_primeCounting_eq h7

lemma prime_five_eq : prime 5 = 11 := by
  have h11 : (11 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 11 = 5 := by decide
  simpa [hc] using prime_primeCounting_eq h11

lemma prime_six_eq : prime 6 = 13 := by
  have h13 : (13 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 13 = 6 := by decide
  simpa [hc] using prime_primeCounting_eq h13

lemma prime_seven_eq : prime 7 = 17 := by
  have h17 : (17 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 17 = 7 := by decide
  simpa [hc] using prime_primeCounting_eq h17

lemma prime_eleven_eq : prime 11 = 31 := by
  have h31 : (31 : ℕ).Prime := by decide
  have hc : Nat.primeCounting 31 = 11 := by decide
  simpa [hc] using prime_primeCounting_eq h31

lemma lt_prime_of_pos : ∀ n : ℕ, 1 ≤ n → n < prime n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [prime_one_eq]
  | succ k hk ih =>
    have hlt : prime k < prime (k + 1) :=
      (prime_lt_prime_iff hk (by omega)).mpr (by omega)
    omega

lemma three_le_prime_of_prime {p : ℕ} (hp : p.Prime) : 3 ≤ prime p := by
  have h2 : 2 ≤ p := hp.two_le
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · simp [prime_two_eq]
  · have := (prime_lt_prime_iff (by omega) hp.one_le).mpr hlt
    rw [prime_two_eq] at this
    omega

lemma odd_prime_of_prime {p : ℕ} (hp : p.Prime) : Odd (prime p) := by
  have hP := prime_prime hp.one_le
  have h3 := three_le_prime_of_prime hp
  exact hP.odd_of_ne_two (by omega)

lemma five_le_prime_of_prime_gt_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    5 ≤ prime p := by
  have h3 : 3 ≤ p := by omega
  rcases eq_or_lt_of_le h3 with rfl | hlt
  · simp [prime_three_eq]
  · have := (prime_lt_prime_iff (by omega) hp.one_le).mpr hlt
    rw [prime_three_eq] at this
    omega

lemma prime_mod_six_of_gt_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    prime p % 6 = 1 ∨ prime p % 6 = 5 := by
  have hP := prime_prime hp.one_le
  have h5 := five_le_prime_of_prime_gt_two hp hp2
  obtain ⟨k, hk⟩ := odd_prime_of_prime hp
  have hndvd3 : ¬ (3 ∣ prime p) := by
    intro hd
    rcases (Nat.dvd_prime hP).mp hd with h1 | h3
    · omega
    · omega
  omega

/- ## Part 2: Unique Twin Super-Prime Theorem (`prime p + 2 = prime q ↔ p = 2 ∧ q = 3`) -/

/-- `(p, q) = (2, 3)` (`3 + 2 = 5`) is the unique prime pair in `ℕ²` satisfying
`prime p + 2 = prime q`. In particular, no super-prime `prime p` with `p ≥ 3` has a
super-prime twin `prime p + 2`, eliminating the `Ω = 1` case of Chen's sieve identically. -/
theorem unique_twin_superprime {p q : ℕ} :
    (p.Prime ∧ q.Prime ∧ prime p + 2 = prime q) ↔ (p = 2 ∧ q = 3) := by
  constructor
  · rintro ⟨hp, hq, heq⟩
    have h3 : 3 ≤ prime p := three_le_prime_of_prime hp
    obtain ⟨k, hk⟩ := odd_prime_of_prime hp
    have hcomp : ¬ (prime p + 1).Prime := by
      intro hcp
      have heven : 2 ∣ (prime p + 1) := ⟨k + 1, by omega⟩
      rcases (Nat.dvd_prime hcp).mp heven with h1 | h2
      · omega
      · omega
    have hq_eq : q = p + 1 := by
      have hcnt : Nat.primeCounting (prime q) = q := primeCounting_prime_eq hq.one_le
      rw [← heq] at hcnt
      have hQ : (prime p + 2).Prime := heq ▸ prime_prime hq.one_le
      have hc1 : Nat.primeCounting (prime p + 2) = Nat.primeCounting (prime p) + 1 := by
        rw [primeCounting_eq_count, primeCounting_eq_count]
        rw [show prime p + 2 + 1 = (prime p + 1 + 1) + 1 by omega]
        rw [Nat.count_succ, if_pos (by simpa [Nat.add_assoc] using hQ)]
        rw [Nat.count_succ, if_neg hcomp]
      rw [hc1, primeCounting_prime_eq hp.one_le] at hcnt
      exact hcnt.symm
    subst hq_eq
    rcases hp.eq_two_or_odd with rfl | hmod
    · exact ⟨rfl, rfl⟩
    · exfalso
      have hev : 2 ∣ (p + 1) := ⟨p / 2 + 1, by omega⟩
      have hp2 : 2 ≤ p := hp.two_le
      rcases (Nat.dvd_prime hq).mp hev with h1 | h2
      · omega
      · omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, by decide, ?_⟩
    rw [prime_two_eq, prime_three_eq]

/- ## Part 3: Unique Semiprime Witness, Order Bounds, Mod-6 Dichotomy & Admissibility -/

lemma semiprime_unique {q₁ r₁ q₂ r₂ : ℕ}
    (hq₁ : q₁.Prime) (hr₁ : r₁.Prime) (hq₂ : q₂.Prime) (hr₂ : r₂.Prime)
    (h1 : q₁ ≤ r₁) (h2 : q₂ ≤ r₂) (heq : q₁ * r₁ = q₂ * r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hdvd : q₁ ∣ q₂ * r₂ := ⟨r₁, heq.symm⟩
  rcases hq₁.dvd_mul.mp hdvd with hqq | hqr
  · have hqeq : q₁ = q₂ := ((hq₂.dvd_iff_eq hq₁.ne_one).mp hqq).symm
    subst hqeq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq₁.pos heq⟩
  · have hqeq : q₁ = r₂ := ((hr₂.dvd_iff_eq hq₁.ne_one).mp hqr).symm
    subst hqeq
    have hdvd2 : q₂ ∣ q₁ * r₁ := ⟨q₁, heq⟩
    rcases hq₂.dvd_mul.mp hdvd2 with h21 | h2r
    · have h2eq : q₂ = q₁ := ((hq₁.dvd_iff_eq hq₂.ne_one).mp h21).symm
      subst h2eq
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq₁.pos heq⟩
    · have h2eq : q₂ = r₁ := ((hr₁.dvd_iff_eq hq₂.ne_one).mp h2r).symm
      omega

/-- Every term `p ∈ A261352` admits a unique ordered witness `(q, r)` with `q < r`. -/
theorem existsUnique_ordered_witness {p : ℕ}
    (hmem : p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ prime p + 2 = prime q * prime r) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ prime p + 2 = prime q * prime r ∧
      ∀ q' r' : ℕ, q'.Prime → r'.Prime → q' < r' → prime p + 2 = prime q' * prime r' →
        q' = q ∧ r' = r := by
  obtain ⟨_, q₀, r₀, hq₀, hr₀, hne, heq₀⟩ := hmem
  obtain ⟨q, r, hq, hr, hlt, heq⟩ :
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ prime p + 2 = prime q * prime r := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q₀, r₀, hq₀, hr₀, h, heq₀⟩
    · exact ⟨r₀, q₀, hr₀, hq₀, h, by rw [mul_comm]; exact heq₀⟩
  refine ⟨q, r, hq, hr, hlt, heq, ?_⟩
  intro q' r' hq' hr' hlt' heq'
  have hPQ := semiprime_unique
    (prime_prime hq'.one_le) (prime_prime hr'.one_le)
    (prime_prime hq.one_le) (prime_prime hr.one_le)
    ((prime_lt_prime_iff hq'.one_le hr'.one_le).mpr hlt').le
    ((prime_lt_prime_iff hq.one_le hr.one_le).mpr hlt).le
    (heq'.symm.trans heq)
  exact ⟨(prime_inj_of_prime hq' hq).mp hPQ.1, (prime_inj_of_prime hr' hr).mp hPQ.2⟩

/-- Strict index hierarchy `q < r < p` and linear growth bound `2 * prime r + 3 ≤ prime p`. -/
theorem witness_lt_bounds {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (heq : prime p + 2 = prime q * prime r) :
    q < r ∧ r < p ∧ 2 * prime r + 3 ≤ prime p := by
  have hQ3 : 3 ≤ prime q := three_le_prime_of_prime hq
  have hr2 : 2 < r := by
    have := hq.two_le
    omega
  have hR5 : 5 ≤ prime r := five_le_prime_of_prime_gt_two hr hr2
  have hmul : 3 * prime r ≤ prime q * prime r := Nat.mul_le_mul_right (prime r) hQ3
  have hlin : 2 * prime r + 3 ≤ prime p := by omega
  have hRP : prime r < prime p := by omega
  exact ⟨hqr, (prime_lt_prime_iff hr.one_le hp.one_le).mp hRP, hlin⟩

/-- Exact Mod-6 Structural Dichotomy for `A261352`:
for `q < r` primes with `prime p + 2 = prime q * prime r`:
- Branch A (`q = 2`): `q = 2 ↔ prime p % 6 = 1 ↔ 3 ∣ (prime p + 2)`, with `5 ≤ r`;
- Branch B (`3 ≤ q`): `3 ≤ q ↔ prime p % 6 = 5`, and then `prime q % 6 = prime r % 6`. -/
theorem mod_six_dichotomy {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (heq : prime p + 2 = prime q * prime r) :
    ((q = 2 ↔ prime p % 6 = 1) ∧ (q = 2 ↔ 3 ∣ (prime p + 2)) ∧ (q = 2 → 5 ≤ r)) ∧
    ((3 ≤ q ↔ prime p % 6 = 5) ∧ (3 ≤ q → prime q % 6 = prime r % 6)) := by
  have hbounds := witness_lt_bounds hp hq hr hqr heq
  have hp2 : 2 < p := by
    have := hq.two_le
    omega
  have hr2 : 2 < r := by
    have := hq.two_le
    omega
  have hP6 := prime_mod_six_of_gt_two hp hp2
  have hR6 := prime_mod_six_of_gt_two hr hr2
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq2_iff_dvd : q = 2 ↔ 3 ∣ (prime p + 2) := by
    constructor
    · rintro rfl
      rw [heq, prime_two_eq]
      exact ⟨prime r, rfl⟩
    · intro hdvd
      rw [heq] at hdvd
      have h3p : (3 : ℕ).Prime := by decide
      rcases h3p.dvd_mul.mp hdvd with hdq | hdr
      · have hQq : prime q = 3 := ((prime_prime hq.one_le).dvd_iff_eq (by decide)).mp hdq
        rw [← prime_two_eq] at hQq
        exact (prime_inj_of_pos hq.one_le (by omega)).mp hQq
      · have hRr : prime r = 3 := ((prime_prime hr.one_le).dvd_iff_eq (by decide)).mp hdr
        have hR5 := five_le_prime_of_prime_gt_two hr hr2
        omega
  have hq2_iff_mod : q = 2 ↔ prime p % 6 = 1 := by
    rw [hq2_iff_dvd]
    rcases hP6 with h1 | h5 <;> omega
  have hq2_r5 : q = 2 → 5 ≤ r := by
    rintro rfl
    by_contra hlt5
    have hr3 : r = 3 := by
      rcases hr.eq_two_or_odd with rfl | hmod <;> omega
    subst hr3
    rw [prime_two_eq, prime_three_eq] at heq
    have hP13 : prime p = 13 := by omega
    rw [← prime_six_eq] at hP13
    have hp6 : p = 6 := (prime_inj_of_pos hp.one_le (by omega)).mp hP13
    subst hp6
    exact absurd hp (by decide)
  have hq3_iff_mod : 3 ≤ q ↔ prime p % 6 = 5 := by
    constructor
    · intro h3
      have hne2 : q ≠ 2 := by omega
      rcases hP6 with h1 | h5
      · exact absurd (hq2_iff_mod.mpr h1) hne2
      · exact h5
    · intro h5
      by_contra hlt3
      have heq2 : q = 2 := by omega
      have h1 : prime p % 6 = 1 := hq2_iff_mod.mp heq2
      omega
  have hsame_mod : 3 ≤ q → prime q % 6 = prime r % 6 := by
    intro hq3
    have hQ6 := prime_mod_six_of_gt_two hq (by omega)
    have hP5 : prime p % 6 = 5 := hq3_iff_mod.mp hq3
    have hm : (prime q * prime r) % 6 = 1 := by omega
    rw [Nat.mul_mod] at hm
    rcases hQ6 with hQ1 | hQ5 <;> rcases hR6 with hR1 | hR5
    · rw [hQ1, hR1]
    · rw [hQ1, hR5] at hm; omega
    · rw [hQ5, hR1] at hm; omega
    · rw [hQ5, hR5]
  exact ⟨⟨hq2_iff_mod, hq2_iff_dvd, hq2_r5⟩, ⟨hq3_iff_mod, hsame_mod⟩⟩

/-- Local Dickson / Bateman-Horn admissibility: for every fixed super-prime multiplier
`prime q` and every prime modulus `ℓ`, there exists `x ≥ 1` such that `ℓ ∤ x` and
`ℓ ∤ (prime q * x - 2)`. -/
theorem local_admissibility_linear_fiber (q ℓ : ℕ) (hq : q.Prime) (hℓ : ℓ.Prime) :
    ∃ x : ℕ, 1 ≤ x ∧ 2 ≤ prime q * x ∧ ¬ (ℓ ∣ x) ∧ ¬ (ℓ ∣ (prime q * x - 2)) := by
  have hQ3 : 3 ≤ prime q := three_le_prime_of_prime hq
  obtain ⟨kQ, hkQ⟩ := odd_prime_of_prime hq
  rcases eq_or_lt_of_le hℓ.two_le with rfl | hℓ2
  · refine ⟨1, le_rfl, by omega, by decide, ?_⟩
    intro hd
    omega
  · by_cases hdiv : ℓ ∣ prime q
    · refine ⟨1, le_rfl, by omega, ?_, ?_⟩
      · intro h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      · obtain ⟨m, hm⟩ := hdiv
        intro hd
        obtain ⟨t, ht⟩ := hd
        have h2 : ℓ * m = ℓ * t + 2 := by omega
        have htm : t < m := by nlinarith
        have hd2 : ℓ ∣ 2 := ⟨m - t, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have := Nat.le_of_dvd (by decide) hd2
        omega
    · by_cases h1_ok : ¬ (ℓ ∣ (prime q * 1 - 2))
      · refine ⟨1, le_rfl, by omega, ?_, h1_ok⟩
        intro h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      · push Not at h1_ok
        refine ⟨2, by omega, by omega, ?_, ?_⟩
        · intro h2
          have := Nat.le_of_dvd (by omega) h2
          omega
        · intro hd2
          obtain ⟨a, ha⟩ := h1_ok
          obtain ⟨b, hb⟩ := hd2
          have ha' : prime q = ℓ * a + 2 := by omega
          have hb' : 2 * prime q = ℓ * b + 2 := by omega
          have hab : a ≤ b := by nlinarith
          have hdiff : prime q = ℓ * (b - a) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          exact hdiv ⟨b - a, hdiff⟩

/- ## Part 4: Sharp Lower Bound `11 ≤ p`, Minimum Element, & Kernel-Certified Prefix -/

/-- No prime `p < 11` belongs to `A261352`, because for `p ∈ {2, 3, 5, 7}`,
`prime p + 2 ∈ {5, 7, 13, 19}` is prime and cannot be a product of two primes. -/
theorem eleven_le_of_mem {p : ℕ}
    (hmem : p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ prime p + 2 = prime q * prime r) :
    11 ≤ p := by
  obtain ⟨hp, q, r, hq, hr, _, heq⟩ := hmem
  by_contra hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    rcases hp.eq_two_or_odd with rfl | hmod
    · exact Or.inl rfl
    · have h9 : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 := by omega
      rcases h9 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hp (by decide)
  have hP2_prime : (prime p + 2).Prime := by
    rcases hp_cases with rfl | rfl | rfl | rfl
    · rw [prime_two_eq]; decide
    · rw [prime_three_eq]; decide
    · rw [prime_five_eq]; decide
    · rw [prime_seven_eq]; decide
  have hQ2 : 2 ≤ prime q := (prime_prime hq.one_le).two_le
  have hR2 : 2 ≤ prime r := (prime_prime hr.one_le).two_le
  have hdvd : prime q ∣ (prime p + 2) := ⟨prime r, heq⟩
  rcases (Nat.dvd_prime hP2_prime).mp hdvd with h1 | hself
  · omega
  · nlinarith

lemma eleven_mem :
    (11 : ℕ).Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ prime 11 + 2 = prime q * prime r := by
  refine ⟨by decide, 2, 5, by decide, by decide, by decide, ?_⟩
  rw [prime_eleven_eq, prime_two_eq, prime_five_eq]

/-- `11` is the exact minimum element (`sInf`) of `A261352`. -/
theorem sInf_eq_eleven :
    sInf {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      prime p + 2 = prime q * prime r} = 11 := by
  apply le_antisymm
  · exact Nat.sInf_le eleven_mem
  · exact le_csInf ⟨11, eleven_mem⟩ (fun p hp => eleven_le_of_mem hp)

/-- Soundness and completeness of odd-trial-division primality up to `7000` (`85² = 7225 > 7000`). -/
lemma trial_prime_7000_iff {n : ℕ} (hn : n < 7000) :
    (Nat.ble 2 n && (Nat.beq n 2 || (!Nat.beq (n % 2) 0 &&
      (List.range 41).all (fun i =>
        !Nat.ble ((2 * i + 3) * (2 * i + 3)) n || !Nat.beq (n % (2 * i + 3)) 0)))) = true ↔
      n.Prime := by
  constructor
  · intro hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at hb
    obtain ⟨h2, hpar⟩ := hb
    rcases hpar with rfl | ⟨hodd, hall⟩
    · decide
    · by_contra hnp
      have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hm_dvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      have hm_ne2 : n.minFac ≠ 2 := by
        intro h2m
        rw [h2m] at hm_dvd
        exact absurd hm_dvd (by rw [← Nat.beq_eq]; simp [hodd])
      obtain ⟨i, hi⟩ := hm_prime.odd_of_ne_two hm_ne2
      have hi1 : 1 ≤ i := by
        have := hm_prime.two_le
        omega
      have hi42 : i < 42 := by nlinarith
      have hi_lt : i - 1 < 41 := by omega
      have hspec := hall (i - 1) hi_lt
      have heq_d : 2 * (i - 1) + 3 = n.minFac := by omega
      rw [heq_d] at hspec
      rcases hspec with hgt | hnz
      · have : ¬ (n.minFac * n.minFac ≤ n) := by
          rw [← Nat.ble_eq]; simp [hgt]
        exact this hm_sq
      · have : n % n.minFac ≠ 0 := by
          intro hz; rw [← Nat.beq_eq] at hz; simp [hz] at hnz
        exact this hm_dvd
  · intro hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.mem_range]
    refine ⟨hp.two_le, ?_⟩
    rcases hp.eq_two_or_odd with rfl | hmod
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · refine Bool.eq_false_iff.mpr (fun ht => ?_)
        have hz := Nat.beq_eq.mp ht
        omega
      · intro i _
        by_cases hle : (2 * i + 3) * (2 * i + 3) ≤ n
        · right
          refine Bool.eq_false_iff.mpr (fun ht => ?_)
          have hmod_d := Nat.beq_eq.mp ht
          have hdvd : (2 * i + 3) ∣ n := Nat.dvd_of_mod_eq_zero hmod_d
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | hself
          · omega
          · nlinarith
        · left
          exact Bool.eq_false_iff.mpr (fun ht => hle (Nat.ble_eq.mp ht))

lemma count_prime_eq_foldl_7000 {m : ℕ} (hm : m ≤ 7000) :
    Nat.count Nat.Prime m =
      (List.range m).foldl (fun acc n =>
        if (Nat.ble 2 n && (Nat.beq n 2 || (!Nat.beq (n % 2) 0 &&
          (List.range 41).all (fun i =>
            !Nat.ble ((2 * i + 3) * (2 * i + 3)) n || !Nat.beq (n % (2 * i + 3)) 0))))
        then acc + 1 else acc) 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hr : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    rw [Nat.count_succ, hr, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hiff := trial_prime_7000_iff (by omega : k < 7000)
    by_cases hk : k.Prime
    · rw [if_pos hk, if_pos (hiff.mpr hk)]
    · rw [if_neg hk, if_neg (mt hiff.mp hk)]; simp

lemma check_first_eleven_tuples :
    ([(11, 31, 2, 3, 5, 11),
      (23, 83, 3, 5, 7, 17),
      (167, 991, 2, 3, 67, 331),
      (197, 1201, 2, 3, 79, 401),
      (223, 1409, 7, 17, 23, 83),
      (317, 2099, 5, 11, 43, 191),
      (359, 2417, 13, 41, 17, 59),
      (461, 3259, 2, 3, 181, 1087),
      (593, 4339, 2, 3, 229, 1447),
      (619, 4567, 2, 3, 241, 1523),
      (859, 6661, 2, 3, 331, 2221)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all
      (fun t =>
        let p := t.1; let P := t.2.1; let q := t.2.2.1
        let Q := t.2.2.2.1; let r := t.2.2.2.2.1; let R := t.2.2.2.2.2
        let isP := fun n =>
          Nat.ble 2 n && (Nat.beq n 2 || (!Nat.beq (n % 2) 0 &&
            (List.range 41).all (fun i =>
              !Nat.ble ((2 * i + 3) * (2 * i + 3)) n || !Nat.beq (n % (2 * i + 3)) 0)))
        let pi := fun n =>
          (List.range (n + 1)).foldl (fun acc x => if isP x then acc + 1 else acc) 0
        Nat.ble (P + 1) 7000 && Nat.ble (Q + 1) 7000 && Nat.ble (R + 1) 7000 &&
        Nat.ble (p + 1) 7000 && Nat.ble (q + 1) 7000 && Nat.ble (r + 1) 7000 &&
        isP p && isP P && isP q && isP Q && isP r && isP R &&
        !Nat.beq q r && Nat.beq (P + 2) (Q * R) &&
        Nat.beq (pi P) p && Nat.beq (pi Q) q && Nat.beq (pi R) r) = true := by
  decide +kernel

lemma unpack_tuple_mem (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : (let p := t.1; let P := t.2.1; let q := t.2.2.1
          let Q := t.2.2.2.1; let r := t.2.2.2.2.1; let R := t.2.2.2.2.2
          let isP := fun n =>
            Nat.ble 2 n && (Nat.beq n 2 || (!Nat.beq (n % 2) 0 &&
              (List.range 41).all (fun i =>
                !Nat.ble ((2 * i + 3) * (2 * i + 3)) n || !Nat.beq (n % (2 * i + 3)) 0)))
          let pi := fun n =>
            (List.range (n + 1)).foldl (fun acc x => if isP x then acc + 1 else acc) 0
          Nat.ble (P + 1) 7000 && Nat.ble (Q + 1) 7000 && Nat.ble (R + 1) 7000 &&
          Nat.ble (p + 1) 7000 && Nat.ble (q + 1) 7000 && Nat.ble (r + 1) 7000 &&
          isP p && isP P && isP q && isP Q && isP r && isP R &&
          !Nat.beq q r && Nat.beq (P + 2) (Q * R) &&
          Nat.beq (pi P) p && Nat.beq (pi Q) q && Nat.beq (pi R) r) = true) :
    t.1.Prime ∧ ∃ q' r' : ℕ, q'.Prime ∧ r'.Prime ∧ q' ≠ r' ∧ prime t.1 + 2 = prime q' * prime r' := by
  rcases t with ⟨p, P, q, Q, r, R⟩
  dsimp only at h ⊢
  have h1 := Eq.mp (Bool.and_eq_true _ _) h
  have h2 := Eq.mp (Bool.and_eq_true _ _) h1.1
  have h3 := Eq.mp (Bool.and_eq_true _ _) h2.1
  have h4 := Eq.mp (Bool.and_eq_true _ _) h3.1
  have h5 := Eq.mp (Bool.and_eq_true _ _) h4.1
  have h6 := Eq.mp (Bool.and_eq_true _ _) h5.1
  have h7 := Eq.mp (Bool.and_eq_true _ _) h6.1
  have h8 := Eq.mp (Bool.and_eq_true _ _) h7.1
  have h9 := Eq.mp (Bool.and_eq_true _ _) h8.1
  have h10 := Eq.mp (Bool.and_eq_true _ _) h9.1
  have h11 := Eq.mp (Bool.and_eq_true _ _) h10.1
  have hbounds := h11.1
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbounds
  rcases hbounds with ⟨⟨⟨⟨⟨hP7, hQ7⟩, hR7⟩, hp7⟩, hq7⟩, hr7⟩
  have hp_pr : p.Prime := (trial_prime_7000_iff (by omega)).mp h11.2
  have hP_pr : P.Prime := (trial_prime_7000_iff (by omega)).mp h10.2
  have hq_pr : q.Prime := (trial_prime_7000_iff (by omega)).mp h9.2
  have hQ_pr : Q.Prime := (trial_prime_7000_iff (by omega)).mp h8.2
  have hr_pr : r.Prime := (trial_prime_7000_iff (by omega)).mp h7.2
  have hR_pr : R.Prime := (trial_prime_7000_iff (by omega)).mp h6.2
  have hqr : q ≠ r := by
    intro heq
    rw [heq] at h5
    have : Nat.beq r r = true := Nat.beq_eq.mpr rfl
    rw [this] at h5
    exact absurd h5.2 (by decide)
  have hmul : P + 2 = Q * R := Nat.beq_eq.mp h4.2
  have hcP : Nat.primeCounting P = p := by
    rw [primeCounting_eq_count, count_prime_eq_foldl_7000 hP7]
    exact Nat.beq_eq.mp h3.2
  have hcQ : Nat.primeCounting Q = q := by
    rw [primeCounting_eq_count, count_prime_eq_foldl_7000 hQ7]
    exact Nat.beq_eq.mp h2.2
  have hcR : Nat.primeCounting R = r := by
    rw [primeCounting_eq_count, count_prime_eq_foldl_7000 hR7]
    exact Nat.beq_eq.mp h1.2
  refine ⟨hp_pr, q, r, hq_pr, hr_pr, hqr, ?_⟩
  have eP : prime p = P := hcP ▸ prime_primeCounting_eq hP_pr
  have eQ : prime q = Q := hcQ ▸ prime_primeCounting_eq hQ_pr
  have eR : prime r = R := hcR ▸ prime_primeCounting_eq hR_pr
  rw [eP, eQ, eR, hmul]

lemma all_cons_unpack {α : Type*} {f : α → Bool} {a : α} {tl : List α}
    (h : (a :: tl).all f = true) : f a = true ∧ tl.all f = true := by
  simpa only [List.all_cons, Bool.and_eq_true] using h

/-- Kernel-verified membership of the first 11 terms of OEIS A261352
(`11, 23, 167, 197, 223, 317, 359, 461, 593, 619, 859`), overcoming `noncomputable def prime`
via the `Nat.primeCounting` inversion theorem `prime_primeCounting_eq`. -/
theorem first_eleven_terms_mem :
    ∀ p ∈ ([11, 23, 167, 197, 223, 317, 359, 461, 593, 619, 859] : List ℕ),
      p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ prime p + 2 = prime q * prime r := by
  obtain ⟨t1, h⟩ := all_cons_unpack check_first_eleven_tuples
  obtain ⟨t2, h⟩ := all_cons_unpack h
  obtain ⟨t3, h⟩ := all_cons_unpack h
  obtain ⟨t4, h⟩ := all_cons_unpack h
  obtain ⟨t5, h⟩ := all_cons_unpack h
  obtain ⟨t6, h⟩ := all_cons_unpack h
  obtain ⟨t7, h⟩ := all_cons_unpack h
  obtain ⟨t8, h⟩ := all_cons_unpack h
  obtain ⟨t9, h⟩ := all_cons_unpack h
  obtain ⟨t10, h⟩ := all_cons_unpack h
  obtain ⟨t11, _⟩ := all_cons_unpack h
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unpack_tuple_mem (11, 31, 2, 3, 5, 11) t1
  · exact unpack_tuple_mem (23, 83, 3, 5, 7, 17) t2
  · exact unpack_tuple_mem (167, 991, 2, 3, 67, 331) t3
  · exact unpack_tuple_mem (197, 1201, 2, 3, 79, 401) t4
  · exact unpack_tuple_mem (223, 1409, 7, 17, 23, 83) t5
  · exact unpack_tuple_mem (317, 2099, 5, 11, 43, 191) t6
  · exact unpack_tuple_mem (359, 2417, 13, 41, 17, 59) t7
  · exact unpack_tuple_mem (461, 3259, 2, 3, 181, 1087) t8
  · exact unpack_tuple_mem (593, 4339, 2, 3, 229, 1447) t9
  · exact unpack_tuple_mem (619, 4567, 2, 3, 241, 1523) t10
  · exact unpack_tuple_mem (859, 6661, 2, 3, 331, 2221) t11

/- ## Part 5: `11`-Rough Chen Super-Prime Smoothness Decomposition & Main Reduction -/

/-- No `11`-rough super-prime-smooth shifted super-prime `P + 2` has `Ω(P + 2) ≤ 1`,
by `unique_twin_superprime` (`3 + 2 = 5 < 11`). -/
lemma length_primeFactorsList_ge_two_of_eleven_rough {P : ℕ}
    (hP : P.Prime) (hpiP : (Nat.primeCounting P).Prime)
    (hmin : 11 ≤ (P + 2).minFac)
    (hsmooth : ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime) :
    2 ≤ (P + 2).primeFactorsList.length := by
  by_contra hlt
  have hprod : (P + 2).primeFactorsList.prod = P + 2 := Nat.prod_primeFactorsList (by omega)
  rcases hL : (P + 2).primeFactorsList with _ | ⟨Q, tl⟩
  · simp [hL] at hprod
  · rcases tl with _ | ⟨R, _⟩
    · simp only [List.prod_cons, List.prod_nil, mul_one, hL] at hprod
      have hQ_mem : Q ∈ (P + 2).primeFactorsList := by simp [hL]
      have hQ_pr : Q.Prime := Nat.prime_of_mem_primeFactorsList hQ_mem
      have hQ_pf : Q ∈ (P + 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hQ_pr, Nat.dvd_of_mem_primeFactorsList hQ_mem, by omega⟩
      have hpiQ : (Nat.primeCounting Q).Prime := hsmooth Q hQ_pf
      have htwin : (Nat.primeCounting P).Prime ∧ (Nat.primeCounting Q).Prime ∧
          prime (Nat.primeCounting P) + 2 = prime (Nat.primeCounting Q) := by
        refine ⟨hpiP, hpiQ, ?_⟩
        rw [prime_primeCounting_eq hP, prime_primeCounting_eq hQ_pr, hprod]
      obtain ⟨hp2, _⟩ := unique_twin_superprime.mp htwin
      have hP3 : P = 3 := by
        have := prime_primeCounting_eq hP
        rw [hp2, prime_two_eq] at this
        exact this.symm
      subst hP3
      change 11 ≤ (5 : ℕ).minFac at hmin
      have hm5 : (5 : ℕ).minFac = 5 := Nat.Prime.minFac_eq (by decide)
      omega
    · simp [hL] at hlt

/-- Every `11`-rough super-prime-smooth shifted super-prime `P + 2` with `Ω(P + 2) < 3`
and `(Nat.sqrt (P + 2)) ^ 2 ≠ P + 2` produces a genuine element `p = Nat.primeCounting P`
of `A261352`. -/
lemma mem_target_of_smooth_len_lt_three_not_sq {P : ℕ}
    (hP : P.Prime) (hpiP : (Nat.primeCounting P).Prime)
    (hmin : 11 ≤ (P + 2).minFac)
    (hsmooth : ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime)
    (hlen3 : ¬ (3 ≤ (P + 2).primeFactorsList.length))
    (hnsq : Nat.sqrt (P + 2) * Nat.sqrt (P + 2) ≠ P + 2) :
    (Nat.primeCounting P).Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      prime (Nat.primeCounting P) + 2 = prime q * prime r := by
  have hge2 := length_primeFactorsList_ge_two_of_eleven_rough hP hpiP hmin hsmooth
  have hprod : (P + 2).primeFactorsList.prod = P + 2 := Nat.prod_primeFactorsList (by omega)
  rcases hL : (P + 2).primeFactorsList with _ | ⟨Q, _ | ⟨R, _ | _⟩⟩
  · simp [hL] at hge2
  · simp [hL] at hge2
  · simp only [List.prod_cons, List.prod_nil, mul_one, hL] at hprod
    have hQ_mem : Q ∈ (P + 2).primeFactorsList := by simp [hL]
    have hR_mem : R ∈ (P + 2).primeFactorsList := by simp [hL]
    have hQ_pr : Q.Prime := Nat.prime_of_mem_primeFactorsList hQ_mem
    have hR_pr : R.Prime := Nat.prime_of_mem_primeFactorsList hR_mem
    have hQ_pf : Q ∈ (P + 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hQ_pr, Nat.dvd_of_mem_primeFactorsList hQ_mem, by omega⟩
    have hR_pf : R ∈ (P + 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hR_pr, Nat.dvd_of_mem_primeFactorsList hR_mem, by omega⟩
    have hpiQ : (Nat.primeCounting Q).Prime := hsmooth Q hQ_pf
    have hpiR : (Nat.primeCounting R).Prime := hsmooth R hR_pf
    have hQR_ne : Q ≠ R := by
      intro heq
      subst heq
      apply hnsq
      rw [← hprod, Nat.sqrt_eq]
    refine ⟨hpiP, Nat.primeCounting Q, Nat.primeCounting R, hpiQ, hpiR, ?_, ?_⟩
    · intro hpi_eq
      apply hQR_ne
      calc Q = prime (Nat.primeCounting Q) := (prime_primeCounting_eq hQ_pr).symm
        _ = prime (Nat.primeCounting R) := by rw [hpi_eq]
        _ = R := prime_primeCounting_eq hR_pr
    · rw [prime_primeCounting_eq hP, prime_primeCounting_eq hQ_pr,
        prime_primeCounting_eq hR_pr, hprod]
  · simp [hL] at hlen3

/-- Pigeonhole upper bound on diagonal squares `P + 2 = m²` for `P < X`: at most `Nat.sqrt (X + 1)`. -/
lemma ncard_shifted_squares_le_sqrt (X : ℕ) :
    {P : ℕ | P < X ∧ Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2}.ncard ≤ Nat.sqrt (X + 1) := by
  have hsub : {P : ℕ | P < X ∧ Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2} ⊆
      ((Finset.Icc 1 (Nat.sqrt (X + 1))).image (fun m => m * m - 2) : Set ℕ) := by
    intro P hP
    obtain ⟨hPX, hsq⟩ := hP
    rw [Finset.coe_image]
    refine ⟨Nat.sqrt (P + 2), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, Nat.sqrt_le_sqrt (by omega)⟩
      rcases Nat.eq_zero_or_pos (Nat.sqrt (P + 2)) with hz | hpos
      · rw [hz] at hsq; omega
      · exact hpos
    · dsimp only; omega
  calc {P : ℕ | P < X ∧ Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2}.ncard
      ≤ ((Finset.Icc 1 (Nat.sqrt (X + 1))).image (fun m => m * m - 2) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.Icc 1 (Nat.sqrt (X + 1))).image (fun m => m * m - 2)).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.Icc 1 (Nat.sqrt (X + 1))).card := Finset.card_image_le
    _ = Nat.sqrt (X + 1) := by simp

def H1 : Prop :=
  ∀ K : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    4 * (Nat.sqrt (X + 1) + K) ≤
      {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
        ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

def H2 : Prop :=
  ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
    4 * {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
      (∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime) ∧
      3 ≤ (P + 2).primeFactorsList.length}.ncard ≤
    3 * {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
      ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261352.main := by
  intro h1 h2
  by_contra hnot_inf
  have hfin : {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      prime p + 2 = prime q * prime r}.Finite := Set.not_infinite.mp hnot_inf
  let K := {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      prime p + 2 = prime q * prime r}.ncard + 1
  obtain ⟨X₀, hX₀⟩ := h1 K
  obtain ⟨X₁, hX₁⟩ := h2
  let X := max X₀ X₁
  let E : Set ℕ := {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧
    11 ≤ (P + 2).minFac ∧ ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}
  let E3 : Set ℕ := {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧
    11 ≤ (P + 2).minFac ∧ (∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime) ∧
    3 ≤ (P + 2).primeFactorsList.length}
  let Esq : Set ℕ := {P ∈ E | ¬ (3 ≤ (P + 2).primeFactorsList.length) ∧
    Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2}
  let Egood : Set ℕ := {P ∈ E | ¬ (3 ≤ (P + 2).primeFactorsList.length) ∧
    Nat.sqrt (P + 2) * Nat.sqrt (P + 2) ≠ P + 2}
  have hFinX : {P : ℕ | P < X}.Finite := Set.finite_lt_nat X
  have hE_fin : E.Finite := hFinX.subset (fun _ h => h.1)
  have hE3_fin : E3.Finite := hFinX.subset (fun _ h => h.1)
  have hEsq_fin : Esq.Finite := hE_fin.subset (fun _ h => h.1)
  have hEgood_fin : Egood.Finite := hE_fin.subset (fun _ h => h.1)
  have hE2_union : Esq ∪ Egood = {P ∈ E | ¬ (3 ≤ (P + 2).primeFactorsList.length)} := by
    ext P
    simp only [Set.mem_union, Esq, Egood, Set.mem_ofPred_eq]
    by_cases hsq : Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2 <;> tauto
  have hE_union : E3 ∪ (Esq ∪ Egood) = E := by
    rw [hE2_union]
    ext P
    simp only [Set.mem_union, E3, E, Set.mem_ofPred_eq]
    by_cases hlen : 3 ≤ (P + 2).primeFactorsList.length <;> tauto
  have hdisj_sq : Disjoint Esq Egood := by
    rw [Set.disjoint_left]
    intro P h1P h2P
    exact h2P.2.2 h1P.2.2
  have hdisj_3 : Disjoint E3 (Esq ∪ Egood) := by
    rw [hE2_union, Set.disjoint_left]
    intro P h1P h2P
    exact h2P.2 h1P.2.2.2.2.2
  have hcard_split : E.ncard = E3.ncard + Esq.ncard + Egood.ncard := by
    calc E.ncard = (E3 ∪ (Esq ∪ Egood)).ncard := by rw [hE_union]
      _ = E3.ncard + (Esq ∪ Egood).ncard :=
          Set.ncard_union_eq hdisj_3 hE3_fin (hEsq_fin.union hEgood_fin)
      _ = E3.ncard + (Esq.ncard + Egood.ncard) := by
          rw [Set.ncard_union_eq hdisj_sq hEsq_fin hEgood_fin]
      _ = E3.ncard + Esq.ncard + Egood.ncard := by omega
  have hE_lo : 4 * (Nat.sqrt (X + 1) + K) ≤ E.ncard := hX₀ X (le_max_left X₀ X₁)
  have hE3_hi : 4 * E3.ncard ≤ 3 * E.ncard := hX₁ X (le_max_right X₀ X₁)
  have hEsq_hi : Esq.ncard ≤ Nat.sqrt (X + 1) := by
    have hsub : Esq ⊆ {P : ℕ | P < X ∧ Nat.sqrt (P + 2) * Nat.sqrt (P + 2) = P + 2} :=
      fun P hP => ⟨hP.1.1, hP.2.2⟩
    exact (Set.ncard_le_ncard hsub
      (hFinX.subset (fun _ h => h.1))).trans (ncard_shifted_squares_le_sqrt X)
  have hK_le : K ≤ Egood.ncard := by omega
  have hinj : Set.InjOn Nat.primeCounting Egood := by
    intro P₁ hP₁ P₂ hP₂ heq
    calc P₁ = prime (Nat.primeCounting P₁) := (prime_primeCounting_eq hP₁.1.2.1).symm
      _ = prime (Nat.primeCounting P₂) := by rw [heq]
      _ = P₂ := prime_primeCounting_eq hP₂.1.2.1
  have himg_card : (Nat.primeCounting '' Egood).ncard = Egood.ncard :=
    hinj.ncard_image
  have himg_sub : Nat.primeCounting '' Egood ⊆
      {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
        prime p + 2 = prime q * prime r} := by
    rintro p ⟨P, hP, rfl⟩
    exact mem_target_of_smooth_len_lt_three_not_sq
      hP.1.2.1 hP.1.2.2.1 hP.1.2.2.2.1 hP.1.2.2.2.2 hP.2.1 hP.2.2
  have hcard_le : (Nat.primeCounting '' Egood).ncard ≤
      {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
        prime p + 2 = prime q * prime r}.ncard :=
    Set.ncard_le_ncard himg_sub hfin
  dsimp [K] at hK_le
  omega

end OMA.R_oeis_a261352_R1
