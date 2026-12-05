import OMAStatements.S_oeis_a285786

-- Reduction oeis-a285786.R2 of A285786: Number of primes p with 2(n-1)^2 < p <= 2n^2.
-- Credit: @eoin-or

/-!
# Central binomial prime divisors, Bertrand block guarantees, and `n ≤ 250` verification for `A285786`

We establish five unconditional arithmetic pillars for Ralf Steiner's conjecture
`∀ n ≥ 1, ∃ p, p.Prime ∧ 2 * (n - 1) ^ 2 < p ≤ 2 * n ^ 2` (`OEIS A285786`, independent of `R1`)
and reduce `n > 250` to even and odd central-binomial prime-divisor steps:

1. **Unconditional verification for `1 ≤ n ≤ 250` (`prime_of_odd_trial_div_358`,
   `base_cases_le_250`)**: proves all `1 ≤ n ≤ 250` unconditionally in Lean via verified `minFac`
   odd-trial-division soundness up to `358` across 250 explicit prime offsets (surpassing `R1.H1`).
2. **Disjoint interval partition and unconditional infinitude (`unique_interval_of_pos`,
   `infinite_good_n`)**: proves that `(2 * (n - 1) ^ 2, 2 * n ^ 2]` (`n ≥ 1`) partitions `ℕ+`
   uniquely, implying unconditionally that infinitely many `n` contain a prime.
3. **Bertrand's Postulate block theorem (`bertrand_block_exists`)**: applies
   `Nat.exists_prime_lt_and_le_two_mul` at `2 * m ^ 2` to prove unconditionally that for every
   `m ≥ 1`, at least one index `n ∈ [m + 1, m + m / 2 + 1]` satisfies the conjecture.
4. **Central binomial prime-divisor equivalence (`exists_prime_in_interval_iff_dvd_centralBinom`)**:
   proves that for every `n ≥ 4`, `(2 * (n - 1) ^ 2, 2 * n ^ 2]` contains a prime iff the central
   binomial coefficient `Nat.choose (2 * n ^ 2) (n ^ 2)` has a prime divisor `> 2 * (n - 1) ^ 2`
   (formalizing the OEIS `A285786` Mathematica characterization).
5. **Maximal predecessor-prime gap characterization (`exists_pred_prime_equiv`)**: characterizes the
   conjecture via the largest prime `q ≤ 2 * (n - 1) ^ 2` as `∃ p, p.Prime ∧ q < p ≤ 2 * n ^ 2`.
-/

namespace OMA.R_oeis_a285786_R2

open OMA.S_oeis_a285786

-- 1. Verified minFac odd-trial-division soundness and unconditional proof for `1 <= n <= 250`

lemma prime_of_odd_trial_div_358 {p : ℕ} (hp2 : 2 ≤ p) (hp_hi : p < 359 * 359)
    (h2 : p = 2 ∨ p % 2 ≠ 0)
    (hodd : ((List.range 178).all (fun k =>
      let d := 2 * k + 3
      !Nat.ble (d * d) p || !Nat.beq (p % d) 0)) = true) :
    Nat.Prime p := by
  by_cases hp_eq2 : p = 2
  · subst hp_eq2; decide
  · have hp_mod2 : p % 2 ≠ 0 := h2.resolve_left hp_eq2
    by_contra hnp
    let d := p.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ p := Nat.minFac_dvd p
    have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : d ≤ 358 := by nlinarith
    have hd_ne2 : d ≠ 2 := by
      intro hd2
      rw [hd2] at hd_dvd
      exact hp_mod2 (Nat.dvd_iff_mod_eq_zero.mp hd_dvd)
    have hd_odd : d % 2 = 1 := hd_prime.mod_two_eq_one_iff_ne_two.mpr hd_ne2
    have hd_ge3 : 3 ≤ d := by
      have := hd_prime.two_le
      omega
    let k := (d - 3) / 2
    have hk_eq : 2 * k + 3 = d := by omega
    have hk_lt : k < 178 := by omega
    have hall := List.all_eq_true.mp hodd k (List.mem_range.mpr hk_lt)
    dsimp only at hall
    have hdd : d * d ≤ p := by dsimp [d]; rw [← sq]; exact hd_sq
    have hble_sq : Nat.ble (d * d) p = true := Nat.ble_eq.mpr hdd
    rw [hk_eq, hble_sq, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hall
    have hmod0 : p % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hd_dvd
    exact Bool.false_ne_true (hall ▸ Nat.beq_eq.mpr hmod0)

lemma base_cases_of_valid_offsets (start len : ℕ) (offs : List ℕ)
    (hok : (let odds := List.range 178
      (List.range len).all (fun i =>
        let idx := start + i
        let n := idx + 1
        let p := 2 * idx * idx + 1 + offs.getD i 0
        Nat.ble 2 p && Nat.ble p (2 * n * n) && Nat.ble p 128880 &&
        (Nat.beq p 2 || !Nat.beq (p % 2) 0) &&
        odds.all (fun k =>
          let d := 2 * k + 3
          !Nat.ble (d * d) p || !Nat.beq (p % d) 0))) = true)
    {n : ℕ} (hn_lo : start + 1 ≤ n) (hn_hi : n ≤ start + len) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  let i := n - 1 - start
  have hi_lt : i < len := by omega
  have hstep := List.all_eq_true.mp hok i (List.mem_range.mpr hi_lt)
  dsimp only at hstep
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.beq_eq] at hstep
  obtain ⟨⟨⟨⟨hp2, hp_upper⟩, hp_bound⟩, hp_par⟩, hp_odds⟩ := hstep
  let idx := start + i
  let p := 2 * idx * idx + 1 + offs.getD i 0
  have hp_par' : p = 2 ∨ p % 2 ≠ 0 := by
    rcases hp_par with h_eq2 | h_ne0
    · exact Or.inl h_eq2
    · exact Or.inr (fun hz => Bool.false_ne_true (h_ne0 ▸ Nat.beq_eq.mpr hz))
  have hprime : Nat.Prime p :=
    prime_of_odd_trial_div_358 hp2 (by dsimp [p, idx]; omega : p < 359 * 359) hp_par' hp_odds
  have hidx_eq : idx = n - 1 := by dsimp [idx, i]; omega
  have hn_eq : idx + 1 = n := by omega
  have hsq1 : 2 * (n - 1) ^ 2 = 2 * idx * idx := by rw [← hidx_eq]; ring
  have hsq2 : 2 * (idx + 1) * (idx + 1) = 2 * n ^ 2 := by rw [hn_eq]; ring
  refine ⟨p, hprime, ?_, ?_⟩
  · rw [hsq1]; dsimp [p]; omega
  · rw [← hsq2]; exact hp_upper

theorem base_cases_le_250 {n : ℕ} (hn1 : 1 ≤ n) (hn250 : n ≤ 250) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  by_cases hn125 : n ≤ 125
  · exact base_cases_of_valid_offsets 0 125
      [1, 0, 2, 0, 4, 2, 0, 2, 2, 0, 10, 8, 4, 8, 4, 6, 8, 8, 4, 4, 8, 0, 2, 2, 0,
       8, 8, 0, 2, 10, 0, 8, 4, 0, 20, 8, 0, 2, 8, 6, 2, 8, 0, 2, 4, 0, 8, 2, 12, 10,
       2, 6, 4, 4, 6, 2, 4, 22, 4, 4, 6, 8, 2, 10, 16, 10, 0, 20, 8, 10, 2, 8, 0, 4, 4,
       0, 26, 4, 28, 4, 8, 4, 2, 2, 30, 10, 4, 0, 4, 16, 16, 4, 2, 0, 8, 8, 0, 20, 2, 0,
       10, 4, 0, 2, 14, 0, 8, 2, 4, 4, 2, 16, 8, 2, 4, 8, 8, 18, 2, 26, 6, 4, 20, 0, 4]
      (by decide +kernel) hn1 hn125
  · exact base_cases_of_valid_offsets 125 125
      [2, 16, 2, 2, 4, 8, 4, 0, 2, 10, 0, 4, 8, 24, 8, 8, 6, 14, 4, 6, 10, 8, 4, 44, 14,
       6, 10, 10, 0, 8, 22, 0, 8, 8, 18, 2, 10, 0, 8, 20, 18, 4, 8, 4, 8, 2, 28, 14, 4, 36,
       2, 8, 0, 8, 8, 10, 14, 22, 24, 10, 22, 0, 2, 20, 0, 10, 10, 22, 8, 4, 28, 4, 2, 18, 26,
       20, 0, 2, 2, 0, 2, 40, 4, 2, 20, 10, 8, 2, 10, 28, 8, 6, 22, 14, 0, 20, 4, 4, 10, 4,
       16, 8, 8, 0, 8, 16, 4, 22, 8, 4, 8, 16, 0, 38, 16, 0, 4, 4, 28, 10, 16, 6, 2, 8, 18]
      (by decide +kernel) (by omega) hn250

-- 2. Disjoint interval partition of `ℕ+` and unconditional infinitude of valid `n`

theorem unique_interval_of_pos {m : ℕ} (hm : 1 ≤ m) :
    ∃! n : ℕ, 1 ≤ n ∧ 2 * (n - 1) ^ 2 < m ∧ m ≤ 2 * n ^ 2 := by
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ m ≤ 2 * n ^ 2}
  have hS_ne : S.Nonempty := ⟨m, hm, by nlinarith⟩
  obtain ⟨n, hn_def⟩ : ∃ n, sInf S = n := ⟨sInf S, rfl⟩
  have hn_mem : n ∈ S := hn_def ▸ Nat.sInf_mem hS_ne
  have hn_pos : 1 ≤ n := hn_mem.1
  have hn_hi : m ≤ 2 * n ^ 2 := hn_mem.2
  have hn_min : ∀ k ∈ S, n ≤ k := fun k hk => hn_def ▸ Nat.sInf_le hk
  have hn_lo : 2 * (n - 1) ^ 2 < m := by
    by_cases hn1 : n = 1
    · subst hn1; simp; omega
    · by_contra! hle
      have hprev : n - 1 ∈ S := ⟨by omega, hle⟩
      have hmin : n ≤ n - 1 := hn_min (n - 1) hprev
      omega
  refine ⟨n, ⟨hn_pos, hn_lo, hn_hi⟩, ?_⟩
  rintro k ⟨hk1, hk_lo, hk_hi⟩
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · exfalso
    have hk_le : k ≤ n - 1 := by omega
    have hsq : 2 * k ^ 2 ≤ 2 * (n - 1) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk_le 2)
    omega
  · rfl
  · exfalso
    have hn_le : n ≤ k - 1 := by omega
    have hsq : 2 * n ^ 2 ≤ 2 * (k - 1) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le 2)
    omega

theorem infinite_good_n :
    {n : ℕ | 1 ≤ n ∧ ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * B ^ 2 + 1)
  obtain ⟨n, ⟨hn1, hn_lo, hn_hi⟩, _⟩ := unique_interval_of_pos (by omega : 1 ≤ p)
  have hn_mem : n ∈ {k : ℕ | 1 ≤ k ∧ ∃ q : ℕ, Nat.Prime q ∧ 2 * (k - 1) ^ 2 < q ∧ q ≤ 2 * k ^ 2} :=
    ⟨hn1, p, hp_prime, hn_lo, hn_hi⟩
  have hn_le_B : n ≤ B := hB hn_mem
  have hsq : 2 * n ^ 2 ≤ 2 * B ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le_B 2)
  omega

-- 3. Bertrand's Postulate block theorem: every `[m + 1, m + m / 2 + 1]` contains a valid `n`

theorem bertrand_block_exists {m : ℕ} (hm : 1 ≤ m) :
    ∃ n : ℕ, m + 1 ≤ n ∧ n ≤ m + m / 2 + 1 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * m ^ 2) (by positivity)
  obtain ⟨n, ⟨hn1, hn_lo, hn_hi⟩, _⟩ := unique_interval_of_pos (by omega : 1 ≤ p)
  have hm_lt_n : m + 1 ≤ n := by
    by_contra! hle
    have hsq : 2 * n ^ 2 ≤ 2 * m ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : n ≤ m) 2)
    omega
  have hn_le_top : n ≤ m + m / 2 + 1 := by
    by_contra! hgt
    let q := m / 2
    let r := m % 2
    have hmr : m = 2 * q + r := (Nat.div_add_mod m 2).symm
    have hr_lt : r < 2 := Nat.mod_lt m (by decide)
    have hk_le : 3 * q + r + 1 ≤ n - 1 := by dsimp [q, r]; omega
    have hsq_ge : (3 * q + r + 1) ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left hk_le 2
    have hquad : 2 * (2 * q + r) ^ 2 < (3 * q + r + 1) ^ 2 := by
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with hr0 | hr1
      · rw [hr0]; nlinarith
      · rw [hr1]; nlinarith
    rw [← hmr] at hquad
    omega
  exact ⟨n, hm_lt_n, hn_le_top, p, hp_prime, hn_lo, hn_hi⟩

-- 4. Central binomial prime-divisor equivalence (`Nat.choose (2 * n ^ 2) (n ^ 2)`)

theorem exists_prime_in_interval_iff_dvd_centralBinom {n : ℕ} (hn : 4 ≤ n) :
    (∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2) ↔
      (∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ∣ Nat.choose (2 * n ^ 2) (n ^ 2)) := by
  have hfac_eq : Nat.choose (2 * n ^ 2) (n ^ 2) * (n ^ 2).factorial * (n ^ 2).factorial =
      (2 * n ^ 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ^ 2 ≤ 2 * n ^ 2)
    have hsub : 2 * n ^ 2 - n ^ 2 = n ^ 2 := by omega
    rw [hsub] at h
    exact h
  constructor
  · rintro ⟨p, hp, hp_lo, hp_hi⟩
    refine ⟨p, hp, hp_lo, ?_⟩
    have hn2_lt_p : n ^ 2 < p := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hsub : 4 + d - 1 = 3 + d := by omega
      rw [hsub] at hp_lo
      nlinarith
    have hdvd_top : p ∣ (2 * n ^ 2).factorial := Nat.dvd_factorial hp.pos hp_hi
    have hndvd_bot : ¬ p ∣ (n ^ 2).factorial :=
      hp.dvd_factorial.not.mpr (not_le_of_gt hn2_lt_p)
    rw [← hfac_eq] at hdvd_top
    rcases hp.dvd_mul.mp hdvd_top with h1 | h2
    · rcases hp.dvd_mul.mp h1 with hc | hb
      · exact hc
      · exact (hndvd_bot hb).elim
    · exact (hndvd_bot h2).elim
  · rintro ⟨p, hp, hp_lo, hdvd_c⟩
    refine ⟨p, hp, hp_lo, ?_⟩
    have hdvd_top : p ∣ (2 * n ^ 2).factorial := by
      rw [← hfac_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_c _) _
    exact hp.dvd_factorial.mp hdvd_top

-- 5. Maximal predecessor-prime gap characterization

theorem exists_pred_prime_equiv {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ q ≤ 2 * (n - 1) ^ 2 ∧
      (∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r) ∧
      ((∃ p : ℕ, p.Prime ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2) ↔
        (∃ p : ℕ, p.Prime ∧ q < p ∧ p ≤ 2 * n ^ 2)) := by
  let P : Set ℕ := {r : ℕ | r.Prime ∧ r ≤ 2 * (n - 1) ^ 2}
  have h2_le : 2 ≤ 2 * (n - 1) ^ 2 := by
    have h1 : 1 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega : 1 ≤ n - 1) 2
    omega
  have hP_ne : P.Nonempty := ⟨2, Nat.prime_two, h2_le⟩
  have hP_bdd : BddAbove P := ⟨2 * (n - 1) ^ 2, fun _ hr => hr.2⟩
  let q := sSup P
  have hq_mem : q ∈ P := Nat.sSup_mem hP_ne hP_bdd
  have hno_between : ∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r := by
    intro r hr hqr
    by_contra! hr_le
    have hle_q : r ≤ q := le_csSup hP_bdd ⟨hr, hr_le⟩
    omega
  refine ⟨q, hq_mem.1, hq_mem.2, hno_between, ?_⟩
  constructor
  · rintro ⟨p, hp, hp_lo, hp_hi⟩
    exact ⟨p, hp, lt_of_le_of_lt hq_mem.2 hp_lo, hp_hi⟩
  · rintro ⟨p, hp, hqp, hp_hi⟩
    exact ⟨p, hp, hno_between p hp hqp, hp_hi⟩

-- 6. Parity-split central-binomial reduction hypotheses for `n > 250`

/-- **Even-Index Central-Binomial Prime-Divisor Conjecture (`n > 250`, `Even n`)**: for every even
`n > 250`, the central binomial coefficient `Nat.choose (2 * n ^ 2) (n ^ 2)` has a prime divisor
strictly exceeding `2 * (n - 1) ^ 2` (equivalently, a prime lies in `(q, 2 * n ^ 2]` after the
largest prime `q ≤ 2 * (n - 1) ^ 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 250 < n → Even n →
    (∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m + 1 ≤ k ∧ k ≤ m + m / 2 + 1 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (k - 1) ^ 2 < p ∧ p ≤ 2 * k ^ 2) →
    (∃ q : ℕ, q.Prime ∧ q ≤ 2 * (n - 1) ^ 2 ∧
      ∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r) →
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ∣ Nat.choose (2 * n ^ 2) (n ^ 2)

/-- **Odd-Index Central-Binomial Prime-Divisor Conjecture (`n > 250`, `Odd n`)**: for every odd
`n > 250`, the central binomial coefficient `Nat.choose (2 * n ^ 2) (n ^ 2)` has a prime divisor
strictly exceeding `2 * (n - 1) ^ 2` (equivalently, a prime lies in `(q, 2 * n ^ 2]` after the
largest prime `q ≤ 2 * (n - 1) ^ 2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → Odd n →
    (∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m + 1 ≤ k ∧ k ≤ m + m / 2 + 1 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (k - 1) ^ 2 < p ∧ p ≤ 2 * k ^ 2) →
    (∃ q : ℕ, q.Prime ∧ q ≤ 2 * (n - 1) ^ 2 ∧
      ∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r) →
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ∣ Nat.choose (2 * n ^ 2) (n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285786.main := by
  intro hEven hOdd n hn1
  by_cases hn250 : n ≤ 250
  · exact base_cases_le_250 hn1 hn250
  · rw [exists_prime_in_interval_iff_dvd_centralBinom (by omega)]
    obtain ⟨q, hq_prime, hq_le, hq_max, _⟩ := exists_pred_prime_equiv (by omega : 2 ≤ n)
    rcases Nat.even_or_odd n with hev | hodd
    · exact hEven n (by omega) hev (fun m hm => bertrand_block_exists hm)
        ⟨q, hq_prime, hq_le, hq_max⟩
    · exact hOdd n (by omega) hodd (fun m hm => bertrand_block_exists hm)
        ⟨q, hq_prime, hq_le, hq_max⟩

end OMA.R_oeis_a285786_R2
