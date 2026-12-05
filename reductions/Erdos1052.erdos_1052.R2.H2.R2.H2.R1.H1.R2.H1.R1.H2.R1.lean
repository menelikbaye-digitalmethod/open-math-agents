import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H2
-- Credit: @devallibus
-- uses note #287665

/-!
# Mod-8 valuation lock, Fermat-seed exclusion, and Mersenne seed-companion extraction

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H2` (bounding the smaller fork
child `p < r` of an even-exponent seed prime `q ∣ 2 ^ a + 1` when `ordCompl[2] (1 + p) ≤ K`):

1. **Unconditional elimination of `p % 8 ≠ 7` (`p ≡ 1, 3, 5 (mod 8)`)**:
   Whenever `p % 8 ≠ 7`, `¬ 8 ∣ 1 + p`, forcing `(1 + p).factorization 2 ≤ 2` and hence
   `1 + p = 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) ≤ 4 * K` (`p ≤ 4 * K`).
   Only `p % 8 = 7` with `3 ≤ (1 + p).factorization 2` remains.
2. **Unconditional elimination of Fermat-prime seeds (`q = 2 ^ a + 1`)**:
   When `Even a` and `5 ≤ a`, `a - 1` is odd; if `q = 2 ^ a + 1`, then `p ∣ 1 + q = 2 * (2 ^ (a - 1) + 1)`
   implies `p ∣ 2 ^ (a - 1) + 1`, so `-2` is a square modulo `p` (`p > 3`), forcing `p % 8 ∈ {1, 3}`
   and contradicting `p % 8 = 7`. Thus `q < 2 ^ a + 1` in every remaining case.
3. **Unconditional Mersenne-child cofactor bound and second seed-prime extraction (`H1`)**:
   When `ordCompl[2] (1 + p) = 1`, `1 + p = 2 ^ v` is a Mersenne shift with `3 ≤ v`, `v.Prime`,
   `Odd v`, and `p % 3 = 1`. Since `2 ^ v ≡ 1 [MOD p]` and `p ∣ (1 + q) * ((2 ^ a + 1) / q) =
   2 ^ a + ((2 ^ a + 1) / q + 1)`, reducing `a` modulo `v` yields `p ∣ 2 ^ (a % v) + (2 ^ a + 1) / q + 1`,
   proving `p ≤ 2 * ((2 ^ a + 1) / q) + 3`. Hence large Mersenne `p` forces a large cofactor
   `(2 ^ a + 1) / q`, extracting a second distinct seed prime `z ∈ S` (`z ≠ q`, `q * z ∣ 2 ^ a + 1`,
   `z % 4 = 1`, `(1 + z).factorization 2 = 1`) and reducing the Mersenne branch to bounding `min p z`.
4. **Odd-part core dichotomy for `1 < ordCompl[2] (1 + p) ≤ K` (`H2` and `H3`)**:
   - `H2`: `ordCompl[2] (1 + p)` shares a prime factor `ℓ ≤ K` with the powerful core `c`.
   - `H3`: `ordCompl[2] (1 + p)` is coprime to `c`, which we prove forces `Squarefree (ordCompl[2] (1 + p))`
     and places every prime factor `ℓ` of `ordCompl[2] (1 + p)` in `S` as a non-seed unique-parent
     descendant `3 ≤ ℓ ≤ K` avoiding `{q, p, r}`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
  (sq_dvd_succ_dvd_core mem_S_of_dvd_succ)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
  (mod_four_and_val_two_of_dvd_two_pow_even_add_one unique_parent_and_nonseed)

/-- Mersenne-leaf fork child (`ordCompl[2] (1 + p) = 1`, `1 + p = 2 ^ v` with odd prime `v ≥ 3`,
`p % 8 = 7`, `p % 3 = 1`) paired with a second distinct seed prime `z ∈ S` (`q * z ∣ 2 ^ a + 1`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      6 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q < 2 ^ a + 1 → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → p < r → r < q →
      p % 8 = 7 → p % 3 = 1 → ordCompl[2] (1 + p) = 1 →
      (1 + p).factorization 2 ≥ 3 → ((1 + p).factorization 2).Prime →
      1 + p = 2 ^ (1 + p).factorization 2 →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      ∀ z ∈ S, 3 < z → z ≠ q → q * z ∣ 2 ^ a + 1 → z % 4 = 1 → (1 + z).factorization 2 = 1 →
      min p z ≤ B

/-- Core-sharing bounded odd-part branch: `1 < ordCompl[2] (1 + p) ≤ K`, `p % 8 = 7`, `q < 2 ^ a + 1`,
and `ordCompl[2] (1 + p)` shares a prime factor `ℓ ≤ K` with the fixed powerful core `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      6 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q < 2 ^ a + 1 → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → p < r → r < q →
      p % 8 = 7 → 3 ≤ (1 + p).factorization 2 →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      1 < ordCompl[2] (1 + p) → ordCompl[2] (1 + p) ≤ K →
      (∃ ℓ ∈ c.primeFactors, 3 ≤ ℓ ∧ ℓ ≤ K ∧ ℓ ∣ ordCompl[2] (1 + p)) →
      p ≤ B

/-- Core-coprime bounded odd-part branch: `1 < ordCompl[2] (1 + p) ≤ K` is squarefree and every prime
factor `ℓ` of `ordCompl[2] (1 + p)` lies in `S` as a unique-parent non-seed descendant `3 ≤ ℓ ≤ K`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      6 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q < 2 ^ a + 1 → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → p < r → r < q →
      p % 8 = 7 → 3 ≤ (1 + p).factorization 2 →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      1 < ordCompl[2] (1 + p) → ordCompl[2] (1 + p) ≤ K →
      Nat.Coprime (ordCompl[2] (1 + p)) c →
      Squarefree (ordCompl[2] (1 + p)) →
      (ordCompl[2] (1 + p)).primeFactors.Nonempty →
      (∀ ℓ ∈ (ordCompl[2] (1 + p)).primeFactors,
        ℓ ∈ S ∧ 3 ≤ ℓ ∧ ℓ ≤ K ∧ ¬ ℓ ∣ 2 ^ a + 1 ∧
        ℓ ≠ q ∧ ℓ ≠ p ∧ ℓ ≠ r ∧ ∀ s ∈ S.erase p, ¬ ℓ ∣ 1 + s) →
      p ≤ B

/-- Whenever `p % 8 ≠ 7` and `ordCompl[2] (1 + p) ≤ K`, `v_2(1 + p) ≤ 2` forces `p ≤ 4 * K`. -/
theorem le_four_mul_of_mod_eight_ne_seven {p K : ℕ}
    (hmod : p % 8 ≠ 7) (hord : ordCompl[2] (1 + p) ≤ K) :
    p ≤ 4 * K := by
  have hnot8 : ¬ 2 ^ 3 ∣ 1 + p := by
    rw [show (2 : ℕ) ^ 3 = 8 by decide]
    omega
  have hv_lt : (1 + p).factorization 2 < 3 := by
    by_contra! hge
    exact hnot8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge)
  have hpow_le : 2 ^ (1 + p).factorization 2 ≤ 4 := by
    calc 2 ^ (1 + p).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 := by decide
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hprod : 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) ≤ 4 * K :=
    Nat.mul_le_mul hpow_le hord
  omega

/-- Every prime `p > 3` dividing `2 ^ E + 1` with `Odd E` satisfies `p % 8 = 1 ∨ p % 8 = 3`. -/
theorem mod_eight_of_dvd_two_pow_odd_add_one {p E : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hE : Odd E) (hdvd : p ∣ 2 ^ E + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hE
  have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hpow : (2 : ZMod p) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    rw [← pow_add]
    have hexp : k + 1 + (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hexp, pow_succ, hpow]
    ring
  exact (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp hsq

/-- Fermat-prime seeds `q = 2 ^ a + 1` are impossible when `Even a` (`5 ≤ a`) and a fork child
`p > 3` of `1 + q` satisfies `p % 8 = 7`. -/
theorem seed_lt_two_pow_add_one {a q p : ℕ}
    (ha : 5 ≤ a) (heven : Even a) (hq_seed : q ∣ 2 ^ a + 1)
    (hp : p.Prime) (hp3 : 3 < p) (hp8 : p % 8 = 7) (hp_dvd : p ∣ 1 + q) :
    q < 2 ^ a + 1 := by
  have hle : q ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hq_seed
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [heq] at hp_dvd
  have hrew : 1 + (2 ^ a + 1) = 2 * (2 ^ (a - 1) + 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha1, pow_succ]
    ring
  rw [hrew] at hp_dvd
  have hcop : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd
      omega
  have hp_odd_seed : p ∣ 2 ^ (a - 1) + 1 := hcop.dvd_of_dvd_mul_left hp_dvd
  have ha_odd : Odd (a - 1) := by
    obtain ⟨m, rfl⟩ := heven
    refine ⟨m - 1, ?_⟩
    omega
  rcases mod_eight_of_dvd_two_pow_odd_add_one hp hp3 ha_odd hp_odd_seed with h1 | h3 <;> omega

/-- If `1 + p = 2 ^ v` for a prime `p > 3`, then `3 ≤ v`, `v.Prime`, and `p % 3 = 1`. -/
theorem mersenne_exponent_prime_and_mod_three {p v : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpv : 1 + p = 2 ^ v) :
    3 ≤ v ∧ v.Prime ∧ p % 3 = 1 := by
  have hv3 : 3 ≤ v := by
    by_contra! hlt
    interval_cases v <;> omega
  have hv_prime : v.Prime := by
    by_contra hnotp
    let d := v.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ v := Nat.minFac_dvd v
    have hd_lt : d < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hnotp (heq ▸ hd_prime)
    obtain ⟨t, hvt⟩ := hd_dvd
    have hd2 : 2 ≤ d := hd_prime.two_le
    have hd_pow_gt : 4 ≤ 2 ^ d := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) hd2
    have hdiv_all : ∀ n : ℕ, 2 ^ d - 1 ∣ (2 ^ d) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : 1 ≤ (2 ^ d) ^ n := Nat.one_le_pow n (2 ^ d) (Nat.two_pow_pos d)
        have h2 : (2 ^ d) ^ n ≤ (2 ^ d) ^ n * 2 ^ d :=
          Nat.le_mul_of_pos_right ((2 ^ d) ^ n) (Nat.two_pow_pos d)
        have hstep : (2 ^ d) ^ (n + 1) - 1 =
            (2 ^ d) ^ n * (2 ^ d - 1) + ((2 ^ d) ^ n - 1) := by
          rw [pow_succ, Nat.mul_sub, mul_one]
          omega
        rw [hstep]
        exact dvd_add (dvd_mul_left _ _) ih
    have hdiv_pow : 2 ^ d - 1 ∣ 2 ^ v - 1 := by
      have h := hdiv_all t
      rwa [← pow_mul, ← hvt] at h
    have hp_eq : 2 ^ v - 1 = p := by omega
    rw [hp_eq] at hdiv_pow
    have hlt_p : 2 ^ d - 1 < p := by
      have hpow_lt : 2 ^ d < 2 ^ v := Nat.pow_lt_pow_right (by decide) hd_lt
      omega
    rcases hp.eq_one_or_self_of_dvd (2 ^ d - 1) hdiv_pow with h1 | hself <;> omega
  have hv_odd : Odd v := hv_prime.odd_of_ne_two (by omega)
  have h3_dvd : 3 ∣ 2 ^ v + 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.three_dvd_two_pow_odd_add_one hv_odd
  exact ⟨hv3, hv_prime, by omega⟩

/-- Key congruence bound for Mersenne fork children: when `1 + p = 2 ^ v` (`2 ≤ v`),
`q ∣ 2 ^ a + 1`, and `p ∣ 1 + q`, reducing `a` modulo `v` forces `p ≤ 2 * ((2 ^ a + 1) / q) + 3`. -/
theorem mersenne_child_le_seed_cofactor {a q p v : ℕ}
    (hv : 2 ≤ v) (hq_seed : q ∣ 2 ^ a + 1) (hp_dvd : p ∣ 1 + q) (hpv : 1 + p = 2 ^ v) :
    p ≤ 2 * ((2 ^ a + 1) / q) + 3 := by
  let w := (2 ^ a + 1) / q
  have hqw : q * w = 2 ^ a + 1 := Nat.mul_div_cancel' hq_seed
  have hp_sum : p ∣ 2 ^ a + (w + 1) := by
    have hmul : p ∣ (1 + q) * w := dvd_mul_of_dvd_left hp_dvd w
    have hrew : (1 + q) * w = 2 ^ a + (w + 1) := by
      calc (1 + q) * w = w + q * w := by ring
        _ = w + (2 ^ a + 1) := by rw [hqw]
        _ = 2 ^ a + (w + 1) := by ring
    rwa [hrew] at hmul
  have hmod_v : Nat.ModEq p (2 ^ v) 1 := by
    change (2 ^ v) % p = 1 % p
    rw [← hpv, show 1 + p = p + 1 by omega, Nat.add_mod_left]
  have ha_mod : Nat.ModEq p (2 ^ a) (2 ^ (a % v)) := by
    conv_lhs => rw [← Nat.div_add_mod a v, pow_add, pow_mul]
    simpa using (hmod_v.pow (a / v)).mul_right (2 ^ (a % v))
  have hsum_mod : Nat.ModEq p (2 ^ a + (w + 1)) (2 ^ (a % v) + (w + 1)) :=
    ha_mod.add_right (w + 1)
  have hp_rem : p ∣ 2 ^ (a % v) + (w + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← hsum_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact hp_sum
  have hp_le_rem : p ≤ 2 ^ (a % v) + (w + 1) := Nat.le_of_dvd (by positivity) hp_rem
  have hrem_lt : a % v < v := Nat.mod_lt a (by omega)
  have hpow_rem : 2 ^ (a % v) ≤ 2 ^ (v - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpv_split : 1 + p = 2 * 2 ^ (v - 1) := by
    have hv_eq : v = (v - 1) + 1 := by omega
    conv_lhs => rw [hpv, hv_eq, pow_succ]
    ring
  omega

/-- When `(2 ^ a + 1) / q` exceeds `c * ∏_{3 ≤ z ≤ M, z prime} z`, the seed `2 ^ a + 1` contains a
second distinct prime `z ∈ S` with `M < z`. -/
theorem exists_large_seed_companion_of_cofactor_gt {a c q M : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : 0 < c) (hqS : q ∈ S) (hq_seed : q ∣ 2 ^ a + 1)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hseed_rhs : 2 ^ a + 1 ∣ c * ∏ s ∈ S, s)
    (hlarge : c * (∏ z ∈ (Finset.Icc 3 M).filter Nat.Prime, z) < (2 ^ a + 1) / q) :
    ∃ z ∈ S, M < z ∧ z ≠ q ∧ z ∣ 2 ^ a + 1 := by
  let w := (2 ^ a + 1) / q
  have hqw : q * w = 2 ^ a + 1 := Nat.mul_div_cancel' hq_seed
  have hqp : q.Prime := (hS q hqS).1
  have hsplitS : q * (∏ s ∈ S.erase q, s) = ∏ s ∈ S, s :=
    Finset.mul_prod_erase S (fun s => s) hqS
  have hqw_dvd : q * w ∣ q * (c * ∏ s ∈ S.erase q, s) := by
    rw [hqw, show q * (c * ∏ s ∈ S.erase q, s) = c * (q * ∏ s ∈ S.erase q, s) by ring, hsplitS]
    exact hseed_rhs
  have hw_erase : w ∣ c * ∏ s ∈ S.erase q, s :=
    Nat.dvd_of_mul_dvd_mul_left hqp.pos hqw_dvd
  let A := (S.erase q).filter (fun z => z ∣ 2 ^ a + 1)
  have hA_sub : A ⊆ S.erase q := Finset.filter_subset _ _
  have hcop : Nat.Coprime w (∏ s ∈ (S.erase q) \ A, s) := by
    refine Nat.Coprime.prod_right fun s hs => ?_
    obtain ⟨hs_er, hs_notA⟩ := Finset.mem_sdiff.mp hs
    have hsp : s.Prime := (hS s (Finset.mem_of_mem_erase hs_er)).1
    refine hsp.coprime_iff_not_dvd.mpr (fun hd => ?_) |>.symm
    exact hs_notA (Finset.mem_filter.mpr ⟨hs_er, hd.trans (hqw ▸ dvd_mul_left w q)⟩)
  have hsdiff : (∏ s ∈ (S.erase q) \ A, s) * (∏ s ∈ A, s) = ∏ s ∈ S.erase q, s :=
    Finset.prod_sdiff hA_sub
  have hw_A : w ∣ c * ∏ s ∈ A, s := by
    rw [← hsdiff, show c * ((∏ s ∈ (S.erase q) \ A, s) * (∏ s ∈ A, s)) =
      (c * ∏ s ∈ A, s) * (∏ s ∈ (S.erase q) \ A, s) by ring] at hw_erase
    exact hcop.dvd_of_dvd_mul_right hw_erase
  by_contra! hnone
  have hA_small : A ⊆ (Finset.Icc 3 M).filter Nat.Prime := by
    intro z hz
    obtain ⟨hz_er, hz_seed⟩ := Finset.mem_filter.mp hz
    have hz_ne_q : z ≠ q := Finset.ne_of_mem_erase hz_er
    have hzS : z ∈ S := Finset.mem_of_mem_erase hz_er
    have hzp : z.Prime := (hS z hzS).1
    have hz2 : z ≠ 2 := fun h2 =>
      (hS z hzS).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have hz3 : 3 ≤ z := by have := hzp.two_le; omega
    have hzM : z ≤ M := by
      by_contra! hgt
      exact hnone z hzS hgt hz_ne_q hz_seed
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz3, hzM⟩, hzp⟩
  have hw_bound : w ∣ c * (∏ z ∈ (Finset.Icc 3 M).filter Nat.Prime, z) :=
    hw_A.trans (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset A _ (fun z => z) hA_small))
  have hpos : 0 < c * (∏ z ∈ (Finset.Icc 3 M).filter Nat.Prime, z) :=
    Nat.mul_pos hc (Finset.prod_pos fun _ hz => (Finset.mem_filter.mp hz).2.pos)
  exact hlarge.not_ge (Nat.le_of_dvd hpos hw_bound)

/-- When `ordCompl[2] (1 + p)` is coprime to `c` and `1 < ordCompl[2] (1 + p) ≤ K`, it is squarefree
and every prime factor lies in `S` as a unique-parent non-seed descendant avoiding `{q, p, r}`. -/
theorem ordCompl_coprime_core_structure {a c q p r K : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hq_seed : q ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hp_ns : ¬ p ∣ 2 ^ a + 1)
    (huniq : ∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s)
    (hm_gt : 1 < ordCompl[2] (1 + p)) (hm_le : ordCompl[2] (1 + p) ≤ K)
    (hcop : Nat.Coprime (ordCompl[2] (1 + p)) c) :
    Squarefree (ordCompl[2] (1 + p)) ∧
    (ordCompl[2] (1 + p)).primeFactors.Nonempty ∧
    ∀ ℓ ∈ (ordCompl[2] (1 + p)).primeFactors,
      ℓ ∈ S ∧ 3 ≤ ℓ ∧ ℓ ≤ K ∧ ¬ ℓ ∣ 2 ^ a + 1 ∧
      ℓ ≠ q ∧ ℓ ≠ p ∧ ℓ ≠ r ∧ ∀ s ∈ S.erase p, ¬ ℓ ∣ 1 + s := by
  let m := ordCompl[2] (1 + p)
  have hm_pos : 0 < m := by omega
  have hm_dvd : m ∣ 1 + p := Nat.ordCompl_dvd (1 + p) 2
  have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hsqf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro ℓ hℓ hsq
    have hℓ_m : ℓ ∣ m := (dvd_mul_left ℓ ℓ).trans hsq
    have hℓ2 : ℓ ≠ 2 := fun h2 => hm_not2 (h2 ▸ hℓ_m)
    have hℓ_sq_p : ℓ ^ 2 ∣ 1 + p := by
      rw [pow_two]
      exact hsq.trans hm_dvd
    have hℓ_c : ℓ ∣ c := sq_dvd_succ_dvd_core hS hbal hpS hℓ hℓ2 hℓ_sq_p
    exact hℓ.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hℓ_m hℓ_c)
  have hnonempty : m.primeFactors.Nonempty := by
    refine ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩⟩
  refine ⟨hsqf, hnonempty, ?_⟩
  intro ℓ hℓ_mem
  have hℓP : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ_mem
  have hℓ_m : ℓ ∣ m := Nat.dvd_of_mem_primeFactors hℓ_mem
  have hℓ2 : ℓ ≠ 2 := fun h2 => hm_not2 (h2 ▸ hℓ_m)
  have hℓ3 : 3 ≤ ℓ := by have := hℓP.two_le; omega
  have hℓK : ℓ ≤ K := (Nat.le_of_dvd hm_pos hℓ_m).trans hm_le
  have hℓ_nc : ¬ ℓ ∣ c := fun hℓc =>
    hℓP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hℓ_m hℓc)
  have hℓ_p : ℓ ∣ 1 + p := hℓ_m.trans hm_dvd
  have hℓS : ℓ ∈ S := mem_S_of_dvd_succ hS hbal hpS hℓP hℓ2 hℓ_nc hℓ_p
  obtain ⟨hℓ_ns, hℓ_uniq⟩ := unique_parent_and_nonseed ha hc hS hbal hpS hℓS hℓ_p
  have hℓq : ℓ ≠ q := fun heq => hℓ_ns (heq ▸ hq_seed)
  have hℓp_ne : ℓ ≠ p := by
    intro heq
    rw [heq] at hℓ_p
    have hd1 : p ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hℓ_p
    exact (hS p hpS).1.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hpq_ne : p ≠ q := fun heq => hp_ns (heq ▸ hq_seed)
  have hℓr_ne : ℓ ≠ r := by
    intro heq
    rw [heq] at hℓ_p
    exact (huniq p (Finset.mem_erase.mpr ⟨hpq_ne, hpS⟩)).2 hℓ_p
  exact ⟨hℓS, hℓ3, hℓK, hℓ_ns, hℓq, hℓp_ne, hℓr_ne, hℓ_uniq⟩

/-- All three hypotheses are formally necessary consequences of the target step. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hpow
    obtain ⟨B, hB⟩ := h c hc hpow 1
    refine ⟨B, ?_⟩
    intro a S b u ha6 heven hcard hsub hS hbal q hqS hq3 _ hq_seed hq4 hqv
      p r hpS hrS _ hpr hrq _ _ hord1 _ _ _ hp_ns hr_ns huniq hpr_ord
      z _ _ _ _ _ _
    exact (min_le_left p z).trans (hB a S (by omega) heven hcard hsub hS hbal
      q hqS hq3 hq_seed hq4 hqv p r hpS hrS hpr hrq hp_ns hr_ns huniq
      (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2)) (by omega))
  · intro c hc hpow K
    obtain ⟨B, hB⟩ := h c hc hpow K
    refine ⟨B, ?_⟩
    intro a S b u ha6 heven hcard hsub hS hbal q hqS hq3 _ hq_seed hq4 hqv
      p r hpS hrS _ hpr hrq _ _ hp_ns hr_ns huniq hpr_ord _ hordK _
    exact hB a S (by omega) heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
      p r hpS hrS hpr hrq hp_ns hr_ns huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2)) hordK
  · intro c hc hpow K
    obtain ⟨B, hB⟩ := h c hc hpow K
    refine ⟨B, ?_⟩
    intro a S b u ha6 heven hcard hsub hS hbal q hqS hq3 _ hq_seed hq4 hqv
      p r hpS hrS _ hpr hrq _ _ hp_ns hr_ns huniq hpr_ord _ hordK _ _ _ _
    exact hB a S (by omega) heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
      p r hpS hrS hpr hrq hp_ns hr_ns huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2)) hordK

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro hmers hcore hcoprime c hc hpow K
  obtain ⟨B₁, hB₁⟩ := hmers c hc hpow
  obtain ⟨B₂, hB₂⟩ := hcore c hc hpow K
  obtain ⟨B₃, hB₃⟩ := hcoprime c hc hpow K
  let M := max B₁ 3
  let W := c * (∏ z ∈ (Finset.Icc 3 M).filter Nat.Prime, z)
  let B₀ := max (max (4 * K) (2 * W + 3)) 3
  refine ⟨max (max B₁ (max B₂ B₃)) B₀, ?_⟩
  intro a S b u ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
    p r hpS hrS hpr hrq hp_ns hr_ns huniq hpr_dvd hordK
  by_cases hp3 : p ≤ 3
  · exact hp3.trans ((le_max_right _ _).trans (le_max_right _ _))
  push Not at hp3
  by_cases hp8_ne : p % 8 ≠ 7
  · have hle4K := le_four_mul_of_mod_eight_ne_seven hp8_ne hordK
    exact hle4K.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  push Not at hp8_ne
  have ha6 : 6 ≤ a := by
    obtain ⟨t, rfl⟩ := heven
    omega
  have hpp : p.Prime := (hS p hpS).1
  have hrp : r.Prime := (hS r hrS).1
  have hqp : q.Prime := (hS q hqS).1
  have hv_ge3 : 3 ≤ (1 + p).factorization 2 := by
    have h8 : 2 ^ 3 ∣ 1 + p := by
      rw [show (2 : ℕ) ^ 3 = 8 by decide]
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h8
  have hq_lt : q < 2 ^ a + 1 :=
    seed_lt_two_pow_add_one ha heven hq_seed hpp hp3 hp8_ne ((dvd_mul_right p r).trans hpr_dvd)
  have hp_cop2 : Nat.Coprime p 2 :=
    hpp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_two.dvd_iff_eq hpp.ne_one).mp hd
      omega
  have hr_cop2 : Nat.Coprime r 2 :=
    hrp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_two.dvd_iff_eq hrp.ne_one).mp hd
      omega
  have hpr_ord : p * r ∣ ordCompl[2] (1 + q) := by
    have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [← hproj] at hpr_dvd
    exact ((hp_cop2.mul_left hr_cop2).pow_right _).dvd_of_dvd_mul_left hpr_dvd
  have hm_pos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega)
  by_cases hm1 : ordCompl[2] (1 + p) = 1
  · have hpv : 1 + p = 2 ^ (1 + p).factorization 2 := by
      have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      simpa [hm1] using hproj.symm
    obtain ⟨_, hv_prime, hp_mod3⟩ := mersenne_exponent_prime_and_mod_three hpp hp3 hpv
    by_cases hw_le : (2 ^ a + 1) / q ≤ W
    · have hp_le := mersenne_child_le_seed_cofactor (by omega) hq_seed
        ((dvd_mul_right p r).trans hpr_dvd) hpv
      have hp_le_W : p ≤ 2 * W + 3 := by omega
      exact hp_le_W.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · push Not at hw_le
      have hfull := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal
      obtain ⟨z, hzS, hMz, hzq, hz_seed⟩ :=
        exists_large_seed_companion_of_cofactor_gt (by omega) hc.pos hqS hq_seed hS
          ((dvd_mul_right _ _).trans hfull) hw_le
      have hzp : z.Prime := (hS z hzS).1
      have hz3 : 3 < z := lt_of_le_of_lt (le_max_right B₁ 3) hMz
      have hB1_lt_z : B₁ < z := lt_of_le_of_lt (le_max_left B₁ 3) hMz
      obtain ⟨hz4, hzv⟩ :=
        mod_four_and_val_two_of_dvd_two_pow_even_add_one hzp (by omega) heven hz_seed
      have hqz : q * z ∣ 2 ^ a + 1 := by
        have hcop_qz : Nat.Coprime q z :=
          hqp.coprime_iff_not_dvd.mpr fun hd => hzq ((hzp.dvd_iff_eq hqp.ne_one).mp hd)
        exact hcop_qz.mul_dvd_of_dvd_of_dvd hq_seed hz_seed
      have hmin_le := hB₁ a S ha6 heven hcard hsub hS hbal q hqS hq3 hq_lt hq_seed hq4 hqv
        p r hpS hrS hp3 hpr hrq hp8_ne hp_mod3 hm1 hv_ge3 hv_prime hpv
        hp_ns hr_ns huniq hpr_ord z hzS hz3 hzq hqz hz4 hzv
      have hp_le_B1 : p ≤ B₁ := by omega
      exact hp_le_B1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hm_gt1 : 1 < ordCompl[2] (1 + p) := by omega
    by_cases hcop_mc : Nat.Coprime (ordCompl[2] (1 + p)) c
    · obtain ⟨hsqf, hne_pf, hdesc⟩ :=
        ordCompl_coprime_core_structure (by omega) hc hS hbal hq_seed hpS hp_ns huniq
          hm_gt1 hordK hcop_mc
      have hp_le_B3 := hB₃ a S ha6 heven hcard hsub hS hbal q hqS hq3 hq_lt hq_seed hq4 hqv
        p r hpS hrS hp3 hpr hrq hp8_ne hv_ge3 hp_ns hr_ns huniq hpr_ord
        hm_gt1 hordK hcop_mc hsqf hne_pf hdesc
      exact hp_le_B3.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    · obtain ⟨ℓ, hℓP, hℓ_m, hℓ_c⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop_mc
      have hℓ_ne2 : ℓ ≠ 2 := fun h2 => by
        obtain ⟨k, hk⟩ := hc
        have : 2 ∣ c := h2 ▸ hℓ_c
        omega
      have hℓ3 : 3 ≤ ℓ := by have := hℓP.two_le; omega
      have hℓK : ℓ ≤ K := (Nat.le_of_dvd hm_pos hℓ_m).trans hordK
      have hℓ_pf : ℓ ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓP, hℓ_c, hc.pos.ne'⟩
      have hp_le_B2 := hB₂ a S ha6 heven hcard hsub hS hbal q hqS hq3 hq_lt hq_seed hq4 hqv
        p r hpS hrS hp3 hpr hrq hp8_ne hv_ge3 hp_ns hr_ns huniq hpr_ord
        hm_gt1 hordK ⟨ℓ, hℓ_pf, hℓ3, hℓK, hℓ_m⟩
      exact hp_le_B2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H2_R1
