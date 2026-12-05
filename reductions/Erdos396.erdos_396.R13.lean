import FormalConjectures.ErdosProblems.«396»

-- Reduction Erdos396.erdos_396.R13 of Erdős Problem 396
-- Credit: @TheBarLab

/-!
# Erdős 396: Unified Small/Medium-Prime Elimination, Quadratic-Shell Automatic Carries `(√n, √(2n)]`, and Sub-Square-Root Cofactor Digit Reduction (`R13`)

We reduce `Erdos396.erdos_396` directly at depth 0 by proving six unconditional arithmetic theorems
from first principles:

1. **Exact Kummer carry identity (`centralBinom_factorization_eq_carries`)**:
   For every prime `p` and `n : ℕ`,
   `(Nat.centralBinom n).factorization p = ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card`.
2. **Unified small-prime elimination (`small_prime_eliminated`)**:
   For every prime `p ≤ k + 1` (including `p = 2`) with `p ^ (k + 1) ∣ M` and `0 < r`,
   `n = M * r - 1` automatically satisfies
   `(Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p`.
3. **Primorial medium-prime elimination (`primorial_not_dvd_window`)**:
   Multiplying `(k + 2)! ^ (k + 1)` by the primorial `P_B = ∏ p ∈ (Ioc (k + 2) B).filter Nat.Prime, p`
   guarantees `¬ p ∣ n - i` for all primes `k + 1 < p ≤ B` and all `i ≤ k`.
4. **Large-prime single-factor isolation (`large_prime_descFactorial_factorization`)**:
   Every prime `p > k + 1` divides at most one factor `n - i` (`i ≤ k`), isolating
   `(Nat.descFactorial n (k + 1)).factorization p = (n - i).factorization p`.
5. **Quadratic-shell automatic carry (`quadratic_shell_auto_carry`)**:
   Every prime `p` in the band `n < p ^ 2 ≤ 2 * n` (i.e., `√n < p ≤ √(2n)`) automatically
   produces a Kummer carry at position `j = 2`, giving `1 ≤ (Nat.centralBinom n).factorization p`
   with **no** base-`p` digit condition required.
6. **Sub-square-root cofactor high-digit carry theorem (`cofactor_digit_gives_one_le_centralBinom`)**:
   Whenever `p > k + 1`, `i ≤ k`, `p ∣ n - i`, and `(n - i) / p` has a base-`p` digit `≥ p / 2`,
   position `r + 2` carries and `1 ≤ (Nat.centralBinom n).factorization p`.

This splits `Erdos396.erdos_396` cleanly at depth 0 into:
- `H1`: Prime-square sieve bound on `B`-smooth shifted progressions `M * (t + 1) - 1 - i`
  (`bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T))`);
- `H2`: Core existence of a survivor set `G ⊆ range T` beating the square-sieve bound above some
  cutoff `B ≥ k + 2` such that every `n - i` is `√(2n)`-smooth (`p ^ 2 ≤ 2 * n`) and every prime
  divisor `p` in the sub-square-root band `B < p`, `p ^ 2 ≤ n` has a base-`p` digit `≥ p / 2` in
  its cofactor `(n - i) / p` (with the entire `(√n, √(2n)]` shell already discharged automatically).
-/

namespace OMA.R_Erdos396_erdos_396_R13

open scoped BigOperators Classical
open Finset

/-- Prime-square sieve bound for `B`-smooth moduli `M` on shifted windows `M * (t + 1) - 1 - i`. -/
def H1 : Prop :=
  ∀ k B M T : ℕ, k + 1 < M → 2 ≤ B → k < B →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T)) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Core: existence of a `√(2n)`-smooth, sub-`√n` high-digit survivor set `G ⊆ range T` beating
the prime-square sieve bound above some cutoff `B ≥ k + 2` (with `(√n, √(2n)]` handled
automatically by `quadratic_shell_auto_carry`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k + 2 ≤ B ∧
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
    ∃ T : ℕ, 0 < T ∧
      ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
        (k + 1) * (T / B + Nat.sqrt (M * T)) < G.card ∧
        ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
          (p ^ 2 ≤ M * (t + 1) - 1 →
            ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p))

theorem centralBinom_factorization_eq_carries {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul n]
  rw [padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1)
    (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, two_mul]
  omega

/-- If `p ^ (k + 1) ∣ M`, `0 < M`, and `0 < r`, then `M * r - 1 - i` has the exact same `p`-adic
valuation as `i + 1` for every `i < k + 1`. -/
lemma factorization_window_eq_succ' {p k M r i : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hpM : p ^ (k + 1) ∣ M) (hr : 0 < r) (hi : i < k + 1) :
    (M * r - 1 - i).factorization p = (i + 1).factorization p := by
  have hlt_pow : i + 1 < p ^ (k + 1) := by
    have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hp2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hpMr : p ^ (k + 1) ∣ M * r := hpM.mul_right r
  have hMr_ge : p ^ (k + 1) ≤ M * r := Nat.le_of_dvd (Nat.mul_pos hM hr) hpMr
  have hsum : (M * r - 1 - i) + (i + 1) = M * r := by omega
  have hpos_win : M * r - 1 - i ≠ 0 := by omega
  set v := (i + 1).factorization p
  have hv_lt : v < k + 1 := by
    by_contra hge
    push Not at hge
    have hd1 : p ^ (k + 1) ∣ p ^ v := Nat.pow_dvd_pow p hge
    have hd2 : p ^ v ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) (hd1.trans hd2)
    omega
  have hv_le : v ≤ (M * r - 1 - i).factorization p := by
    refine (hp.pow_dvd_iff_le_factorization hpos_win).mp ?_
    have hd1 : p ^ v ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
    have hd2 : p ^ v ∣ M * r := (Nat.pow_dvd_pow p (by omega)).trans hpMr
    exact (Nat.dvd_add_iff_left hd1).mpr (hsum.symm ▸ hd2)
  have hle_v : (M * r - 1 - i).factorization p ≤ v := by
    by_contra hgt
    push Not at hgt
    have hv1 : v + 1 ≤ (M * r - 1 - i).factorization p := by omega
    have hd1 : p ^ (v + 1) ∣ M * r - 1 - i :=
      (hp.pow_dvd_iff_le_factorization hpos_win).mpr hv1
    have hd2 : p ^ (v + 1) ∣ M * r := (Nat.pow_dvd_pow p (by omega)).trans hpMr
    have hd3 : p ^ (v + 1) ∣ i + 1 := (Nat.dvd_add_iff_right hd1).mpr (hsum.symm ▸ hd2)
    have hle' := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd3
    omega
  omega

/-- Unified small-prime elimination (including `p = 2`): whenever `p` is prime with
`p ^ (k + 1) ∣ M`, `0 < M`, and `0 < r`, `n = M * r - 1` automatically satisfies
`(Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p`. -/
theorem small_prime_eliminated {p k M r : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hpM : p ^ (k + 1) ∣ M) (hr : 0 < r) :
    (Nat.descFactorial (M * r - 1) (k + 1)).factorization p ≤
      (Nat.centralBinom (M * r - 1)).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpMr : p ^ (k + 1) ∣ M * r := hpM.mul_right r
  have hMr_ge : p ^ (k + 1) ≤ M * r := Nat.le_of_dvd (Nat.mul_pos hM hr) hpMr
  have hlt_k : k + 1 < p ^ (k + 1) := by
    have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hp2' : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hdesc_eq : (Nat.descFactorial (M * r - 1) (k + 1)).factorization p =
      padicValNat p (k + 1).factorial := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi; omega), Finsupp.finsetSum_apply]
    have h1 : ∀ i ∈ Finset.range (k + 1),
        (M * r - 1 - i).factorization p = (i + 1).factorization p := fun i hi =>
      factorization_window_eq_succ' hp hM hpM hr (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl h1, ← Nat.factorization_def _ hp,
      ← Finset.prod_range_add_one_eq_factorial (k + 1),
      Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply]
  have hfac_lt : padicValNat p (k + 1).factorial < k + 1 :=
    padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hcarries : k + 1 ≤
      ((Finset.Icc 1 (Nat.log p (2 * (M * r - 1)))).filter
        (fun j => p ^ j ≤ 2 * ((M * r - 1) % p ^ j))).card := by
    have hsub : Finset.Icc 1 (k + 1) ⊆
        (Finset.Icc 1 (Nat.log p (2 * (M * r - 1)))).filter
          (fun j => p ^ j ≤ 2 * ((M * r - 1) % p ^ j)) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hpj_dvd : p ^ j ∣ M * r := (Nat.pow_dvd_pow p hjk).trans hpMr
      have hpj_ge2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hpj_le_2n : p ^ j ≤ 2 * (M * r - 1) := by
        have hpj_le : p ^ j ≤ M * r := Nat.le_of_dvd (Nat.mul_pos hM hr) hpj_dvd
        omega
      have hlog : j ≤ Nat.log p (2 * (M * r - 1)) := Nat.le_log_of_pow_le hp.one_lt hpj_le_2n
      obtain ⟨q, hq⟩ := hpj_dvd
      have hqpos : 0 < q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        have := Nat.mul_pos hM hr
        omega
      have hmod_eq : (M * r - 1) % p ^ j = p ^ j - 1 := by
        have heq : M * r - 1 = (p ^ j - 1) + p ^ j * (q - 1) := by
          rw [hq]
          have : q = (q - 1) + 1 := by omega
          conv_lhs => rw [this, mul_add, mul_one]
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hlog⟩, ?_⟩
      rw [hmod_eq]
      omega
    have hcard_icc : (Finset.Icc 1 (k + 1)).card = k + 1 := by simp
    exact hcard_icc ▸ Finset.card_le_card hsub
  rw [hdesc_eq, centralBinom_factorization_eq_carries hp]
  omega

/-- Quadratic-shell automatic carry: every prime `p` in the band `n < p ^ 2 ≤ 2 * n`
automatically produces a Kummer carry at position `j = 2`, giving
`1 ≤ (Nat.centralBinom n).factorization p` without any digit condition. -/
theorem quadratic_shell_auto_carry {p n : ℕ} (hp : p.Prime)
    (hlt : n < p ^ 2) (hle : p ^ 2 ≤ 2 * n) :
    1 ≤ (Nat.centralBinom n).factorization p := by
  rw [centralBinom_factorization_eq_carries hp]
  have hlog : 2 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hmem : 2 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    exact hle
  exact Finset.one_le_card.mpr ⟨2, hmem⟩

lemma high_digit_gives_carry {p n r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    r + 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
  have hp1 : 1 < p := hp.one_lt
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hdig_le : (n / p ^ r) % p ≤ n / p ^ r := Nat.mod_le _ _
  have hpow_le_2n : p ^ (r + 1) ≤ 2 * n := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ ≤ (2 * (n / p ^ r)) * p ^ r :=
          Nat.mul_le_mul_right (p ^ r) (Nat.mul_le_mul_left 2 hdig_le)
      _ = 2 * ((n / p ^ r) * p ^ r) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ r))
  have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp1 hpow_le_2n
  have hmod_ge : ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
    set q := (n / p ^ r) / p
    set d := (n / p ^ r) % p
    set rem := n % p ^ r
    have hdiv1 : n = p ^ r * (n / p ^ r) + rem := (Nat.div_add_mod n (p ^ r)).symm
    have hdiv2 : n / p ^ r = p * q + d := (Nat.div_add_mod (n / p ^ r) p).symm
    have hn_eq : n = d * p ^ r + rem + p ^ (r + 1) * q := by
      rw [hdiv1, hdiv2, pow_succ']
      ring
    have hd_lt : d < p := Nat.mod_lt _ hp.pos
    have hrem_lt : rem < p ^ r := Nat.mod_lt _ hpr_pos
    have hlt_pow : d * p ^ r + rem < p ^ (r + 1) := by
      have h1 : (d + 1) * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hd_lt
      rw [pow_succ']
      linarith [Nat.add_mul d 1 (p ^ r)]
    have hmod_eq : n % p ^ (r + 1) = d * p ^ r + rem := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow]
    rw [hmod_eq]
    exact Nat.le_add_right _ _
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmod_ge
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩

/-- A high base-`p` digit in the cofactor `(n - i) / p` (`i ≤ k`, `k + 1 < p`) forces
`1 ≤ (Nat.centralBinom n).factorization p`. -/
lemma cofactor_digit_gives_one_le_centralBinom {p k n i r : ℕ} (hp : p.Prime)
    (hkp : k + 1 < p) (hik : i ≤ k) (hkn : k < n) (hdvd : p ∣ n - i)
    (hdig : p ≤ 2 * ((((n - i) / p) / p ^ r) % p)) :
    1 ≤ (Nat.centralBinom n).factorization p := by
  rw [centralBinom_factorization_eq_carries hp]
  have hn_eq : n = i + p * ((n - i) / p) := by
    have h1 : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hnp : n / p = (n - i) / p := by
    conv_lhs => rw [hn_eq]
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega : i < p), zero_add]
  have hshift : n / p ^ (r + 1) = ((n - i) / p) / p ^ r := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hnp]
  have hdig' : p ≤ 2 * ((n / p ^ (r + 1)) % p) := by rwa [hshift]
  exact Finset.card_pos.mpr ⟨r + 2, high_digit_gives_carry hp hdig'⟩

/-- The augmented factorial-power primorial modulus is positive, larger than `k + 1`, and `B`-smooth. -/
lemma modulus_properties {k B : ℕ} (hkB : k + 2 ≤ B) :
    let P := ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
    let M := (k + 2).factorial ^ (k + 1) * P
    0 < P ∧ k + 1 < M ∧ ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
  intro P M
  have hPpos : 0 < P :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hfact_ge : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  have hpow_ge : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
    Nat.le_self_pow (by omega : k + 1 ≠ 0) _
  have hMgt : k + 1 < M := by
    have h1 : (k + 2).factorial ^ (k + 1) ≤ M := Nat.le_mul_of_pos_right _ hPpos
    omega
  refine ⟨hPpos, hMgt, ?_⟩
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with hfact | hprim
  · have h1 := hp.dvd_of_dvd_pow hfact
    have h2 := hp.dvd_factorial.mp h1
    omega
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
    obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    rw [heq]
    exact (Finset.mem_Ioc.mp hqIoc).2

/-- Every prime `p` with `k + 1 < p ≤ B` divides `M * (t + 1)` and never divides `M * (t + 1) - 1 - i` for `i ≤ k`. -/
lemma primorial_not_dvd_window {k B t i p : ℕ} (hp : p.Prime)
    (hkp : k + 1 < p) (hpB : p ≤ B) (hik : i ≤ k) :
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ q ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, q
    ¬ p ∣ M * (t + 1) - 1 - i := by
  intro M hdvd
  have hMgt : k + 1 < M := (modulus_properties (by omega : k + 2 ≤ B)).2.1
  have hMt : k + 1 < M * (t + 1) := lt_of_lt_of_le hMgt (Nat.le_mul_of_pos_right M (by omega))
  have hpM : p ∣ M := by
    by_cases hpeq : p = k + 2
    · rw [hpeq]
      have h1 : k + 2 ∣ (k + 2).factorial := Nat.dvd_factorial (by omega) le_rfl
      have h2 : k + 2 ∣ (k + 2).factorial ^ (k + 1) := h1.trans (dvd_pow_self _ (by omega))
      exact h2.mul_right _
    · have hp_mem : p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpB⟩, hp⟩
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp_mem).mul_left _
  have hpMt : p ∣ M * (t + 1) := hpM.mul_right (t + 1)
  have hsum : (M * (t + 1) - 1 - i) + (i + 1) = M * (t + 1) := by omega
  have hpi : p ∣ i + 1 := (Nat.dvd_add_iff_right hdvd).mpr (hsum.symm ▸ hpMt)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi
  omega

/-- Large-prime window isolation: for any prime `p > k + 1`, at most one `i ≤ k` has `p ∣ n - i`,
so `(descFactorial n (k + 1)).factorization p` equals either `0` or `(n - i0).factorization p`. -/
lemma large_prime_descFactorial_factorization {p k n : ℕ} (_hp : p.Prime)
    (hkp : k + 1 < p) (hkn : k < n) :
    (Nat.descFactorial n (k + 1)).factorization p = 0 ∨
      ∃ i ≤ k, p ∣ n - i ∧ (Nat.descFactorial n (k + 1)).factorization p = (n - i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    have := Finset.mem_range.mp hi; omega), Finsupp.finsetSum_apply]
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · right
    obtain ⟨i0, hi0, hdvd0⟩ := hex
    have hi0k : i0 ≤ k := by have := Finset.mem_range.mp hi0; omega
    refine ⟨i0, hi0k, hdvd0, ?_⟩
    rw [Finset.sum_eq_single i0]
    · intro i hi hne
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hnot : ¬ p ∣ n - i := by
        intro hdvdi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (n - i0) + (i0 - i) = n - i := by omega
          have hd : p ∣ i0 - i := (Nat.dvd_add_iff_right hdvd0).mpr (hsub.symm ▸ hdvdi)
          have hle : p ≤ i0 - i := Nat.le_of_dvd (by omega) hd
          omega
        · have hsub : (n - i) + (i - i0) = n - i0 := by omega
          have hd : p ∣ i - i0 := (Nat.dvd_add_iff_right hdvdi).mpr (hsub.symm ▸ hdvd0)
          have hle : p ≤ i - i0 := Nat.le_of_dvd (by omega) hd
          omega
      exact Nat.factorization_eq_zero_of_not_dvd hnot
    · intro hnot; exact absurd hi0 hnot
  · left
    push Not at hex
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Nat.factorization_eq_zero_of_not_dvd (hex i hi)


theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro hsieve hsurv k
  obtain ⟨B, hB2, hkB, T, _, G, hGT, hGcard, hGprop⟩ := hsurv k
  let M := (k + 2).factorial ^ (k + 1) *
    ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
  obtain ⟨_, hM_gt, hM_smooth⟩ := modulus_properties hkB
  have hMpos : 0 < M := by omega
  obtain ⟨bad, hbad_card, hbad_spec⟩ := hsieve k B M T hM_gt hB2 (by omega) hM_smooth
  have hex : (G \ bad).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := Finset.card_le_card hemp
    change (k + 1) * (T / B + Nat.sqrt (M * T)) < G.card at hGcard
    omega
  obtain ⟨t, ht⟩ := hex
  obtain ⟨htG, htnotbad⟩ := Finset.mem_sdiff.mp ht
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  have hkn : k < n := by
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    dsimp [n]; omega
  refine ⟨n, ?_⟩
  have hdesc_ne : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    omega
  have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hple : p ≤ k + 1
    · have hp_dvd_fac : p ∣ (k + 2).factorial := hp.dvd_factorial.mpr (by omega)
      have hpM : p ^ (k + 1) ∣ M :=
        (pow_dvd_pow_of_dvd hp_dvd_fac (k + 1)).trans (dvd_mul_right _ _)
      exact small_prime_eliminated hp hMpos hpM (Nat.succ_pos t)
    · have hpgt : k + 1 < p := by omega
      by_cases hpB : p ≤ B
      · have hndvd : ¬ p ∣ Nat.descFactorial n (k + 1) := by
          rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff]
          rintro ⟨i, hi, hpi⟩
          exact primorial_not_dvd_window hp hpgt hpB (by have := Finset.mem_range.mp hi; omega) hpi
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
      · have hB_lt_p : B < p := by omega
        rcases large_prime_descFactorial_factorization hp hpgt hkn with hzero | ⟨i, hik, hpi, hfac_eq⟩
        · rw [hzero]
          exact Nat.zero_le _
        · have hnsq : ¬ p ^ 2 ∣ n - i := fun hsq => htnotbad (hbad_spec t htT i hik p hp hB_lt_p hsq)
          have hval_le1 : (n - i).factorization p ≤ 1 := by
            by_contra hgt1
            have hge2 : 2 ≤ (n - i).factorization p := by omega
            have hsub_ne : n - i ≠ 0 := by omega
            exact hnsq ((hp.pow_dvd_iff_le_factorization hsub_ne).mpr hge2)
          obtain ⟨h2n, hsub⟩ := hGprop t htG i hik p hp hB_lt_p hpi
          have hcb_ge1 : 1 ≤ (Nat.centralBinom n).factorization p := by
            by_cases hsq_le : p ^ 2 ≤ n
            · obtain ⟨r, hr⟩ := hsub hsq_le
              exact cofactor_digit_gives_one_le_centralBinom hp hpgt hik hkn hpi hr
            · exact quadratic_shell_auto_carry hp (by omega) h2n
          rw [hfac_eq]
          omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R13
