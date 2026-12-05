import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3

/-!
# Factorial-square small-prime elimination and parity split for Erdős 396 (`R3`)

We reduce `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3` by proving unconditionally (crediting
note #244205) that whenever `((k + 1)!) ^ 2 ∣ n + 1` and `k < n`, taking
`L p := padicValNat p ((k + 1)!) + 1` satisfies the entire small-prime prefix obligation:
1. For every prime `p ≤ k`, `1 ≤ padicValNat p (k + 1)!`, so `L p ≤ 2 * padicValNat p (k + 1)!`
   and hence `p ^ L p ∣ ((k + 1)!) ^ 2 ∣ n + 1`.
2. For every `i ≤ k`, `padicValNat p (i + 1) < L p`, so `n + 1 = (n - i) + (i + 1)` forces
   `padicValNat p (n - i) ≤ padicValNat p (i + 1)`.
3. Summing over `i ∈ range (k + 1)` gives
   `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1)! ≤ L p`.

This eliminates the small-prime existential `∃ L, ...` completely, and splits the remaining
large-prime (`p > k`) Legendre carry-sum obligation cleanly into `Even k` (`H1`, `6 ≤ k`) and
`Odd k` (`H2`, `5 ≤ k`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

open Finset

/-- Sum of `p`-adic valuations of `1, 2, …, m` equals `padicValNat p m!`. -/
lemma sum_padicValNat_succ_eq_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p (Nat.factorial m) := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), add_comm]

/-- If `p ^ L ∣ n + 1` and `padicValNat p (i + 1) < L`, then
`padicValNat p (n - i) ≤ padicValNat p (i + 1)`. -/
lemma padicValNat_sub_le_of_dvd_succ {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hv1 : v + 1 ≤ padicValNat p (n - i) := by omega
  have hdvd_sub : p ^ (v + 1) ∣ n - i := by
    rw [padicValNat_dvd_iff_le (by omega : n - i ≠ 0)]
    exact hv1
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ L)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

/-- Any `n > k` with `((k + 1)!) ^ 2 ∣ n + 1` satisfies the small-prime prefix obligation
with `L p = padicValNat p ((k + 1)!) + 1` (crediting note #244205). -/
lemma small_primes_of_factorial_sq_dvd {k n : ℕ} (hkn : k < n)
    (hdvd : (Nat.factorial (k + 1)) ^ 2 ∣ n + 1) :
    ∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p := by
  refine ⟨fun p => padicValNat p (Nat.factorial (k + 1)) + 1, fun p hp hpk => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne0 : Nat.factorial (k + 1) ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hpdvd_fac : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos (by omega)
  have hv1 : 1 ≤ padicValNat p (Nat.factorial (k + 1)) :=
    one_le_padicValNat_of_dvd hfac_ne0 hpdvd_fac
  have hv_sq : padicValNat p ((Nat.factorial (k + 1)) ^ 2) =
      2 * padicValNat p (Nat.factorial (k + 1)) := by
    rw [sq, padicValNat.mul hfac_ne0 hfac_ne0, two_mul]
  have hpow_fac : p ^ (padicValNat p (Nat.factorial (k + 1)) + 1) ∣ (Nat.factorial (k + 1)) ^ 2 := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), hv_sq]
    omega
  have hpow_n1 : p ^ (padicValNat p (Nat.factorial (k + 1)) + 1) ∣ n + 1 := hpow_fac.trans hdvd
  refine ⟨hpow_n1, ?_⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_dvd : i + 1 ∣ Nat.factorial (k + 1) := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
    have hi_le : padicValNat p (i + 1) ≤ padicValNat p (Nat.factorial (k + 1)) := by
      obtain ⟨q, hq⟩ := hi_dvd
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hfac_ne0 hq
      rw [hq, padicValNat.mul (Nat.succ_ne_zero i) hq0]
      exact Nat.le_add_right _ _
    exact padicValNat_sub_le_of_dvd_succ hp (by omega) hpow_n1 (by omega)
  calc
    ∑ i ∈ range (k + 1), padicValNat p (n - i)
        ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := Finset.sum_le_sum hterm
    _ = padicValNat p (Nat.factorial (k + 1)) := sum_padicValNat_succ_eq_factorial hp (k + 1)
    _ ≤ padicValNat p (Nat.factorial (k + 1)) + 1 := Nat.le_succ _

/-- Branch 1: even `k ≥ 6` on the factorial-square progression `((k + 1)!) ^ 2 ∣ n + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Branch 2: odd `k ≥ 5` on the factorial-square progression `((k + 1)!) ^ 2 ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 k hk5
  rcases Nat.even_or_odd k with heven | hodd
  · have hk6 : 6 ≤ k := by obtain ⟨m, hm⟩ := heven; omega
    obtain ⟨n, hkn, hdvd, hlarge⟩ := h1 k hk6 heven
    exact ⟨n, hkn, small_primes_of_factorial_sq_dvd hkn hdvd, hlarge⟩
  · obtain ⟨n, hkn, hdvd, hlarge⟩ := h2 k hk5 hodd
    exact ⟨n, hkn, small_primes_of_factorial_sq_dvd hkn hdvd, hlarge⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
