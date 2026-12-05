import OMAStatements.S_mo_338963
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

-- Reduction mo-338963.R1 of MathOverflow 338963
-- Credit: @mwiederrecht
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Algebraic, symmetry, and prime-power reduction of MathOverflow 338963

We reduce `OMA.S_mo_338963.main` (pairwise disjointness of the three character-degree sets
`X_1`, `X_2`, `X_3` for `n ≥ 8`) to three cleaned natural-number Diophantine hypotheses
`H1`, `H2`, `H3` by proving unconditionally:

1. Exact cleared-denominator integer formulas and hook symmetries for `X_1`, `X_2`, `X_3`.
2. **Amdeberhan's prime-power theorem**: `X_1` and `X_2` are disjoint whenever `n` is a prime
   power, and `X_1` and `X_3` are disjoint whenever `n` is an odd prime power.
3. **Boundary and monotonicity eliminations**:
   - for `X_1` vs `X_2`: `k = 2` (showing `C(n-1, 1) < X_2(n, 2) < C(n-1, 2)`), `j ≤ k`
     (showing `C(n-1, j) < X_2(n, k)` for `3 ≤ k ≤ n/2`), and Paseman's `j = k + 1` case
     (yielding `n ∣ k`, impossible);
   - for `X_1` vs `X_3`: `j ≤ 1` (showing `n - 1 < X_3(n, k)` for `3 ≤ k ≤ n - 3`);
   - for `X_2` vs `X_3`: `k₂ = 2` (showing `X_2(n, 2) < X_3(n, k₃)` for all `n ≥ 8`,
     reflecting the exact `(n - 2)(n - 7) > 0` threshold).
4. **Paseman's product transformation**: converting `X_1(n, j) = X_2(n, k)` with
   `3 ≤ k`, `k + 2 ≤ j ≤ (n - 1)/2` into the pure product equation `H1`.
-/

namespace OMA.R_mo_338963_R1

open OMA.S_mo_338963 Finset

/-- Reduced Diophantine core for `X_1 ∩ X_2 = ∅` (Paseman's product equation, after symmetry,
Amdeberhan's prime-power exclusion, and elimination of `k = 2` and `j ≤ k + 1`). -/
def H1 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → ¬ IsPrimePow n → 3 ≤ k → k + 2 ≤ j → 2 * j ≤ n - 1 →
    (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t) ≠
      (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))

/-- Reduced Diophantine core for `X_1 ∩ X_3 = ∅` (after symmetry, odd prime-power exclusion,
and elimination of `j ≤ 1`). -/
def H2 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2 * j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

/-- Reduced Diophantine core for `X_2 ∩ X_3 = ∅` (after symmetry of `X_2` and elimination
of `k₂ = 2`). -/
def H3 : Prop :=
  ∀ n k₂ k₃ : ℕ, 8 ≤ n → 3 ≤ k₂ → 2 * k₂ ≤ n → 3 ≤ k₃ → k₃ ≤ n - 3 →
    2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ ≠
      (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃

lemma sub_mul_choose_eq (n k : ℕ) (hk : k < n) :
    (n - k) * n.choose k = n * (n - 1).choose k := by
  have hle : k ≤ n := hk.le
  have hle1 : k ≤ n - 1 := by omega
  have h1 : n - 1 - k + 1 = n - k := by omega
  have h2 : n - 1 + 1 = n := by omega
  have hstep := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - k)
  rw [h2, h1] at hstep
  have hs1 : n.choose (n - k) = n.choose k := Nat.choose_symm hle
  have hs2 : (n - 1).choose (n - 1 - k) = (n - 1).choose k := Nat.choose_symm hle1
  rw [hs1, hs2] at hstep
  linarith

lemma succ_mul_choose_sub (m t : ℕ) (ht : t < m) :
    (t + 1) * m.choose (t + 1) = (m - t) * m.choose t := by
  have h2 := sub_mul_choose_eq (m + 1) (t + 1) (by omega)
  have h3 : m + 1 - (t + 1) = m - t := by omega
  have h4 : m + 1 - 1 = m := by omega
  rw [h3, h4] at h2
  have h5 : (m + 1) * m.choose t = (t + 1) * (m + 1).choose (t + 1) := by
    linarith [Nat.add_one_mul_choose_eq m t]
  have hm : 0 < m + 1 := Nat.succ_pos m
  have heq : (m + 1) * ((t + 1) * m.choose (t + 1)) = (m + 1) * ((m - t) * m.choose t) := by
    have hmul : (m - t) * ((m + 1) * m.choose t) = (m - t) * ((t + 1) * (m + 1).choose (t + 1)) :=
      congrArg (fun x => (m - t) * x) h5
    calc
      (m + 1) * ((t + 1) * m.choose (t + 1))
          = (t + 1) * ((m + 1) * m.choose (t + 1)) := by ring
      _ = (t + 1) * ((m - t) * (m + 1).choose (t + 1)) := by rw [← h2]
      _ = (m - t) * ((t + 1) * (m + 1).choose (t + 1)) := by ring
      _ = (m - t) * ((m + 1) * m.choose t) := hmul.symm
      _ = (m + 1) * ((m - t) * m.choose t) := by ring
  exact Nat.eq_of_mul_eq_mul_left hm heq

lemma deg1_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((n : ℚ) - (1 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (1 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (1 - 1) : ℚ) =
      ((n - 1).choose k : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hlt : k < n := by omega
  have hnat := sub_mul_choose_eq n k hlt
  have hq : ((n - k : ℕ) : ℚ) * (n.choose k : ℚ) = (n : ℚ) * ((n - 1).choose k : ℚ) := by
    exact_mod_cast hnat
  have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hlt.le
  rw [hsub] at hq
  have hc0 : (k - 1).choose (1 - 1) = 1 := by simp
  rw [hc0]
  push_cast
  have hnum : (n : ℚ) - 1 + 1 - (k : ℚ) = (n : ℚ) - (k : ℚ) := by ring
  have hden : (n : ℚ) - 1 + 1 = (n : ℚ) := by ring
  rw [hnum, hden, mul_one]
  field_simp [hn0]
  linarith

lemma deg2_mul {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    ((n - 1 : ℕ) : ℚ) *
      (((n : ℚ) - (2 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (2 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (2 - 1) : ℚ)) =
      (((n - 1 - k) * (k - 1) * n.choose k : ℕ) : ℚ) := by
  have hden_ne : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hden_eq : (n : ℚ) - (2 : ℕ) + 1 = ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hnum_eq : (n : ℚ) - (2 : ℕ) + 1 - (k : ℚ) = ((n - 1 - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hc1 : (k - 1).choose (2 - 1) = k - 1 := by simp
  rw [hnum_eq, hden_eq, hc1]
  push_cast
  field_simp [hden_ne]

lemma deg3_mul {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    ((2 * (n - 2) : ℕ) : ℚ) *
      (((n : ℚ) - (3 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (3 - 1) : ℚ)) =
      (((n - 2 - k) * (k - 1) * (k - 2) * n.choose k : ℕ) : ℚ) := by
  have hden_ne : ((n - 2 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 2 ≠ 0 by omega)
  have hden_eq : (n : ℚ) - (3 : ℕ) + 1 = ((n - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hnum_eq : (n : ℚ) - (3 : ℕ) + 1 - (k : ℚ) = ((n - 2 - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hc2 : 2 * (k - 1).choose (3 - 1) = (k - 1) * (k - 2) := by
    have h1 : (k - 1).choose 2 = (k - 1) * (k - 1 - 1) / 2 := Nat.choose_two_right (k - 1)
    have h2 : k - 1 - 1 = k - 2 := by omega
    rw [show 3 - 1 = 2 by rfl, h1, h2]
    have heven : 2 ∣ (k - 1) * (k - 2) := by
      rcases Nat.even_or_odd (k - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (k - 2), by rw [ht]; ring⟩
      · have : k - 2 = 2 * t := by omega
        exact ⟨(k - 1) * t, by rw [this]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hc2q : (2 : ℚ) * ((k - 1).choose (3 - 1) : ℚ) = ((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) := by
    exact_mod_cast hc2
  rw [hnum_eq, hden_eq]
  push_cast
  field_simp [hden_ne]
  calc
    2 * ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * ((k - 1).choose (3 - 1) : ℚ)
        = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * (2 * ((k - 1).choose (3 - 1) : ℚ)) := by ring
    _ = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ)) := by
          rw [hc2q]
    _ = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * ((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) := by
          ring

lemma deg2_symm_nat {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    (n - 1 - (n - k)) * (n - k - 1) * n.choose (n - k) = (n - 1 - k) * (k - 1) * n.choose k := by
  have h1 : n - 1 - (n - k) = k - 1 := by omega
  have h2 : n - k - 1 = n - 1 - k := by omega
  rw [h1, h2, Nat.choose_symm (by omega : k ≤ n)]
  ring

lemma choose_exists_half {n k : ℕ} (hk : k ≤ n - 1) :
    ∃ j : ℕ, 2 * j ≤ n - 1 ∧ (n - 1).choose k = (n - 1).choose j := by
  by_cases h : 2 * k ≤ n - 1
  · exact ⟨k, h, rfl⟩
  · exact ⟨n - 1 - k, by omega, (Nat.choose_symm hk).symm⟩

lemma prime_dvd_choose_pow {p m k : ℕ} (hp : p.Prime) (hk0 : 1 ≤ k) (hkm : k < p ^ m) :
    p ∣ (p ^ m).choose k := by
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hkm
    omega
  have hk_ne : k ≠ 0 := by omega
  have hch_pos : 0 < (p ^ m).choose k := Nat.choose_pos hkm.le
  have hch1_pos : 0 < (p ^ m - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hmul : k * (p ^ m).choose k = p ^ m * (p ^ m - 1).choose (k - 1) := by
    have hstep := Nat.add_one_mul_choose_eq (p ^ m - 1) (k - 1)
    rw [show p ^ m - 1 + 1 = p ^ m by omega, show k - 1 + 1 = k by omega] at hstep
    linarith
  have hfk : k.factorization p < m := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ m ∣ k := (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd k p)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hkm)
  have hfac := congrArg (fun x : ℕ => x.factorization p) hmul
  rw [Nat.factorization_mul hk_ne hch_pos.ne',
      Nat.factorization_mul hpm_pos.ne' hch1_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hfac
  have hpos : 0 < ((p ^ m).choose k).factorization p := by omega
  exact hp.dvd_iff_one_le_factorization hch_pos.ne' |>.mpr hpos

lemma prime_not_dvd_choose_pow_sub_one {p m j : ℕ} (hp : p.Prime) (hj : j < p ^ m) :
    ¬ p ∣ (p ^ m - 1).choose j := by
  induction j with
  | zero =>
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ j ih =>
    have hj' : j < p ^ m := by omega
    have hprev := ih hj'
    have hpascal : (p ^ m - 1).choose j + (p ^ m - 1).choose (j + 1) = (p ^ m).choose (j + 1) := by
      have h1 := Nat.choose_succ_succ (p ^ m - 1) j
      have hpm : 1 ≤ p ^ m := pow_pos hp.pos m
      have hsucc : (p ^ m - 1).succ = p ^ m := by omega
      rw [hsucc] at h1
      exact h1.symm
    have hdvd : p ∣ (p ^ m).choose (j + 1) := prime_dvd_choose_pow hp (by omega) hj
    intro hcur
    rw [← hpascal] at hdvd
    exact hprev ((Nat.dvd_add_left hcur).mp hdvd)

lemma x1_ne_x2_of_isPrimePow {n k j : ℕ} (hn : 8 ≤ n) (hpp : IsPrimePow n)
    (hj : j < n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp, hm, hpm⟩ := hpp
  subst hpm
  intro heq
  have hdvd_rhs : p ∣ (p ^ m - 1 - k) * (k - 1) * (p ^ m).choose k :=
    dvd_mul_of_dvd_right (prime_dvd_choose_pow hp (by omega) (by omega)) _
  rw [← heq] at hdvd_rhs
  rcases hp.dvd_mul.mp hdvd_rhs with h1 | h2
  · have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    have hsub : p ∣ p ^ m - (p ^ m - 1) := Nat.dvd_sub hpm_dvd h1
    rw [show p ^ m - (p ^ m - 1) = 1 by omega] at hsub
    exact hp.not_dvd_one hsub
  · exact prime_not_dvd_choose_pow_sub_one hp hj h2

lemma x1_ne_x3_of_odd_isPrimePow {n k j : ℕ} (hn : 8 ≤ n) (hpp : IsPrimePow n)
    (hodd : ¬ 2 ∣ n) (hj : j < n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp, hm, hpm⟩ := hpp
  subst hpm
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    exact hodd (dvd_pow_self 2 (by omega))
  intro heq
  have hdvd_rhs : p ∣ (p ^ m - 2 - k) * (k - 1) * (k - 2) * (p ^ m).choose k :=
    dvd_mul_of_dvd_right (prime_dvd_choose_pow hp (by omega) (by omega)) _
  rw [← heq] at hdvd_rhs
  rcases hp.dvd_mul.mp hdvd_rhs with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
    · have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
      have hsub : p ∣ p ^ m - (p ^ m - 2) := Nat.dvd_sub hpm_dvd h2
      rw [show p ^ m - (p ^ m - 2) = 2 by omega] at hsub
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hsub)
  · exact prime_not_dvd_choose_pow_sub_one hp hj h3

lemma choose_step_le {m t : ℕ} (ht : 2 * (t + 1) ≤ m + 1) :
    m.choose t ≤ m.choose (t + 1) := by
  have h1 := succ_mul_choose_sub m t (by omega)
  have h2 : t + 1 ≤ m - t := by omega
  have h3 : (t + 1) * m.choose t ≤ (t + 1) * m.choose (t + 1) := by
    rw [h1]
    exact Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos t)

lemma choose_mono_half {m a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ m + 1) :
    m.choose a ≤ m.choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · exact (ih (by omega) (by omega)).trans (choose_step_le hb)

lemma choose_le_of_le_half_plus {n j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    (n - 1).choose j ≤ (n - 1).choose k := by
  by_cases h : 2 * k ≤ n - 1 + 1
  · exact choose_mono_half hjk h
  · omega

lemma choose_three_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    n.choose 3 ≤ n.choose k := by
  by_cases h : 2 * k ≤ n
  · exact choose_mono_half hk3 (by omega)
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_mono_half (by omega) (by omega)

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (m - 1), by rw [ht]; ring⟩
    · have : m - 1 = 2 * t := by omega
      exact ⟨m * t, by rw [this]; ring⟩
  exact Nat.mul_div_cancel' heven

lemma six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h1 := succ_mul_choose_sub n 2 (by omega)
  have h2 := two_mul_choose_two n
  have h3 : 6 * n.choose 3 = 2 * (3 * n.choose 3) := by ring
  rw [h3, h1]
  calc
    2 * ((n - 2) * n.choose 2) = (n - 2) * (2 * n.choose 2) := by ring
    _ = (n - 2) * (n * (n - 1)) := by rw [h2]
    _ = n * (n - 1) * (n - 2) := by ring

lemma x1_ne_x2_of_k_eq_2 {n j : ℕ} (hn : 8 ≤ n) (hj : 2 * j ≤ n - 1) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - 2) * (2 - 1) * n.choose 2 := by
  intro heq
  have h2 := congrArg (fun x => 2 * x) heq
  have hc2 := two_mul_choose_two n
  have h2' : 2 * (n - 1) * (n - 1).choose j = (n - 3) * (n * (n - 1)) := by
    calc
      2 * (n - 1) * (n - 1).choose j = 2 * ((n - 1) * (n - 1).choose j) := by ring
      _ = 2 * ((n - 1 - 2) * (2 - 1) * n.choose 2) := h2
      _ = (n - 3) * (2 * n.choose 2) := by
        rw [show n - 1 - 2 = n - 3 by omega, show 2 - 1 = 1 by rfl]; ring
      _ = (n - 3) * (n * (n - 1)) := by rw [hc2]
  have hcancel : 2 * (n - 1).choose j = n * (n - 3) := by
    have hpos : 0 < n - 1 := by omega
    have hmul : (n - 1) * (2 * (n - 1).choose j) = (n - 1) * (n * (n - 3)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  by_cases hj1 : j ≤ 1
  · have hle : (n - 1).choose j ≤ n - 1 := by
      interval_cases j
      · simp; omega
      · simp
    have hlt : 2 * (n - 1) < n * (n - 3) := by
      zify [show 3 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    omega
  · have hge : (n - 1).choose 2 ≤ (n - 1).choose j := choose_mono_half (by omega) (by omega)
    have hc2' := two_mul_choose_two (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hc2'
    have hlt : n * (n - 3) < (n - 1) * (n - 2) := by
      zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    omega

lemma x1_ne_x2_of_j_le_k {n k j : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k)
    (hkhalf : 2 * k ≤ n) (hjk : j ≤ k) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  intro heq
  have hle : (n - 1).choose j ≤ (n - 1).choose k := choose_le_of_le_half_plus hjk hkhalf
  have hpos : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
  have hmul := congrArg (fun x => (n - k) * x) heq
  have hch := sub_mul_choose_eq n k (by omega)
  have hrhs : (n - k) * ((n - 1 - k) * (k - 1) * n.choose k) =
      (n - 1 - k) * (k - 1) * n * (n - 1).choose k := by
    calc
      (n - k) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * ((n - k) * n.choose k) := by ring
      _ = (n - 1 - k) * (k - 1) * (n * (n - 1).choose k) := by rw [hch]
      _ = (n - 1 - k) * (k - 1) * n * (n - 1).choose k := by ring
  have hlhs : (n - k) * ((n - 1) * (n - 1).choose j) ≤
      (n - k) * (n - 1) * (n - 1).choose k := by
    calc
      (n - k) * ((n - 1) * (n - 1).choose j)
          = (n - k) * (n - 1) * (n - 1).choose j := by ring
      _ ≤ (n - k) * (n - 1) * (n - 1).choose k := Nat.mul_le_mul_left _ hle
  rw [hrhs] at hmul
  have hstep1 : (n - k) * (n - 1) < (n - 1 - k) * 2 * n := by
    zify [show k ≤ n by omega, show 1 ≤ n by omega, show k ≤ n - 1 by omega]
    nlinarith
  have hstep2 : (n - 1 - k) * 2 * n ≤ (n - 1 - k) * (k - 1) * n := by
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left (n - 1 - k) (by omega))
  have hcoef : (n - k) * (n - 1) < (n - 1 - k) * (k - 1) * n := hstep1.trans_le hstep2
  have hstrict : (n - k) * (n - 1) * (n - 1).choose k <
      (n - 1 - k) * (k - 1) * n * (n - 1).choose k :=
    Nat.mul_lt_mul_of_pos_right hcoef hpos
  omega

lemma x1_ne_x2_of_j_eq_k_add_1 {n k : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k)
    (hkhalf : 2 * (k + 1) ≤ n - 1) :
    (n - 1) * (n - 1).choose (k + 1) ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  intro heq
  have h1 := succ_mul_choose_sub (n - 1) k (by omega)
  have h2 := sub_mul_choose_eq n k (by omega)
  have hmul := congrArg (fun x => (k + 1) * (n - k) * x) heq
  have hlhs : (k + 1) * (n - k) * ((n - 1) * (n - 1).choose (k + 1)) =
      ((n - 1 - k) * (n - 1).choose k) * ((n - 1) * (n - k)) := by
    calc
      (k + 1) * (n - k) * ((n - 1) * (n - 1).choose (k + 1))
          = ((k + 1) * (n - 1).choose (k + 1)) * ((n - 1) * (n - k)) := by ring
      _ = ((n - 1 - k) * (n - 1).choose k) * ((n - 1) * (n - k)) := by rw [h1]
  have hrhs : (k + 1) * (n - k) * ((n - 1 - k) * (k - 1) * n.choose k) =
      ((n - 1 - k) * (n - 1).choose k) * ((k - 1) * (k + 1) * n) := by
    calc
      (k + 1) * (n - k) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * (k + 1) * ((n - k) * n.choose k) := by ring
      _ = (n - 1 - k) * (k - 1) * (k + 1) * (n * (n - 1).choose k) := by rw [h2]
      _ = ((n - 1 - k) * (n - 1).choose k) * ((k - 1) * (k + 1) * n) := by ring
  rw [hlhs, hrhs] at hmul
  have hpos : 0 < (n - 1 - k) * (n - 1).choose k :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hquad := Nat.eq_of_mul_eq_mul_left hpos hmul
  have hz : ((n : ℤ) - 1) * ((n : ℤ) - k) = ((k : ℤ) - 1) * ((k : ℤ) + 1) * (n : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hquad
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : k ≤ n),
               Nat.cast_sub (by omega : 1 ≤ k)] at this
    exact this
  have hdvd_z : (n : ℤ) ∣ (k : ℤ) := by
    refine ⟨((k : ℤ) - 1) * ((k : ℤ) + 1) - (n : ℤ) + (k : ℤ) + 1, ?_⟩
    linarith
  have hdvd : n ∣ k := Int.natCast_dvd_natCast.mp hdvd_z
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

lemma choose_ratio_prod {n k j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n - 1) :
    (n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t) =
      (n - 1).choose k * (∏ t ∈ Finset.Icc (k + 1) j, (n - t)) := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'
      simp
    · have hkj_le : k ≤ j := by omega
      have hjn' : j ≤ n - 1 := by omega
      have hprev := ih hkj_le hjn'
      rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ j + 1),
          Finset.prod_Icc_succ_top (by omega : k + 1 ≤ j + 1)]
      have hstep := succ_mul_choose_sub (n - 1) j (by omega)
      have hsub : n - 1 - j = n - (j + 1) := by omega
      rw [hsub] at hstep
      calc
        (n - 1).choose (j + 1) * ((∏ t ∈ Finset.Icc (k + 1) j, t) * (j + 1))
            = ((j + 1) * (n - 1).choose (j + 1)) * (∏ t ∈ Finset.Icc (k + 1) j, t) := by ring
        _ = ((n - (j + 1)) * (n - 1).choose j) * (∏ t ∈ Finset.Icc (k + 1) j, t) := by rw [hstep]
        _ = (n - (j + 1)) * ((n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
        _ = (n - (j + 1)) * ((n - 1).choose k * (∏ t ∈ Finset.Icc (k + 1) j, (n - t))) := by rw [hprev]
        _ = (n - 1).choose k * ((∏ t ∈ Finset.Icc (k + 1) j, (n - t)) * (n - (j + 1))) := by ring

lemma paseman_eq_of_x1_eq_x2 {n k j : ℕ} (hn : 8 ≤ n)
    (hkj : k + 2 ≤ j) (hjn : j ≤ n - 1)
    (heq : (n - 1) * (n - 1).choose j = (n - 1 - k) * (k - 1) * n.choose k) :
    (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t) =
      (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)) := by
  have hrat := choose_ratio_prod (by omega : k ≤ j) hjn
  have hch := sub_mul_choose_eq n k (by omega)
  have hpeel : (∏ t ∈ Finset.Icc (k + 1) j, (n - t)) =
      (n - 1 - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)) := by
    have hcons : Finset.Icc (k + 1) j = insert (k + 1) (Finset.Icc (k + 2) j) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (k + 2) j := by
      simp only [Finset.mem_Icc]; omega
    rw [hcons, Finset.prod_insert hnotmem, show n - (k + 1) = n - 1 - k by omega]
  rw [hpeel] at hrat
  have hmul := congrArg (fun x => (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * x) heq
  have hlhs : (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1) * (n - 1).choose j) =
      ((n - 1 - k) * (n - 1).choose k) *
        ((n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))) := by
    calc
      (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1) * (n - 1).choose j)
          = (n - 1) * (n - k) * ((n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
      _ = (n - 1) * (n - k) *
            ((n - 1).choose k * ((n - 1 - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)))) := by
          rw [hrat]
      _ = ((n - 1 - k) * (n - 1).choose k) *
            ((n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))) := by ring
  have hrhs : (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1 - k) * (k - 1) * n.choose k) =
      ((n - 1 - k) * (n - 1).choose k) *
        ((k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by
    calc
      (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - k) * n.choose k) := by
          ring
      _ = (n - 1 - k) * (k - 1) * (∏ t ∈ Finset.Icc (k + 1) j, t) * (n * (n - 1).choose k) := by
          rw [hch]
      _ = ((n - 1 - k) * (n - 1).choose k) *
            ((k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
  rw [hlhs, hrhs] at hmul
  have hpos : 0 < (n - 1 - k) * (n - 1).choose k :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  exact (Nat.eq_of_mul_eq_mul_left hpos hmul).symm

lemma x1_ne_x3_of_j_le_1 {n k j : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3)
    (hj1 : j ≤ 1) :
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
  have hjle : (n - 1).choose j ≤ n - 1 := by
    interval_cases j
    · simp; omega
    · simp
  have hch3 : n.choose 3 ≤ n.choose k := choose_three_le hk3 hkn
  have hc3 := six_mul_choose_three n (by omega)
  have h1 : 1 ≤ n - 2 - k := by omega
  have h2 : 2 ≤ (k - 1) * (k - 2) := by
    have : 2 ≤ k - 1 := by omega
    have : 1 ≤ k - 2 := by omega
    nlinarith
  have hrhs : 2 * n.choose 3 ≤ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
    calc
      2 * n.choose 3 ≤ 2 * n.choose k := Nat.mul_le_mul_left 2 hch3
      _ ≤ (n - 2 - k) * ((k - 1) * (k - 2)) * n.choose k := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by ring
  have hstrict : 3 * (2 * (n - 2) * (n - 1).choose j) <
      3 * ((n - 2 - k) * (k - 1) * (k - 2) * n.choose k) := by
    have ha : 3 * (2 * (n - 2) * (n - 1).choose j) ≤ 6 * ((n - 1) * (n - 2)) := by
      have := Nat.mul_le_mul_left (6 * (n - 2)) hjle
      linarith
    have hb : n * ((n - 1) * (n - 2)) ≤ 3 * ((n - 2 - k) * (k - 1) * (k - 2) * n.choose k) := by
      have : n * ((n - 1) * (n - 2)) = 6 * n.choose 3 := by linarith
      linarith
    have hc : 6 * ((n - 1) * (n - 2)) < n * ((n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  omega

lemma x2_ne_x3_of_k2_eq_2 {n k₃ : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k₃) (hkn : k₃ ≤ n - 3) :
    2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2 ≠
      (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
  have hc2 := two_mul_choose_two n
  have hc3 := six_mul_choose_three n (by omega)
  have hlhs : 2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2 =
      (n - 3) * (n * (n - 1) * (n - 2)) := by
    calc
      2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2
          = (n - 2) * (n - 3) * (2 * n.choose 2) := by
            rw [show n - 1 - 2 = n - 3 by omega, show 2 - 1 = 1 by rfl]; ring
      _ = (n - 2) * (n - 3) * (n * (n - 1)) := by rw [hc2]
      _ = (n - 3) * (n * (n - 1) * (n - 2)) := by ring
  rw [hlhs]
  have hprod_pos : 0 < n * (n - 1) * (n - 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  by_cases h3 : k₃ = 3
  · subst h3
    intro heq
    have h3eq := congrArg (fun x => 3 * x) heq
    have hrhs3 : 3 * ((n - 1) * (n - 2 - 3) * (3 - 1) * (3 - 2) * n.choose 3) =
        (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) := by
      rw [show n - 2 - 3 = n - 5 by omega, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl]
      calc
        3 * ((n - 1) * (n - 5) * 2 * 1 * n.choose 3)
            = (n - 1) * (n - 5) * (6 * n.choose 3) := by ring
        _ = (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) := by rw [hc3]
    rw [hrhs3] at h3eq
    have hquad : 3 * (n - 3) < (n - 1) * (n - 5) := by
      zify [show 5 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    have hlt : 3 * (n - 3) * (n * (n - 1) * (n - 2)) <
        (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right hquad hprod_pos
    linarith
  · have hk4 : 4 ≤ k₃ := by omega
    have hch3 : n.choose 3 ≤ n.choose k₃ := choose_three_le hk3 hkn
    have h1 : 1 ≤ n - 2 - k₃ := by omega
    have h6 : 6 ≤ (k₃ - 1) * (k₃ - 2) := by
      have : 3 ≤ k₃ - 1 := by omega
      have : 2 ≤ k₃ - 2 := by omega
      nlinarith
    have hrhs : (n - 1) * (n * (n - 1) * (n - 2)) ≤
        (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      rw [← hc3]
      calc
        (n - 1) * (6 * n.choose 3)
            ≤ (n - 1) * (6 * n.choose k₃) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 hch3)
        _ = (n - 1) * 6 * n.choose k₃ := by ring
        _ ≤ (n - 1) * ((n - 2 - k₃) * ((k₃ - 1) * (k₃ - 2))) * n.choose k₃ := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          nlinarith
        _ = (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by ring
    have hlt : (n - 3) * (n * (n - 1) * (n - 2)) < (n - 1) * (n * (n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hprod_pos
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338963.main := by
  intro h1 h2 h3 n hn i j hi hij hj
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Pair (1, 2): X_1 ∩ X_2 = ∅
    rcases hxi with ⟨k₁, hk1l, hk1u, hx1⟩
    rcases hxj with ⟨k₂, hk2l, hk2u, hx2⟩
    rw [deg1_eq hk1l hk1u] at hx1
    have hmul := congrArg (fun z : ℚ => ((n - 1 : ℕ) : ℚ) * z) (hx1.symm.trans hx2)
    rw [deg2_mul hk2l hk2u] at hmul
    have hnat : (n - 1) * (n - 1).choose k₁ = (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ := by
      exact_mod_cast hmul
    obtain ⟨j₀, hj₀, hchj⟩ := choose_exists_half hk1u
    rw [hchj] at hnat
    have hsym_k2 : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
        (n - 1) * (n - 1).choose j₀ = (n - 1 - k) * (k - 1) * n.choose k := by
      by_cases hk2h : 2 * k₂ ≤ n
      · exact ⟨k₂, hk2l, hk2h, hnat⟩
      · refine ⟨n - k₂, by omega, by omega, ?_⟩
        rw [deg2_symm_nat hk2l hk2u]
        exact hnat
    obtain ⟨k, hk2, hkhalf, heq⟩ := hsym_k2
    by_cases hpp : IsPrimePow n
    · exact x1_ne_x2_of_isPrimePow hn hpp (by omega) hk2 (by omega) heq
    · by_cases hkeq2 : k = 2
      · subst hkeq2
        exact x1_ne_x2_of_k_eq_2 hn hj₀ heq
      · have hk3 : 3 ≤ k := by omega
        by_cases hjlek : j₀ ≤ k
        · exact x1_ne_x2_of_j_le_k hn hk3 hkhalf hjlek heq
        · by_cases hjeq : j₀ = k + 1
          · subst hjeq
            exact x1_ne_x2_of_j_eq_k_add_1 hn hk3 hj₀ heq
          · have hkj2 : k + 2 ≤ j₀ := by omega
            have hpas := paseman_eq_of_x1_eq_x2 hn hkj2 (by omega) heq
            exact h1 n k j₀ hn hpp hk3 hkj2 hj₀ hpas
  · -- Pair (1, 3): X_1 ∩ X_3 = ∅
    rcases hxi with ⟨k₁, hk1l, hk1u, hx1⟩
    rcases hxj with ⟨k₃, hk3l, hk3u, hx3⟩
    rw [deg1_eq hk1l hk1u] at hx1
    have hmul := congrArg (fun z : ℚ => ((2 * (n - 2) : ℕ) : ℚ) * z) (hx1.symm.trans hx3)
    rw [deg3_mul hk3l hk3u] at hmul
    have hnat : 2 * (n - 2) * (n - 1).choose k₁ =
        (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      exact_mod_cast hmul
    obtain ⟨j₀, hj₀, hchj⟩ := choose_exists_half hk1u
    rw [hchj] at hnat
    by_cases hoddpp : IsPrimePow n ∧ ¬ 2 ∣ n
    · exact x1_ne_x3_of_odd_isPrimePow hn hoddpp.1 hoddpp.2 (by omega) hk3l hk3u hnat
    · have hcond : ¬ IsPrimePow n ∨ 2 ∣ n := by tauto
      by_cases hj1 : j₀ ≤ 1
      · exact x1_ne_x3_of_j_le_1 hn hk3l hk3u hj1 hnat
      · exact h2 n k₃ j₀ hn hcond hk3l hk3u (by omega) hj₀ hnat
  · -- Pair (2, 3): X_2 ∩ X_3 = ∅
    rcases hxi with ⟨k₂, hk2l, hk2u, hx2⟩
    rcases hxj with ⟨k₃, hk3l, hk3u, hx3⟩
    have hlhs : ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * x =
        ((2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ : ℕ) : ℚ) := by
      rw [hx2, mul_assoc, deg2_mul hk2l hk2u]
      push_cast; ring
    have hrhs : ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * x =
        (((n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ : ℕ) : ℚ) := by
      rw [hx3, show ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) *
          (((n : ℚ) - (3 : ℕ) + 1 - (k₃ : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k₃ : ℚ) *
            ((k₃ - 1).choose (3 - 1) : ℚ)) =
          ((n - 1 : ℕ) : ℚ) * (((2 * (n - 2) : ℕ) : ℚ) *
            (((n : ℚ) - (3 : ℕ) + 1 - (k₃ : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k₃ : ℚ) *
              ((k₃ - 1).choose (3 - 1) : ℚ))) by ring, deg3_mul hk3l hk3u]
      push_cast; ring
    have hnat : 2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ =
        (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      have hq : ((2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ : ℕ) : ℚ) =
          (((n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ : ℕ) : ℚ) := by
        rw [← hlhs, ← hrhs]
      exact_mod_cast hq
    have hsym_k2 : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
        2 * (n - 2) * (n - 1 - k) * (k - 1) * n.choose k =
          (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      by_cases hk2h : 2 * k₂ ≤ n
      · exact ⟨k₂, hk2l, hk2h, hnat⟩
      · refine ⟨n - k₂, by omega, by omega, ?_⟩
        have hs := deg2_symm_nat hk2l hk2u
        calc
          2 * (n - 2) * (n - 1 - (n - k₂)) * (n - k₂ - 1) * n.choose (n - k₂)
              = 2 * (n - 2) * ((n - 1 - (n - k₂)) * (n - k₂ - 1) * n.choose (n - k₂)) := by ring
          _ = 2 * (n - 2) * ((n - 1 - k₂) * (k₂ - 1) * n.choose k₂) := by rw [hs]
          _ = 2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ := by ring
          _ = (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := hnat
    obtain ⟨k, hk2, hkhalf, heq⟩ := hsym_k2
    by_cases hkeq2 : k = 2
    · subst hkeq2
      exact x2_ne_x3_of_k2_eq_2 hn hk3l hk3u heq
    · exact h3 n k k₃ hn (by omega) hkhalf hk3l hk3u heq

end OMA.R_mo_338963_R1
