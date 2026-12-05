import OMAStatements.S_mo_304251
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Wilson
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A structural reduction of Abdesselam's Conjecture 3 (MathOverflow 304251) on
the nonvanishing of the symmetric Wigner 6j Racah sum `racahSum k m`.

Proved unconditionally inside this file:
1. An exact three-term linear recurrence in `m` for `racahSum k m`, proved via
   a denominator-free integer telescoping certificate.
2. Exact discharge of the five infinite boundary families `m = k, k+1, k+2, k+3, k+4`
   for all `k >= 2`, uniquely isolating the sole zero `(k, m) = (2, 3)`.
3. The mod-6 congruence `racahSum k m ≡ (-1)^m * choose (k + m + 1) (2*k + 1) [ZMOD 6]`,
   yielding the necessary obstruction `6 ∣ choose (k + m + 1) (2*k + 1)`.
4. Exact factorization through an even integer polynomial `R_k(m + 1)`, yielding
   the falling-factorial divisibility `(m - k) * (m + k + 2) ∣ descFactorial (3*k + 1) k`.
5. Two infinite prime families discharged via Wilson's theorem modulo `p^2`:
   - `racahSum p m ≠ 0` for every prime `p >= 5` and all `m >= p`,
   - `racahSum (p + 1) m ≠ 0` for every odd prime `p >= 3` and all `m >= p + 1`.
6. An exact closed-form expansion of `R_k(x)` in the shifted even basis
   `B_r(x) = ∏_{i=0}^{r-1} (x^2 - (k + 1 + i)^2)`, proved via a bidiagonal
   operator identity, yielding unconditional effective upper bounds on all zeros:
   - for all even `k >= 6` and `2 * (m + 1)^2 >= k^4`: `racahSum k m ≠ 0`,
   - for all odd `k >= 5` and `2 * (m + 1) >= k^2`: `racahSum k m ≠ 0`.
   In particular, for every fixed `k >= 2`, the conjecture is reduced to a finite box.
7. Explicit discharge of `k = 2` and `k = 3`, which together with (5) resolves
   all `2 <= k <= 8` unconditionally.

The remaining open problem is reduced to two finite-window composite regimes:
- `H1`: even composite `k >= 10` (`k - 1` composite), `k + 5 <= m`,
        `2 * (m + 1)^2 < k^4`, with both arithmetic obstructions,
- `H2`: odd composite `k >= 9`, `k + 5 <= m`, `2 * (m + 1) < k^2`,
        with both arithmetic obstructions.
-/

namespace OMA.R_mo_304251_R1

open OMA.S_mo_304251
open scoped BigOperators

def H1 : Prop :=
  ∀ k m : ℕ, 10 ≤ k → Even k → ¬ Nat.Prime (k - 1) →
    k + 5 ≤ m → 2 * (m + 1) ^ 2 < k ^ 4 →
    6 ∣ Nat.choose (k + m + 1) (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k →
    OMA.S_mo_304251.racahSum k m ≠ 0

def H2 : Prop :=
  ∀ k m : ℕ, 9 ≤ k → Odd k → ¬ Nat.Prime k →
    k + 5 ≤ m → 2 * (m + 1) < k ^ 2 →
    6 ∣ Nat.choose (k + m + 1) (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k →
    OMA.S_mo_304251.racahSum k m ≠ 0

/-! ### Part 1: Exact 3-term recurrence via denominator-free telescoping -/

lemma choose_mul_right_int (n r : ℕ) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      ((n : ℤ) - (r : ℤ) + 1) * (Nat.choose n (r - 1) : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases h : r' ≤ n
  · have hnat := Nat.choose_succ_right_eq n r'
    have hcast : ((Nat.choose n (r' + 1) * (r' + 1) : ℕ) : ℤ) =
        ((Nat.choose n r' * (n - r') : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hcast ⊢
    linarith
  · have h1 : Nat.choose n (r' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n r' = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma choose_mul_left_int (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      (n : ℤ) * (Nat.choose (n - 1) (r - 1) : ℤ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  have hnat := Nat.add_one_mul_choose_eq n' r'
  have hcast : (((n' + 1) * Nat.choose n' r' : ℕ) : ℤ) =
      ((Nat.choose (n' + 1) (r' + 1) * (r' + 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

lemma choose_cube_shift (k j : ℕ) (hj : j ≤ k) :
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3 =
      ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by
  have hnat := Nat.choose_succ_right_eq k j
  have hcast : ((Nat.choose k (j + 1) * (j + 1) : ℕ) : ℤ) =
      ((Nat.choose k j * (k - j) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hj] at hcast
  have h1 : ((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) =
      ((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ) := by push_cast; linarith
  calc
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3
      = (((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ)) ^ 3 := by ring
    _ = (((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ)) ^ 3 := by rw [h1]
    _ = ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by ring

lemma telescope_term (k x j : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) (hj : j ≤ k) :
    ((x : ℤ) - k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
      ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    ((x : ℤ) + k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) =
    ((-1 : ℤ) ^ (k + (j + 1) + 1) * ((j + 1 : ℕ) : ℤ) ^ 3 *
      (Nat.choose (x + k + (j + 1) - 1) (3 * k) : ℤ) * (Nat.choose k (j + 1) : ℤ) ^ 3) -
    ((-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
      (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3) := by
  set N : ℕ := x + k + j
  set R : ℕ := 3 * k + 1
  have hN : 1 ≤ N := by omega
  have hR : 1 ≤ R := by omega
  have hN1 : x + 1 + k + j = N + 1 := by omega
  have hNm1 : x - 1 + k + j = N - 1 := by omega
  have hG1 : x + k + (j + 1) - 1 = N := by omega
  have hG0 : x + k + j - 1 = N - 1 := by omega
  have hRsub : R - 1 = 3 * k := by omega
  rw [hN1, hNm1, hG1, hG0]
  have hsign1 : (-1 : ℤ) ^ (k + (j + 1) + 1) = (-1 : ℤ) ^ (k + j) := by
    rw [show k + (j + 1) + 1 = (k + j) + 2 by omega, pow_add]; ring
  have hsign0 : (-1 : ℤ) ^ (k + j + 1) = -((-1 : ℤ) ^ (k + j)) := by
    rw [pow_succ]; ring
  rw [hsign1, hsign0]
  have hcube := choose_cube_shift k j hj
  have hrhs :
      (-1 : ℤ) ^ (k + j) * ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose N (3 * k) : ℤ) *
        (Nat.choose k (j + 1) : ℤ) ^ 3 -
      -(-1 : ℤ) ^ (k + j) * (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) *
        (Nat.choose k j : ℤ) ^ 3 =
      (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
         (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ)) := by
    linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose N (3 * k) : ℤ) * hcube
  rw [hrhs]
  have hcore :
      ((x : ℤ) - k) ^ 3 * (Nat.choose (N + 1) R : ℤ) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * (Nat.choose N R : ℤ) +
      ((x : ℤ) + k) ^ 3 * (Nat.choose (N - 1) R : ℤ) =
      ((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
      (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) := by
    have hNR_ne : ((N : ℤ) * (R : ℤ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hNR_ne
    have hpas : (Nat.choose (N + 1) R : ℤ) =
        (Nat.choose N R : ℤ) + (Nat.choose N (3 * k) : ℤ) := by
      have h1 : Nat.choose (N + 1) (3 * k + 1) = Nat.choose N (3 * k) + Nat.choose N (3 * k + 1) :=
        Nat.choose_succ_succ N (3 * k)
      have h2 : (Nat.choose (N + 1) R : ℤ) = (Nat.choose N (3 * k) : ℤ) + (Nat.choose N R : ℤ) := by
        exact_mod_cast h1
      linarith
    have h1 := choose_mul_right_int N R hR
    rw [hRsub] at h1
    have h2 := choose_mul_left_int N R hN hR
    rw [hRsub] at h2
    have h3 := choose_mul_right_int (N - 1) R hR
    rw [hRsub] at h3
    have hNsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
    rw [hNsub] at h3
    have hNdef : (N : ℤ) = (x : ℤ) + (k : ℤ) + (j : ℤ) := by exact_mod_cast rfl
    have hRdef : (R : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast rfl
    have e1 : (N : ℤ) * (R : ℤ) * (Nat.choose N R : ℤ) =
        (N : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination (N : ℤ) * h1
    have e2 : (N : ℤ) * (R : ℤ) * (Nat.choose (N + 1) R : ℤ) =
        (N : ℤ) * ((N : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      rw [hpas]
      linear_combination e1
    have e3 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
        (R : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination -(R : ℤ) * h2 + (R : ℤ) * h1
    have e4 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) R : ℤ) =
        ((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      have htmp : (N : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
          ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by linarith
      linear_combination (N : ℤ) * h3 + ((N : ℤ) - (R : ℤ)) * htmp
    have hpoly :
        ((x : ℤ) - k) ^ 3 * ((N : ℤ) * ((N : ℤ) + 1)) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * ((N : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) +
        ((x : ℤ) + k) ^ 3 * (((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1)) -
        ((k : ℤ) - j) ^ 3 * ((N : ℤ) * (R : ℤ)) -
        (j : ℤ) ^ 3 * ((R : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) = 0 := by
      rw [hNdef, hRdef]; ring
    linear_combination
      ((x : ℤ) - k) ^ 3 * e2 +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * e1 +
      ((x : ℤ) + k) ^ 3 * e4 -
      (j : ℤ) ^ 3 * e3 +
      (Nat.choose N (3 * k) : ℤ) * hpoly
  linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 * hcore

lemma racahSum_eq_sign_mul (k m : ℕ) :
    racahSum k m = (-1 : ℤ) ^ m *
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 := by
  unfold racahSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : k + m + j + 1 = m + 1 + k + j := by omega
  have h2 : (-1 : ℤ) ^ (k + m + j) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]; ring

lemma racahSum_recurrence (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((m : ℤ) + 1 - k) ^ 3 * racahSum k (m + 1) +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) * racahSum k m +
    ((m : ℤ) + 1 + k) ^ 3 * racahSum k (m - 1) = 0 := by
  set x : ℕ := m + 1
  have hx : 1 ≤ x := by omega
  have hsum :
      ((x : ℤ) - k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      ((x : ℤ) + k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    let g : ℕ → ℤ := fun j =>
      (-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
        (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3
    have hcongr :
        (∑ j ∈ Finset.range (k + 1),
          (((x : ℤ) - k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            ((x : ℤ) + k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3))) =
        ∑ j ∈ Finset.range (k + 1), (g (j + 1) - g j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact telescope_term k x j hk hx hjle
    rw [hcongr, Finset.sum_range_sub g (k + 1)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgk : g (k + 1) = 0 := by
      simp [g]
    rw [hgk, hg0, sub_self]
  have hp := racahSum_eq_sign_mul k (m + 1)
  have h0 := racahSum_eq_sign_mul k m
  have hm1 := racahSum_eq_sign_mul k (m - 1)
  have hm1_idx : m - 1 + 1 = m := by omega
  have hsign_m : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
  have hsign_m1 : (-1 : ℤ) ^ (m - 1) = (-1 : ℤ) ^ (m + 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  rw [hm1_idx, hsign_m1] at hm1
  have hmul :
      (-1 : ℤ) ^ (m + 1) *
        (((x : ℤ) - k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        ((x : ℤ) + k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3)) = 0 := by
    rw [hsum, mul_zero]
  have hxcast : (x : ℤ) = (m : ℤ) + 1 := by exact_mod_cast rfl
  have hxm1 : x - 1 = m := by omega
  rw [hxm1, hxcast] at hmul
  dsimp only [x] at hmul
  rw [hp, h0, hm1]
  linear_combination hmul +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) *
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) *
      (by linarith [hsign_m] : (-1 : ℤ) ^ m + (-1 : ℤ) ^ (m + 1) = 0)

/-! ### Part 2: Boundary families m = k, k+1, k+2, k+3, k+4 for all k >= 2 -/

lemma racahSum_sub_one (k : ℕ) (hk : 1 ≤ k) : racahSum k (k - 1) = 0 := by
  unfold racahSum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt : k + (k - 1) + j + 1 < 3 * k + 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

lemma racahSum_diag (k : ℕ) : racahSum k k = (-1 : ℤ) ^ k := by
  unfold racahSum
  rw [Finset.sum_range_succ]
  have hzero :
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k + k + j) * (Nat.choose (k + k + j + 1) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hlt : k + k + j + 1 < 3 * k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hzero, zero_add]
  have h3k : k + k + k + 1 = 3 * k + 1 := by omega
  rw [h3k, Nat.choose_self, Nat.choose_self]
  have hs : (-1 : ℤ) ^ (k + k + k) = (-1 : ℤ) ^ k := by
    rw [show k + k + k = 2 * k + k by omega, pow_add, pow_mul]
    norm_num
  rw [hs]; ring

lemma racahSum_add_one (k : ℕ) (hk : 1 ≤ k) :
    racahSum k (k + 1) = (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) ^ 2 * (2 - (k : ℤ)) := by
  have hrec := racahSum_recurrence k k hk hk
  rw [racahSum_diag k, racahSum_sub_one k hk] at hrec
  have hs : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
  rw [hs]
  linear_combination hrec

lemma racahSum_add_two_eq (k : ℕ) (hk : 1 ≤ k) :
    8 * racahSum k (k + 2) =
      (-1 : ℤ) ^ k *
        (24 + 60 * (k : ℤ) + 36 * (k : ℤ) ^ 2 - 17 * (k : ℤ) ^ 3 -
          21 * (k : ℤ) ^ 4 - 3 * (k : ℤ) ^ 5 + (k : ℤ) ^ 6) := by
  have hrec := racahSum_recurrence k (k + 1) hk (by omega)
  have hidx : k + 1 + 1 = k + 2 := by omega
  rw [hidx] at hrec
  simp only [Nat.add_sub_cancel] at hrec
  rw [racahSum_add_one k hk, racahSum_diag k] at hrec
  have hs : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
  rw [hs] at hrec
  push_cast at hrec
  linear_combination hrec

lemma racahSum_add_three_eq (k : ℕ) (hk : 1 ≤ k) :
    216 * racahSum k (k + 3) =
      (-1 : ℤ) ^ (k + 1) *
        (864 + 2808 * (k : ℤ) + 2916 * (k : ℤ) ^ 2 + 262 * (k : ℤ) ^ 3 -
          1503 * (k : ℤ) ^ 4 - 957 * (k : ℤ) ^ 5 - 126 * (k : ℤ) ^ 6 +
          48 * (k : ℤ) ^ 7 + 9 * (k : ℤ) ^ 8 - (k : ℤ) ^ 9) := by
  have hrec := racahSum_recurrence k (k + 2) hk (by omega)
  have hidx : k + 2 + 1 = k + 3 := by omega
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hidx, hsub] at hrec
  have h2 := racahSum_add_two_eq k hk
  have h1 := racahSum_add_one k hk
  have hs : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
  rw [h1] at hrec
  rw [hs] at hrec ⊢
  push_cast at hrec
  linear_combination 8 * hrec -
    (2 * ((k : ℤ) + 3) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 3)) * h2

lemma racahSum_add_four_eq (k : ℕ) (hk : 1 ≤ k) :
    13824 * racahSum k (k + 4) =
      (-1 : ℤ) ^ k *
        (69120 + 266112 * (k : ℤ) + 368064 * (k : ℤ) ^ 2 + 156008 * (k : ℤ) ^ 3 -
          126204 * (k : ℤ) ^ 4 - 175434 * (k : ℤ) ^ 5 - 73369 * (k : ℤ) ^ 6 -
          5718 * (k : ℤ) ^ 7 + 4359 * (k : ℤ) ^ 8 + 970 * (k : ℤ) ^ 9 -
          51 * (k : ℤ) ^ 10 - 18 * (k : ℤ) ^ 11 + (k : ℤ) ^ 12) := by
  have hrec := racahSum_recurrence k (k + 3) hk (by omega)
  have hidx : k + 3 + 1 = k + 4 := by omega
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hidx, hsub] at hrec
  have h3 := racahSum_add_three_eq k hk
  have h2 := racahSum_add_two_eq k hk
  have hs : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
  rw [hs] at h3
  push_cast at hrec
  linear_combination 216 * hrec -
    (2 * ((k : ℤ) + 4) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 4)) * h3 -
    27 * (2 * (k : ℤ) + 4) ^ 3 * h2

lemma racahSum_add_two_ne_zero (k : ℕ) (hk : 2 ≤ k) :
    racahSum k (k + 2) ≠ 0 := by
  intro hz
  have h := racahSum_add_two_eq k (by omega)
  rw [hz, mul_zero] at h
  have hsign : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hcore :
      24 + 60 * (k : ℤ) + 36 * (k : ℤ) ^ 2 - 17 * (k : ℤ) ^ 3 -
        21 * (k : ℤ) ^ 4 - 3 * (k : ℤ) ^ 5 + (k : ℤ) ^ 6 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hsign
  by_cases h7 : k < 7
  · interval_cases k <;> norm_num at hcore
  · set t : ℤ := (k : ℤ) - 7
    have ht : 0 ≤ t := by omega
    have hk_eq : (k : ℤ) = t + 7 := by omega
    rw [hk_eq] at hcore
    have hgt : (0 : ℤ) <
        13184 + 34080 * t + 19230 * t ^ 2 + 4785 * t ^ 3 + 609 * t ^ 4 +
          39 * t ^ 5 + t ^ 6 := by positivity
    linarith

lemma racahSum_add_three_ne_zero (k : ℕ) (hk : 2 ≤ k) :
    racahSum k (k + 3) ≠ 0 := by
  intro hz
  have h := racahSum_add_three_eq k (by omega)
  rw [hz, mul_zero] at h
  have hsign : (-1 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
  have hcore :
      864 + 2808 * (k : ℤ) + 2916 * (k : ℤ) ^ 2 + 262 * (k : ℤ) ^ 3 -
        1503 * (k : ℤ) ^ 4 - 957 * (k : ℤ) ^ 5 - 126 * (k : ℤ) ^ 6 +
        48 * (k : ℤ) ^ 7 + 9 * (k : ℤ) ^ 8 - (k : ℤ) ^ 9 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hsign
  by_cases h12 : k < 12
  · interval_cases k <;> norm_num at hcore
  · set t : ℤ := (k : ℤ) - 12
    have ht : 0 ≤ t := by omega
    have hk_eq : (k : ℤ) = t + 12 := by omega
    rw [hk_eq] at hcore
    have hgt : (0 : ℤ) <
        214643520 + 584195976 * t + 343668708 * t ^ 2 + 96379370 * t ^ 3 +
          15717195 * t ^ 4 + 1606701 * t ^ 5 + 104958 * t ^ 6 + 4272 * t ^ 7 +
          99 * t ^ 8 + t ^ 9 := by positivity
    linarith

lemma racahSum_add_four_ne_zero (k : ℕ) (hk : 2 ≤ k) :
    racahSum k (k + 4) ≠ 0 := by
  intro hz
  have h := racahSum_add_four_eq k (by omega)
  rw [hz, mul_zero] at h
  have hsign : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hcore :
      69120 + 266112 * (k : ℤ) + 368064 * (k : ℤ) ^ 2 + 156008 * (k : ℤ) ^ 3 -
        126204 * (k : ℤ) ^ 4 - 175434 * (k : ℤ) ^ 5 - 73369 * (k : ℤ) ^ 6 -
        5718 * (k : ℤ) ^ 7 + 4359 * (k : ℤ) ^ 8 + 970 * (k : ℤ) ^ 9 -
        51 * (k : ℤ) ^ 10 - 18 * (k : ℤ) ^ 11 + (k : ℤ) ^ 12 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hsign
  by_cases h17 : k < 17
  · interval_cases k <;> norm_num at hcore
  · set t : ℤ := (k : ℤ) - 17
    have ht : 0 ≤ t := by omega
    have hk_eq : (k : ℤ) = t + 17 := by omega
    rw [hk_eq] at hcore
    have hgt : (0 : ℤ) <
        3973961378304 + 25157073550464 * t + 16648060444992 * t ^ 2 +
          5148942720264 * t ^ 3 + 954778205556 * t ^ 4 + 117377061006 * t ^ 5 +
          10035903491 * t ^ 6 + 609023430 * t ^ 7 + 26240799 * t ^ 8 +
          787050 * t ^ 9 + 15657 * t ^ 10 + 186 * t ^ 11 + t ^ 12 := by positivity
    linarith

/-! ### Part 3: Mod-6 congruence and Swiss-cheese obstruction -/

lemma int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (n : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma int_cube_modEq_six (a : ℤ) : a ^ 3 ≡ a [ZMOD 6] := by
  rw [Int.modEq_iff_dvd]
  have h2 : (2 : ℤ) ∣ a - a ^ 3 := by
    have hr := Int.emod_two_eq_zero_or_one a
    rcases hr with h0 | h1
    · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
      exact ⟨q - 4 * q ^ 3, by rw [hq]; ring⟩
    · set q : ℤ := a / 2
      have hq : a = 2 * q + 1 := by
        have := Int.emod_add_mul_ediv a 2
        linarith
      exact ⟨-(4 * q ^ 3 + 6 * q ^ 2 + 2 * q), by rw [hq]; ring⟩
  have h3 : (3 : ℤ) ∣ a - a ^ 3 := by
    have hlt : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
    have hge : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
    set q : ℤ := a / 3
    have ha : a = 3 * q + a % 3 := by
      have := Int.emod_add_mul_ediv a 3
      linarith
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2'
    · rw [h0] at ha; exact ⟨q - 9 * q ^ 3, by rw [ha]; ring⟩
    · rw [h1] at ha; exact ⟨-(9 * q ^ 3 + 9 * q ^ 2 + 2 * q), by rw [ha]; ring⟩
    · rw [h2'] at ha; exact ⟨-(9 * q ^ 3 + 18 * q ^ 2 + 11 * q + 2), by rw [ha]; ring⟩
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  exact ⟨u - v, by linarith⟩

lemma sum_alt_choose_mul_choose :
    ∀ (k n r : ℕ), k ≤ r →
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j) r : ℤ) * (Nat.choose k j : ℤ)) =
        (Nat.choose n (r - k) : ℤ)
  | 0, n, r, _ => by simp
  | k + 1, n, r, hkr => by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hkr' : k ≤ r' := by omega
    rw [Finset.sum_range_succ']
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + 1 + (j + 1)) * (Nat.choose (n + (j + 1)) (r' + 1) : ℤ) *
            (Nat.choose (k + 1) (j + 1) : ℤ)) =
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j + 1) (r' + 1) : ℤ) * (Nat.choose k j : ℤ)) +
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j + 1) (r' + 1) : ℤ) * (Nat.choose k (j + 1) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : (-1 : ℤ) ^ (k + 1 + (j + 1)) = (-1 : ℤ) ^ (k + j) := by
        rw [show k + 1 + (j + 1) = (k + j) + 2 by omega, pow_add]; ring
      have hp : (Nat.choose (k + 1) (j + 1) : ℤ) =
          (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ k j
      rw [hs, hp, show n + (j + 1) = n + j + 1 by omega]
      ring
    rw [hsplit]
    have hshift :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j + 1) (r' + 1) : ℤ) * (Nat.choose k (j + 1) : ℤ)) +
        (-1 : ℤ) ^ (k + 1 + 0) * (Nat.choose (n + 0) (r' + 1) : ℤ) * (Nat.choose (k + 1) 0 : ℤ) =
        -(∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j) (r' + 1) : ℤ) * (Nat.choose k j : ℤ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
      rw [hlast, Nat.cast_zero, mul_zero, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      have hneg :
          -(∑ j ∈ Finset.range k,
              (-1 : ℤ) ^ (k + (j + 1)) * (Nat.choose (n + (j + 1)) (r' + 1) : ℤ) * (Nat.choose k (j + 1) : ℤ)) =
          ∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j + 1) (r' + 1) : ℤ) * (Nat.choose k (j + 1) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ, show n + (j + 1) = n + j + 1 by omega]
        ring
      have h0 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ (k + 0)) := by
        rw [add_zero, pow_succ]; ring
      rw [add_zero, Nat.add_zero, Nat.cast_one, mul_one, mul_one, h0]
      linarith [hneg]
    have hcomb :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j + 1) (r' + 1) : ℤ) * (Nat.choose k j : ℤ)) -
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j) (r' + 1) : ℤ) * (Nat.choose k j : ℤ)) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (n + j) r' : ℤ) * (Nat.choose k j : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp : (Nat.choose (n + j + 1) (r' + 1) : ℤ) =
          (Nat.choose (n + j) r' : ℤ) + (Nat.choose (n + j) (r' + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ (n + j) r'
      rw [hp]; ring
    have hih := sum_alt_choose_mul_choose k n r' hkr'
    have hsub : r' + 1 - (k + 1) = r' - k := by omega
    rw [hsub]
    linarith

lemma racahSum_modEq_six (k m : ℕ) :
    racahSum k m ≡ (-1 : ℤ) ^ m * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) [ZMOD 6] := by
  rw [racahSum_eq_sign_mul]
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3) ≡
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (k + m + 1 + j) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ)) [ZMOD 6] := by
    refine int_modEq_sum (Finset.range (k + 1)) _ _ 6 fun j _ => ?_
    rw [show m + 1 + k + j = k + m + 1 + j by omega]
    exact (Int.ModEq.refl _).mul (int_cube_modEq_six (Nat.choose k j : ℤ))
  have hval := sum_alt_choose_mul_choose k (k + m + 1) (3 * k + 1) (by omega)
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hval
  rw [hval] at hsum
  exact (Int.ModEq.refl _).mul hsum

lemma six_dvd_choose_of_racahSum_eq_zero (k m : ℕ) (hz : racahSum k m = 0) :
    6 ∣ Nat.choose (k + m + 1) (2 * k + 1) := by
  have hmod := racahSum_modEq_six k m
  rw [hz] at hmod
  have hdvd : (6 : ℤ) ∣ (-1 : ℤ) ^ m * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
    simpa using hmod.symm.dvd
  have hdvd2 : (6 : ℤ) ∣ (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
    have hmul := dvd_mul_of_dvd_right hdvd ((-1 : ℤ) ^ m)
    have hsq : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ)) =
        (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
      rw [← mul_assoc, ← pow_add, show m + m = 2 * m by omega, pow_mul]
      norm_num
    rwa [hsq] at hmul
  exact_mod_cast hdvd2

/-! ### Part 4: Exact factorization through the even polynomial R_k and divisibility -/

lemma descFactorial_eq_prod_asc (a l : ℕ) :
    ((a + l).descFactorial l : ℤ) = ∏ r ∈ Finset.range l, ((a : ℤ) + (r : ℤ) + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h : (a + (l + 1)).descFactorial (l + 1) = (a + l + 1) * (a + l).descFactorial l := by
      rw [show a + (l + 1) = (a + l) + 1 by omega, Nat.succ_descFactorial_succ]
    rw [h]
    push_cast
    ring

lemma descFactorial_eq_prod_desc (a l : ℕ) (hl : l ≤ a) :
    (a.descFactorial l : ℤ) = ∏ s ∈ Finset.range l, ((a : ℤ) - (s : ℤ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (by omega : l ≤ a)]
    ring

lemma descFactorial_add_eq (a b c : ℕ) :
    a.descFactorial (b + c) = a.descFactorial b * (a - b).descFactorial c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hsub : a - (b + c) = a - b - c := by omega
    rw [hsub]
    ring

lemma descFactorial_split_term (k m j : ℕ) (hm : k ≤ m) (hj : j ≤ k) :
    (Nat.descFactorial (3 * k + 1) k : ℤ) * (Nat.choose (k + m + j + 1) (3 * k + 1) : ℤ) =
      (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)) := by
  have hfac_ne : (((3 * k + 1).factorial : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (3 * k + 1)
  apply mul_left_cancel₀ hfac_ne
  have hfac_split : ((3 * k + 1).factorial : ℕ) =
      (3 * k + 1).descFactorial k * (2 * k + 1).factorial := by
    have h1 := descFactorial_add_eq (3 * k + 1) k (2 * k + 1)
    rw [show k + (2 * k + 1) = 3 * k + 1 by omega,
        show 3 * k + 1 - k = 2 * k + 1 by omega,
        Nat.descFactorial_self, Nat.descFactorial_self] at h1
    exact h1
  have hlhs :
      ((3 * k + 1).factorial : ℤ) *
        ((Nat.descFactorial (3 * k + 1) k : ℤ) * (Nat.choose (k + m + j + 1) (3 * k + 1) : ℤ)) =
      (Nat.descFactorial (3 * k + 1) k : ℤ) *
        ((k + m + j + 1).descFactorial (3 * k + 1) : ℤ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (k + m + j + 1) (3 * k + 1)
    have hcast : ((k + m + j + 1).descFactorial (3 * k + 1) : ℤ) =
        ((3 * k + 1).factorial : ℤ) * (Nat.choose (k + m + j + 1) (3 * k + 1) : ℤ) := by
      exact_mod_cast hnat
    linear_combination -(Nat.descFactorial (3 * k + 1) k : ℤ) * hcast
  have hrhs1 :
      ((3 * k + 1).factorial : ℤ) * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) =
      (Nat.descFactorial (3 * k + 1) k : ℤ) *
        ((k + m + 1).descFactorial (2 * k + 1) : ℤ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (k + m + 1) (2 * k + 1)
    have hcast : ((k + m + 1).descFactorial (2 * k + 1) : ℤ) =
        ((2 * k + 1).factorial : ℤ) * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
      exact_mod_cast hnat
    have hfc : ((3 * k + 1).factorial : ℤ) =
        (Nat.descFactorial (3 * k + 1) k : ℤ) * ((2 * k + 1).factorial : ℤ) := by
      exact_mod_cast hfac_split
    rw [hfc]
    linear_combination -(Nat.descFactorial (3 * k + 1) k : ℤ) * hcast
  rw [hlhs]
  have hmid :
      ((k + m + j + 1).descFactorial (3 * k + 1) : ℤ) =
      ((k + m + 1).descFactorial (2 * k + 1) : ℤ) *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)) := by
    by_cases hlt : m - k < k - j
    · have h0 : (k + m + j + 1).descFactorial (3 * k + 1) = 0 :=
        Nat.descFactorial_of_lt (by omega)
      rw [h0, Nat.cast_zero]
      have hmem : m - k ∈ Finset.range (k - j) := Finset.mem_range.mpr hlt
      have hprod0 : (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)) = 0 := by
        refine Finset.prod_eq_zero hmem ?_
        have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := Nat.cast_sub hm
        rw [hsub]; ring
      rw [hprod0, mul_zero]
    · have hle : k - j ≤ m - k := by omega
      have hstep1 :
          (k + m + j + 1).descFactorial (3 * k + 1) =
          (k + m + j + 1).descFactorial j * (k + m + 1).descFactorial (3 * k + 1 - j) := by
        have h := descFactorial_add_eq (k + m + j + 1) j (3 * k + 1 - j)
        rw [show j + (3 * k + 1 - j) = 3 * k + 1 by omega,
            show k + m + j + 1 - j = k + m + 1 by omega] at h
        exact h
      have hstep2 :
          (k + m + 1).descFactorial (3 * k + 1 - j) =
          (k + m + 1).descFactorial (2 * k + 1) * (m - k).descFactorial (k - j) := by
        have h := descFactorial_add_eq (k + m + 1) (2 * k + 1) (k - j)
        rw [show 2 * k + 1 + (k - j) = 3 * k + 1 - j by omega,
            show k + m + 1 - (2 * k + 1) = m - k by omega] at h
        exact h
      rw [hstep1, hstep2]
      push_cast
      have hprod1 : ((k + m + j + 1).descFactorial j : ℤ) =
          ∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1) := by
        rw [show k + m + j + 1 = (k + m + 1) + j by omega, descFactorial_eq_prod_asc]
        refine Finset.prod_congr rfl fun r _ => by push_cast; ring
      have hprod2 : ((m - k).descFactorial (k - j) : ℤ) =
          ∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1) := by
        rw [descFactorial_eq_prod_desc (m - k) (k - j) hle]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := Nat.cast_sub hm
        rw [hsub]; ring
      rw [hprod1, hprod2]; ring
  calc
    (Nat.descFactorial (3 * k + 1) k : ℤ) * ((k + m + j + 1).descFactorial (3 * k + 1) : ℤ)
      = (Nat.descFactorial (3 * k + 1) k : ℤ) * ((k + m + 1).descFactorial (2 * k + 1) : ℤ) *
          (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)) := by
        rw [hmid]; ring
    _ = ((3 * k + 1).factorial : ℤ) *
          ((Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
            (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) := by
        rw [← hrhs1]; ring

lemma descFactorial_mul_racahSum_eq (k m : ℕ) (hm : k ≤ m) :
    (Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k m =
      (-1 : ℤ) ^ m * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)) := by
  unfold racahSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm := descFactorial_split_term k m j hm hjle
  have hsign : (-1 : ℤ) ^ (k + m + j) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [hsign]
  linear_combination (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 * hterm

lemma residual_eq_zero_of_racahSum_eq_zero (k m : ℕ) (hm : k ≤ m)
    (hz : racahSum k m = 0) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) = 0 := by
  have h := descFactorial_mul_racahSum_eq k m hm
  rw [hz, mul_zero] at h
  have hsign : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hch : (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  rcases mul_eq_zero.mp h.symm with hleft | hright
  · exact absurd hleft (mul_ne_zero hsign hch)
  · exact hright

lemma residual_at_diag (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (((k : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((k : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) =
      (Nat.descFactorial (3 * k + 1) k : ℤ) := by
  have h := descFactorial_mul_racahSum_eq k k (le_refl k)
  rw [racahSum_diag k, show k + k + 1 = 2 * k + 1 by omega, Nat.choose_self, Nat.cast_one,
      mul_one] at h
  have hsign : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  apply mul_left_cancel₀ hsign
  linear_combination -h

lemma coeff_comp_neg_X (P : Polynomial ℤ) (n : ℕ) :
    (P.comp (-Polynomial.X)).coeff n = (-1 : ℤ) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
    ring
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
        show (-1 : Polynomial ℤ) ^ m = Polynomial.C ((-1 : ℤ) ^ m) by simp,
        ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp; ring
    · simp [h]

lemma poly_eval_sub_dvd_sq_sub_sq (k : ℕ) (x y : ℤ) :
    (x ^ 2 - y ^ 2) ∣
      ((∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (x - (k : ℤ) - (s : ℤ) - 1))) -
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (y + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (y - (k : ℤ) - (s : ℤ) - 1)))) := by
  let P : Polynomial ℤ :=
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3) *
        (∏ r ∈ Finset.range j, (Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1))) *
        (∏ s ∈ Finset.range (k - j), (Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1)))
  have heval : ∀ z : ℤ, P.eval z =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (z + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (z - (k : ℤ) - (s : ℤ) - 1)) := by
    intro z
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun r _ => by ring
    · refine Finset.prod_congr rfl fun s _ => by ring
  rw [← heval x, ← heval y]
  have heven : P.comp (-Polynomial.X) = P := by
    simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.prod_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hksub : k + 1 - 1 - j = k - j := by omega
    have hksub2 : k - (k - j) = j := by omega
    rw [hksub, hksub2, Nat.choose_symm hjle]
    have hp1 :
        (∏ r ∈ Finset.range (k - j),
          (-Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1))) =
        Polynomial.C ((-1 : ℤ) ^ (k - j)) *
          ∏ s ∈ Finset.range (k - j),
            (Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1)) := by
      have h1 : ∀ r, -Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1) =
          Polynomial.C (-1 : ℤ) * (Polynomial.X - Polynomial.C ((k : ℤ) + (r : ℤ) + 1)) := by
        intro r; simp; ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← map_pow]
    have hp2 :
        (∏ s ∈ Finset.range j,
          (-Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1))) =
        Polynomial.C ((-1 : ℤ) ^ j) *
          ∏ r ∈ Finset.range j,
            (Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1)) := by
      have h2 : ∀ s, -Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1) =
          Polynomial.C (-1 : ℤ) * (Polynomial.X + Polynomial.C ((k : ℤ) + (s : ℤ) + 1)) := by
        intro s; simp; ring
      simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← map_pow]
    rw [hp1, hp2]
    have hsign : (-1 : ℤ) ^ (k + (k - j)) * (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ j =
        (-1 : ℤ) ^ (k + j) := by
      rw [← pow_add, ← pow_add]
      have hpar : (k + (k - j)) + (k - j) + j = 2 * (k - j) + (k + j) := by omega
      rw [hpar, pow_add, pow_mul]; norm_num
    calc
      Polynomial.C ((-1 : ℤ) ^ (k + (k - j)) * (Nat.choose k j : ℤ) ^ 3) *
        (Polynomial.C ((-1 : ℤ) ^ (k - j)) *
          ∏ s ∈ Finset.range (k - j), (Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1))) *
        (Polynomial.C ((-1 : ℤ) ^ j) *
          ∏ r ∈ Finset.range j, (Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1)))
        = Polynomial.C ((-1 : ℤ) ^ (k + (k - j)) * (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ j *
            (Nat.choose k j : ℤ) ^ 3) *
          (∏ r ∈ Finset.range j, (Polynomial.X + Polynomial.C ((k : ℤ) + (r : ℤ) + 1))) *
          (∏ s ∈ Finset.range (k - j), (Polynomial.X - Polynomial.C ((k : ℤ) + (s : ℤ) + 1))) := by
          simp only [map_mul]; ring
      _ = _ := by rw [hsign]
  have hcoeff_odd : ∀ n : ℕ, Odd n → P.coeff n = 0 := by
    intro n hn
    have h := congr_arg (fun q : Polynomial ℤ => q.coeff n) heven
    rw [coeff_comp_neg_X] at h
    rw [hn.neg_one_pow] at h
    omega
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun n hn => ?_
  have hne : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hev : Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · exact absurd (hcoeff_odd n ho) hne
  obtain ⟨t, rfl⟩ := hev
  have hsub : P.coeff (t + t) * x ^ (t + t) - P.coeff (t + t) * y ^ (t + t) =
      P.coeff (t + t) * ((x ^ 2) ^ t - (y ^ 2) ^ t) := by
    rw [show t + t = 2 * t by omega, pow_mul, pow_mul]; ring
  rw [hsub]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (x ^ 2) (y ^ 2) t) _

lemma dvd_descFactorial_of_racahSum_eq_zero (k m : ℕ) (hm : k ≤ m)
    (hz : racahSum k m = 0) :
    (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k := by
  have hres0 := residual_eq_zero_of_racahSum_eq_zero k m hm hz
  have hdiag := residual_at_diag k
  have hdvd := poly_eval_sub_dvd_sq_sub_sq k ((m : ℤ) + 1) ((k : ℤ) + 1)
  rw [hres0, hdiag, zero_sub, dvd_neg] at hdvd
  have hsq : ((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1) ^ 2 =
      (((m - k) * (m + k + 2) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hm]; ring
  rw [hsq] at hdvd
  exact_mod_cast hdvd

/-! ### Part 5: Wilson's theorem modulo p^2 and two infinite prime families -/

lemma prod_consecutive_modEq_sq (p : ℕ) (hp : Nat.Prime p) (a c : ℤ) (r₀ : ℕ)
    (hr₀ : r₀ < p) (hdiv : a + (r₀ : ℤ) = c * (p : ℤ)) :
    (∏ t ∈ Finset.range p, (a + (t : ℤ))) ≡ -(c * (p : ℤ)) [ZMOD ((p : ℤ) ^ 2)] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmem : r₀ ∈ Finset.range p := Finset.mem_range.mpr hr₀
  rw [← Finset.mul_prod_erase (Finset.range p) (fun t : ℕ => a + (t : ℤ)) hmem, hdiv]
  set Q : ℤ := ∏ t ∈ (Finset.range p).erase r₀, (a + (t : ℤ))
  have hQ_zmod : (Q : ZMod p) = -1 := by
    have hcast : (Q : ZMod p) = ∏ t ∈ (Finset.range p).erase r₀, ((t : ZMod p) - (r₀ : ZMod p)) := by
      simp only [Q, Int.cast_prod, Int.cast_add, Int.cast_natCast]
      refine Finset.prod_congr rfl fun t _ => ?_
      have ha : (a : ZMod p) + (r₀ : ZMod p) = 0 := by
        have h1 : ((a + (r₀ : ℤ) : ℤ) : ZMod p) = ((c * (p : ℤ) : ℤ) : ZMod p) := by rw [hdiv]
        simpa using h1
      calc
        (a : ZMod p) + (t : ZMod p) = ((a : ZMod p) + (r₀ : ZMod p)) + ((t : ZMod p) - (r₀ : ZMod p)) := by ring
        _ = (t : ZMod p) - (r₀ : ZMod p) := by rw [ha, zero_add]
    rw [hcast]
    have hbij :
        (∏ t ∈ (Finset.range p).erase r₀, ((t : ZMod p) - (r₀ : ZMod p))) =
        ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x := by
      refine Finset.prod_bij (fun t _ => (t : ZMod p) - (r₀ : ZMod p)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hzero
        have heq : (t : ZMod p) = (r₀ : ZMod p) := sub_eq_zero.mp hzero
        have ht_lt : t < p := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
        have ht_ne : t ≠ r₀ := (Finset.mem_erase.mp ht).1
        have hnat : t % p = r₀ % p := by
          have := (ZMod.natCast_eq_natCast_iff' t r₀ p).mp heq
          exact this
        rw [Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt hr₀] at hnat
        exact ht_ne hnat
      · intro t1 ht1 t2 ht2 heq
        have h1 : (t1 : ZMod p) = (t2 : ZMod p) := by
          calc
            (t1 : ZMod p) = ((t1 : ZMod p) - (r₀ : ZMod p)) + (r₀ : ZMod p) := by ring
            _ = ((t2 : ZMod p) - (r₀ : ZMod p)) + (r₀ : ZMod p) := by rw [heq]
            _ = (t2 : ZMod p) := by ring
        have hnat := (ZMod.natCast_eq_natCast_iff' t1 t2 p).mp h1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase ht1)),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase ht2))] at hnat
        exact hnat
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        refine ⟨(x + (r₀ : ZMod p)).val, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_range]
          refine ⟨?_, ZMod.val_lt _⟩
          intro hval
          have h1 : x + (r₀ : ZMod p) = (r₀ : ZMod p) := by
            rw [← ZMod.natCast_zmod_val (x + (r₀ : ZMod p)), hval]
          exact hx0 (by simpa using h1)
        · simp
      · intro _ _; rfl
    rw [hbij]
    have hprod_ico :
        (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x) =
        ((p - 1).factorial : ZMod p) := by
      rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod]
      refine Finset.prod_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hv => hx0 ((ZMod.val_eq_zero x).mp hv))
        have hlt : x.val < p := ZMod.val_lt x
        rw [Finset.mem_Ico]
        omega
      · intro x1 _ x2 _ hval
        exact ZMod.val_injective p hval
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨(b : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        have hdiv_b : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
        have hle : p ≤ b := Nat.le_of_dvd (by omega) hdiv_b
        omega
      · intro x _; simp
    rw [hprod_ico]
    exact ZMod.wilsons_lemma p
  have hQp : (p : ℤ) ∣ Q + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hQ_zmod]
  obtain ⟨u, hu⟩ := hQp
  rw [Int.modEq_iff_dvd]
  exact ⟨-(c * u), by linear_combination -(c * (p : ℤ)) * hu⟩

lemma prod_consecutive_dvd (p : ℕ) (hp : Nat.Prime p) (a : ℤ) :
    (p : ℤ) ∣ ∏ t ∈ Finset.range p, (a + (t : ℤ)) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set r : ℤ := (-a) % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg (-a) (ne_of_gt hp_pos)
  have hrlt : r < (p : ℤ) := Int.emod_lt_of_pos (-a) hp_pos
  set r₀ : ℕ := r.toNat
  have hr₀_cast : (r₀ : ℤ) = r := Int.toNat_of_nonneg hr0
  have hr₀_lt : r₀ < p := by omega
  have hdiv : (p : ℤ) ∣ a + (r₀ : ℤ) := by
    rw [hr₀_cast]
    have h := Int.emod_add_mul_ediv (-a) (p : ℤ)
    exact ⟨-((-a) / (p : ℤ)), by linarith⟩
  exact dvd_trans hdiv (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr₀_lt))

lemma prod_neg_range_eq (k : ℕ) (x : ℤ) :
    (∏ s ∈ Finset.range k, (x - (k : ℤ) - (s : ℤ) - 1)) =
      ∏ t ∈ Finset.range k, (x - 2 * (k : ℤ) + (t : ℤ)) := by
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun t ht => ?_
  have htlt : t < k := Finset.mem_range.mp ht
  have hsub : ((k - 1 - t : ℕ) : ℤ) = (k : ℤ) - 1 - (t : ℤ) := by
    have h1 : t ≤ k - 1 := by omega
    have h2 : 1 ≤ k := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]; simp
  rw [hsub]; ring

lemma racahSum_ne_zero_of_prime (p m : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hm : p ≤ m) :
    racahSum p m ≠ 0 := by
  intro hz
  have hres0 := residual_eq_zero_of_racahSum_eq_zero p m hm hz
  set x : ℤ := (m : ℤ) + 1
  have hmod :
      (∑ j ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p + j) * (Nat.choose p j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + (p : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p - j), (x - (p : ℤ) - (s : ℤ) - 1))) ≡
      ((∏ r ∈ Finset.range p, (x + (p : ℤ) + 1 + (r : ℤ))) -
       (∏ t ∈ Finset.range p, (x - 2 * (p : ℤ) + (t : ℤ)))) [ZMOD ((p : ℤ) ^ 2)] := by
    rw [Finset.sum_range_succ]
    have hsplit_p :
        (∑ j ∈ Finset.range p,
          (-1 : ℤ) ^ (p + j) * (Nat.choose p j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, (x + (p : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p - j), (x - (p : ℤ) - (s : ℤ) - 1))) =
        (∑ j ∈ Finset.range (p - 1),
          (-1 : ℤ) ^ (p + (j + 1)) * (Nat.choose p (j + 1) : ℤ) ^ 3 *
            (∏ r ∈ Finset.range (j + 1), (x + (p : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p - (j + 1)), (x - (p : ℤ) - (s : ℤ) - 1))) +
        (-1 : ℤ) ^ (p + 0) * (Nat.choose p 0 : ℤ) ^ 3 *
          (∏ r ∈ Finset.range 0, (x + (p : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p - 0), (x - (p : ℤ) - (s : ℤ) - 1)) := by
      have hp_eq : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
      rw [hp_eq, Finset.sum_range_succ']
    rw [hsplit_p]
    have hmid :
        (∑ j ∈ Finset.range (p - 1),
          (-1 : ℤ) ^ (p + (j + 1)) * (Nat.choose p (j + 1) : ℤ) ^ 3 *
            (∏ r ∈ Finset.range (j + 1), (x + (p : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p - (j + 1)), (x - (p : ℤ) - (s : ℤ) - 1))) ≡
        0 [ZMOD ((p : ℤ) ^ 2)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun j hj => ?_
      have hjlt : j < p - 1 := Finset.mem_range.mp hj
      have hdvd : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      have hzd : (p : ℤ) ∣ (Nat.choose p (j + 1) : ℤ) := by exact_mod_cast hdvd
      have hsq : (p : ℤ) ^ 2 ∣ (Nat.choose p (j + 1) : ℤ) ^ 3 := by
        obtain ⟨u, hu⟩ := hzd
        exact ⟨(p : ℤ) * u ^ 3, by rw [hu]; ring⟩
      have hmul : (p : ℤ) ^ 2 ∣
          (-1 : ℤ) ^ (p + (j + 1)) * (Nat.choose p (j + 1) : ℤ) ^ 3 :=
        dvd_mul_of_dvd_right hsq _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmul _) _
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
      Finset.prod_range_zero, Nat.sub_zero, Nat.sub_self, add_zero]
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hs0 : (-1 : ℤ) ^ p = -1 := hodd.neg_one_pow
    have hsp : (-1 : ℤ) ^ (p + p) = 1 := by
      rw [show p + p = 2 * p by omega, pow_mul]; norm_num
    rw [hs0, hsp, one_mul, neg_one_mul]
    have hr1 : (∏ r ∈ Finset.range p, (x + (p : ℤ) + (r : ℤ) + 1)) =
        ∏ r ∈ Finset.range p, (x + (p : ℤ) + 1 + (r : ℤ)) :=
      Finset.prod_congr rfl fun r _ => by ring
    rw [hr1, prod_neg_range_eq p x]
    set A : ℤ := ∏ r ∈ Finset.range p, (x + (p : ℤ) + 1 + (r : ℤ))
    set B : ℤ := ∏ t ∈ Finset.range p, (x - 2 * (p : ℤ) + (t : ℤ))
    have h1 := (hmid.add_right (-B)).add_right A
    have heq : 0 + -B + A = A - B := by ring
    rwa [heq] at h1
  rw [hres0] at hmod
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set q : ℤ := x / (p : ℤ)
  set r : ℤ := x % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hp_pos)
  have hrlt : r < (p : ℤ) := Int.emod_lt_of_pos x hp_pos
  have hx_eq : x = q * (p : ℤ) + r := by
    have := Int.emod_add_mul_ediv x (p : ℤ)
    linarith
  by_cases hrz : r = 0
  · have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 1) (q + 2) (p - 1) (by omega)
      (by have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ p)
          rw [this, hx_eq, hrz]; ring)
    have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ)) (q - 2) 0 (by omega)
      (by rw [hx_eq, hrz]; simp; ring)
    have hdiff : (0 : ℤ) ≡ (-( (q + 2) * (p : ℤ) ) - -( (q - 2) * (p : ℤ) )) [ZMOD ((p : ℤ) ^ 2)] :=
      hmod.trans (hP.sub hM)
    have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) := by
      have hd := hdiff.dvd
      have heq : -((q + 2) * (p : ℤ)) - -((q - 2) * (p : ℤ)) - 0 = -(4 * (p : ℤ)) := by ring
      rw [heq] at hd
      exact dvd_neg.mp hd
    have hp4 : p ∣ 4 := by
      have h1 : (p : ℤ) ∣ 4 := by
        obtain ⟨u, hu⟩ := h4
        exact ⟨u, by
          have : (p : ℤ) * ((p : ℤ) * u) = (p : ℤ) * 4 := by linarith
          exact (mul_left_cancel₀ (ne_of_gt hp_pos) this).symm⟩
      exact_mod_cast h1
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hp4
    omega
  · set rn : ℕ := r.toNat
    have hrn_cast : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrn_pos : 1 ≤ rn := by omega
    have hrn_lt : rn < p := by omega
    have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 1) (q + 2) (p - 1 - rn) (by omega)
      (by have h1 : ((p - 1 - rn : ℕ) : ℤ) = (p : ℤ) - 1 - (rn : ℤ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          rw [h1, hrn_cast, hx_eq]; ring)
    have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ)) (q - 1) (p - rn) (by omega)
      (by have h1 : ((p - rn : ℕ) : ℤ) = (p : ℤ) - (rn : ℤ) :=
            Nat.cast_sub (by omega : rn ≤ p)
          rw [h1, hrn_cast, hx_eq]; ring)
    have hdiff : (0 : ℤ) ≡ (-( (q + 2) * (p : ℤ) ) - -( (q - 1) * (p : ℤ) )) [ZMOD ((p : ℤ) ^ 2)] :=
      hmod.trans (hP.sub hM)
    have h3 : (p : ℤ) ^ 2 ∣ 3 * (p : ℤ) := by
      have hd := hdiff.dvd
      have heq : -((q + 2) * (p : ℤ)) - -((q - 1) * (p : ℤ)) - 0 = -(3 * (p : ℤ)) := by ring
      rw [heq] at hd
      exact dvd_neg.mp hd
    have hp3 : p ∣ 3 := by
      have h1 : (p : ℤ) ∣ 3 := by
        obtain ⟨u, hu⟩ := h3
        exact ⟨u, by
          have : (p : ℤ) * ((p : ℤ) * u) = (p : ℤ) * 3 := by linarith
          exact (mul_left_cancel₀ (ne_of_gt hp_pos) this).symm⟩
      exact_mod_cast h1
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hp3
    omega

lemma racahSum_ne_zero_of_prime_add_one (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : p + 1 ≤ m) : racahSum (p + 1) m ≠ 0 := by
  intro hz
  have hres0 := residual_eq_zero_of_racahSum_eq_zero (p + 1) m hm hz
  set x : ℤ := (m : ℤ) + 1
  set Qp : ℤ := ∏ r ∈ Finset.range p, (x + (p : ℤ) + 2 + (r : ℤ))
  set Qm : ℤ := ∏ t ∈ Finset.range p, (x - 2 * (p : ℤ) - 1 + (t : ℤ))
  have hQp_dvd : (p : ℤ) ∣ Qp := prod_consecutive_dvd p hp (x + (p : ℤ) + 2)
  have hQm_dvd : (p : ℤ) ∣ Qm := prod_consecutive_dvd p hp (x - 2 * (p : ℤ) - 1)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hmod :
      (∑ j ∈ Finset.range (p + 2),
        (-1 : ℤ) ^ (p + 1 + j) * (Nat.choose (p + 1) j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - j), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1))) ≡
      4 * (Qp - Qm) [ZMOD ((p : ℤ) ^ 2)] := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit_p :
        (∑ j ∈ Finset.range p,
          (-1 : ℤ) ^ (p + 1 + j) * (Nat.choose (p + 1) j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p + 1 - j), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1))) =
        (∑ j ∈ Finset.range (p - 2),
          (-1 : ℤ) ^ (p + 1 + (j + 1 + 1)) * (Nat.choose (p + 1) (j + 1 + 1) : ℤ) ^ 3 *
            (∏ r ∈ Finset.range (j + 1 + 1), (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p + 1 - (j + 1 + 1)), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1))) +
        (-1 : ℤ) ^ (p + 1 + 1) * (Nat.choose (p + 1) 1 : ℤ) ^ 3 *
          (∏ r ∈ Finset.range 1, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - 1), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) +
        (-1 : ℤ) ^ (p + 1 + 0) * (Nat.choose (p + 1) 0 : ℤ) ^ 3 *
          (∏ r ∈ Finset.range 0, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - 0), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) := by
      have hp_eq : Finset.range p = Finset.range ((p - 2) + 1 + 1) := by congr 1; omega
      rw [hp_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    rw [hsplit_p]
    -- Middle sum: indices j + 2 for j ∈ range (p - 2), where 2 ≤ j + 2 ≤ p - 1
    have hmid_zero :
        (∑ j ∈ Finset.range (p - 2),
          (-1 : ℤ) ^ (p + 1 + (j + 1 + 1)) * (Nat.choose (p + 1) (j + 1 + 1) : ℤ) ^ 3 *
            (∏ r ∈ Finset.range (j + 1 + 1), (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (p + 1 - (j + 1 + 1)), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1))) ≡
        0 [ZMOD ((p : ℤ) ^ 2)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun j hj => ?_
      have hjlt : j < p - 2 := Finset.mem_range.mp hj
      have hd1 : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      have hd2 : p ∣ Nat.choose p (j + 2) := hp.dvd_choose_self (by omega) (by omega)
      have hd : p ∣ Nat.choose (p + 1) (j + 1 + 1) := by
        rw [show j + 1 + 1 = (j + 1) + 1 by omega, Nat.choose_succ_succ]
        exact dvd_add hd1 hd2
      have hzd : (p : ℤ) ∣ (Nat.choose (p + 1) (j + 1 + 1) : ℤ) := by exact_mod_cast hd
      have hsq : (p : ℤ) ^ 2 ∣ (Nat.choose (p + 1) (j + 1 + 1) : ℤ) ^ 3 := by
        obtain ⟨u, hu⟩ := hzd
        exact ⟨(p : ℤ) * u ^ 3, by rw [hu]; ring⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsq _) _) _
    have hlen : p = (p - 2) + 1 + 1 := by omega
    -- Rewrite the 4 surviving terms: j = 0, j = 1, j = p, j = p + 1
    have hsign_even : (-1 : ℤ) ^ (p + 1) = 1 := (Odd.add_one hodd).neg_one_pow
    have hsign_odd : (-1 : ℤ) ^ (p + 2) = -1 := by rw [pow_succ, hsign_even]; ring
    have ht0 :
        (-1 : ℤ) ^ (p + 1 + 0) * (Nat.choose (p + 1) 0 : ℤ) ^ 3 *
          (∏ r ∈ Finset.range 0, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - 0), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
        (x - 2 * (p : ℤ) - 2) * Qm := by
      simp only [add_zero, hsign_even, Nat.choose_zero_right, Nat.cast_one, one_pow,
        Finset.prod_range_zero, mul_one, one_mul, Nat.sub_zero]
      rw [Finset.prod_range_succ]
      have hqm : (∏ s ∈ Finset.range p, (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) = Qm := by
        have h1 : (∏ s ∈ Finset.range p, (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
            ∏ s ∈ Finset.range p, ((x - 1) - (p : ℤ) - (s : ℤ) - 1) :=
          Finset.prod_congr rfl fun s _ => by push_cast; ring
        rw [h1, prod_neg_range_eq p (x - 1)]
        exact Finset.prod_congr rfl fun t _ => by ring
      rw [hqm]; push_cast; ring
    have ht1 :
        (-1 : ℤ) ^ (p + 1 + 1) * (Nat.choose (p + 1) 1 : ℤ) ^ 3 *
          (∏ r ∈ Finset.range 1, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - 1), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
        -((p : ℤ) + 1) ^ 3 * (x + (p : ℤ) + 2) * Qm := by
      rw [show p + 1 + 1 = p + 2 by omega, hsign_odd, Nat.choose_one_right,
          Finset.prod_range_one, Nat.add_sub_cancel]
      have hqm : (∏ s ∈ Finset.range p, (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) = Qm := by
        have h1 : (∏ s ∈ Finset.range p, (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
            ∏ s ∈ Finset.range p, ((x - 1) - (p : ℤ) - (s : ℤ) - 1) :=
          Finset.prod_congr rfl fun s _ => by push_cast; ring
        rw [h1, prod_neg_range_eq p (x - 1)]
        exact Finset.prod_congr rfl fun t _ => by ring
      rw [hqm]; push_cast; ring
    have htp :
        (-1 : ℤ) ^ (p + 1 + p) * (Nat.choose (p + 1) p : ℤ) ^ 3 *
          (∏ r ∈ Finset.range p, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - p), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
        -((p : ℤ) + 1) ^ 3 * (x - (p : ℤ) - 2) * Qp := by
      have hs : (-1 : ℤ) ^ (p + 1 + p) = -1 := by
        rw [show p + 1 + p = 2 * p + 1 by omega, pow_succ, pow_mul]; norm_num
      have hch : Nat.choose (p + 1) p = p + 1 := by
        rw [← Nat.choose_symm (by omega : p ≤ p + 1), show p + 1 - p = 1 by omega,
            Nat.choose_one_right]
      have hsub : p + 1 - p = 1 := by omega
      rw [hs, hch, hsub, Finset.prod_range_one]
      have hqp : (∏ r ∈ Finset.range p, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) = Qp :=
        Finset.prod_congr rfl fun r _ => by push_cast; ring
      rw [hqp]; push_cast; ring
    have htp1 :
        (-1 : ℤ) ^ (p + 1 + (p + 1)) * (Nat.choose (p + 1) (p + 1) : ℤ) ^ 3 *
          (∏ r ∈ Finset.range (p + 1), (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (p + 1 - (p + 1)), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1)) =
        (x + 2 * (p : ℤ) + 2) * Qp := by
      have hs : (-1 : ℤ) ^ (p + 1 + (p + 1)) = 1 := by
        rw [show p + 1 + (p + 1) = 2 * (p + 1) by omega, pow_mul]; norm_num
      rw [hs, Nat.choose_self, Nat.sub_self, Finset.prod_range_zero, Nat.cast_one, one_pow,
          mul_one, one_mul, Finset.prod_range_succ]
      have hqp : (∏ r ∈ Finset.range p, (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) = Qp :=
        Finset.prod_congr rfl fun r _ => by push_cast; ring
      rw [hqp]; push_cast; ring
    have hpair_p :
        (x + 2 * (p : ℤ) + 2) * Qp + (-((p : ℤ) + 1) ^ 3 * (x - (p : ℤ) - 2) * Qp) ≡
        4 * Qp [ZMOD ((p : ℤ) ^ 2)] := by
      obtain ⟨u, hu⟩ := hQp_dvd
      rw [Int.modEq_iff_dvd]
      refine ⟨u * (3 * x - 9 + (3 * x - 9) * (p : ℤ) + (x - 5) * (p : ℤ) ^ 2 - (p : ℤ) ^ 3), ?_⟩
      rw [hu]; ring
    have hpair_m :
        (x - 2 * (p : ℤ) - 2) * Qm + (-((p : ℤ) + 1) ^ 3 * (x + (p : ℤ) + 2) * Qm) ≡
        -(4 * Qm) [ZMOD ((p : ℤ) ^ 2)] := by
      obtain ⟨v, hv⟩ := hQm_dvd
      rw [Int.modEq_iff_dvd]
      refine ⟨v * (3 * x + 9 + (3 * x + 9) * (p : ℤ) + (x + 5) * (p : ℤ) ^ 2 + (p : ℤ) ^ 3), ?_⟩
      rw [hv]; ring
    have hsum_top :
        ((x + 2 * (p : ℤ) + 2) * Qp + (-((p : ℤ) + 1) ^ 3 * (x - (p : ℤ) - 2) * Qp)) +
        ((x - 2 * (p : ℤ) - 2) * Qm + (-((p : ℤ) + 1) ^ 3 * (x + (p : ℤ) + 2) * Qm)) ≡
        4 * (Qp - Qm) [ZMOD ((p : ℤ) ^ 2)] := by
      have h := hpair_p.add hpair_m
      have heq : 4 * Qp + -(4 * Qm) = 4 * (Qp - Qm) := by ring
      rwa [heq] at h
    rw [ht0, ht1, htp, htp1]
    set S_mid : ℤ := ∑ j ∈ Finset.range (p - 2),
      (-1 : ℤ) ^ (p + 1 + (j + 1 + 1)) * (Nat.choose (p + 1) (j + 1 + 1) : ℤ) ^ 3 *
        (∏ r ∈ Finset.range (j + 1 + 1), (x + ((p + 1 : ℕ) : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (p + 1 - (j + 1 + 1)), (x - ((p + 1 : ℕ) : ℤ) - (s : ℤ) - 1))
    have h := hmid_zero.add hsum_top
    have hlhs :
        S_mid + -((p : ℤ) + 1) ^ 3 * (x + (p : ℤ) + 2) * Qm + (x - 2 * (p : ℤ) - 2) * Qm +
          -((p : ℤ) + 1) ^ 3 * (x - (p : ℤ) - 2) * Qp + (x + 2 * (p : ℤ) + 2) * Qp =
        S_mid +
          (((x + 2 * (p : ℤ) + 2) * Qp + -((p : ℤ) + 1) ^ 3 * (x - (p : ℤ) - 2) * Qp) +
           ((x - 2 * (p : ℤ) - 2) * Qm + -((p : ℤ) + 1) ^ 3 * (x + (p : ℤ) + 2) * Qm)) := by
      ring
    have hrhs : (0 : ℤ) + 4 * (Qp - Qm) = 4 * (Qp - Qm) := zero_add _
    rw [hlhs, ← hrhs]
    exact h
  rw [hres0] at hmod
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set q : ℤ := x / (p : ℤ)
  set r : ℤ := x % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hp_pos)
  have hrlt : r < (p : ℤ) := Int.emod_lt_of_pos x hp_pos
  have hx_eq : x = q * (p : ℤ) + r := by
    have := Int.emod_add_mul_ediv x (p : ℤ)
    linarith
  have h16_contra : ¬ ((p : ℤ) ^ 2 ∣ 16 * (p : ℤ)) := by
    intro h16
    have hp16 : p ∣ 16 := by
      have h1 : (p : ℤ) ∣ 16 := by
        obtain ⟨u, hu⟩ := h16
        exact ⟨u, by
          have : (p : ℤ) * ((p : ℤ) * u) = (p : ℤ) * 16 := by linarith
          exact (mul_left_cancel₀ (ne_of_gt hp_pos) this).symm⟩
      exact_mod_cast h1
    have hpow : p ∣ 2 ^ 4 := by simpa using hp16
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    omega
  by_cases hrz : r = 0
  · have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 2) (q + 2) (p - 2) (by omega)
      (by have : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := Nat.cast_sub (by omega : 2 ≤ p)
          rw [this, hx_eq, hrz]; ring)
    have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ) - 1) (q - 2) 1 (by omega)
      (by rw [hx_eq, hrz]; simp; ring)
    have hdiff : (0 : ℤ) ≡ 4 * (-((q + 2) * (p : ℤ)) - -((q - 2) * (p : ℤ))) [ZMOD ((p : ℤ) ^ 2)] :=
      hmod.trans ((Int.ModEq.refl 4).mul (hP.sub hM))
    apply h16_contra
    have hd := hdiff.dvd
    have heq : 4 * (-((q + 2) * (p : ℤ)) - -((q - 2) * (p : ℤ))) - 0 = -(16 * (p : ℤ)) := by ring
    rw [heq] at hd
    exact dvd_neg.mp hd
  · by_cases hr1 : r = 1
    · have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 2) (q + 2) (p - 3) (by omega)
        (by have : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := Nat.cast_sub hp3
            rw [this, hx_eq, hr1]; ring)
      have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ) - 1) (q - 2) 0 (by omega)
        (by rw [hx_eq, hr1]; simp; ring)
      have hdiff : (0 : ℤ) ≡ 4 * (-((q + 2) * (p : ℤ)) - -((q - 2) * (p : ℤ))) [ZMOD ((p : ℤ) ^ 2)] :=
        hmod.trans ((Int.ModEq.refl 4).mul (hP.sub hM))
      apply h16_contra
      have hd := hdiff.dvd
      have heq : 4 * (-((q + 2) * (p : ℤ)) - -((q - 2) * (p : ℤ))) - 0 = -(16 * (p : ℤ)) := by ring
      rw [heq] at hd
      exact dvd_neg.mp hd
    · by_cases hrp1 : r = (p : ℤ) - 1
      · have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 2) (q + 3) (p - 1) (by omega)
          (by have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ p)
              rw [this, hx_eq, hrp1]; ring)
        have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ) - 1) (q - 1) 2 (by omega)
          (by rw [hx_eq, hrp1]; push_cast; ring)
        have hdiff : (0 : ℤ) ≡ 4 * (-((q + 3) * (p : ℤ)) - -((q - 1) * (p : ℤ))) [ZMOD ((p : ℤ) ^ 2)] :=
          hmod.trans ((Int.ModEq.refl 4).mul (hP.sub hM))
        apply h16_contra
        have hd := hdiff.dvd
        have heq : 4 * (-((q + 3) * (p : ℤ)) - -((q - 1) * (p : ℤ))) - 0 = -(16 * (p : ℤ)) := by ring
        rw [heq] at hd
        exact dvd_neg.mp hd
      · -- 2 ≤ r ≤ p - 2, and p is odd prime, so p ≥ 5!
        have hp4 : p ≠ 4 := by
          rintro rfl
          have : ¬ Nat.Prime 4 := by decide
          exact this hp
        have hp5 : 5 ≤ p := by omega
        set rn : ℕ := r.toNat
        have hrn_cast : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
        have hrn_ge : 2 ≤ rn := by omega
        have hrn_le : rn ≤ p - 2 := by omega
        have hP := prod_consecutive_modEq_sq p hp (x + (p : ℤ) + 2) (q + 2) (p - 2 - rn) (by omega)
          (by have h1 : ((p - 2 - rn : ℕ) : ℤ) = (p : ℤ) - 2 - (rn : ℤ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
              rw [h1, hrn_cast, hx_eq]; ring)
        have hM := prod_consecutive_modEq_sq p hp (x - 2 * (p : ℤ) - 1) (q - 1) (p + 1 - rn) (by omega)
          (by have h1 : ((p + 1 - rn : ℕ) : ℤ) = (p : ℤ) + 1 - (rn : ℤ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [h1, hrn_cast, hx_eq]; ring)
        have hdiff : (0 : ℤ) ≡ 4 * (-((q + 2) * (p : ℤ)) - -((q - 1) * (p : ℤ))) [ZMOD ((p : ℤ) ^ 2)] :=
          hmod.trans ((Int.ModEq.refl 4).mul (hP.sub hM))
        have h12 : (p : ℤ) ^ 2 ∣ 12 * (p : ℤ) := by
          have hd := hdiff.dvd
          have heq : 4 * (-((q + 2) * (p : ℤ)) - -((q - 1) * (p : ℤ))) - 0 = -(12 * (p : ℤ)) := by ring
          rw [heq] at hd
          exact dvd_neg.mp hd
        have hp12 : p ∣ 12 := by
          have h1 : (p : ℤ) ∣ 12 := by
            obtain ⟨u, hu⟩ := h12
            exact ⟨u, by
              have : (p : ℤ) * ((p : ℤ) * u) = (p : ℤ) * 12 := by linarith
              exact (mul_left_cancel₀ (ne_of_gt hp_pos) this).symm⟩
          exact_mod_cast h1
        have h3 : p ∣ 3 := by
          have hcop : Nat.Coprime p 4 := by
            change Nat.Coprime p (2 ^ 2)
            refine Nat.Coprime.pow_right 2 ?_
            exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
              intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega)
          exact hcop.dvd_of_dvd_mul_left (show p ∣ 4 * 3 by simpa using hp12)
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3
        omega

/-! ### Part 6: Exact closed-form Pochhammer expansion and unconditional upper bounds -/

lemma alt_sum_sign_of_strict_mono (f : ℕ → ℤ) :
    ∀ d : ℕ, (∀ r ≤ d, 0 < f r) → (∀ r < d, f r < f (r + 1)) →
      0 < (-1 : ℤ) ^ d * (∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * f r)
  | 0, hpos, _ => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, zero_add]
    exact hpos 0 (le_refl 0)
  | 1, _, hmono => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    have h := hmono 0 (by omega)
    linarith
  | d + 2, hpos, hmono => by
    have ih := alt_sum_sign_of_strict_mono f d
      (fun r hr => hpos r (by omega)) (fun r hr => hmono r (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hp2 : (-1 : ℤ) ^ (d + 2) = (-1 : ℤ) ^ d := by rw [pow_add]; ring
    have hp1 : (-1 : ℤ) ^ (d + 1) = -((-1 : ℤ) ^ d) := by rw [pow_succ]; ring
    have hsq : (-1 : ℤ) ^ d * (-1 : ℤ) ^ d = 1 := by
      rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
    have hlt := hmono (d + 1) (by omega)
    have hexp :
        (-1 : ℤ) ^ (d + 2) *
          ((∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * f r) +
            (-1 : ℤ) ^ (d + 1) * f (d + 1) + (-1 : ℤ) ^ (d + 2) * f (d + 2)) =
        (-1 : ℤ) ^ d * (∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * f r) +
          (f (d + 2) - f (d + 1)) := by
      rw [hp2, hp1]
      linear_combination (f (d + 2) - f (d + 1)) * hsq
    rw [hexp]
    linarith

lemma residual_recurrence (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    (((m : ℤ) + 1) - (k : ℤ)) ^ 2 * (((m : ℤ) + 1) + (k : ℤ) + 1) *
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1))) -
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((m : ℤ) + 1)) *
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) +
    (((m : ℤ) + 1) + (k : ℤ)) ^ 2 * (((m : ℤ) + 1) - (k : ℤ) - 1) *
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, ((m : ℤ) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), ((m : ℤ) - (k : ℤ) - (s : ℤ) - 1))) = 0 := by
  have hrec := racahSum_recurrence k m hk (by omega)
  have h0 := descFactorial_mul_racahSum_eq k m hm
  have hp := descFactorial_mul_racahSum_eq k (m + 1) (by omega)
  have hch_pos : (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hrat_p :
      (((m : ℤ) + 1) - (k : ℤ)) * (Nat.choose (k + (m + 1) + 1) (2 * k + 1) : ℤ) =
        (((m : ℤ) + 1) + (k : ℤ) + 1) * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
    have hnat := Nat.choose_mul_succ_eq (k + m + 1) (2 * k + 1)
    have hsub : k + m + 1 + 1 - (2 * k + 1) = m + 1 - k := by omega
    have hidx : k + m + 1 + 1 = k + (m + 1) + 1 := by omega
    rw [hsub, hidx] at hnat
    have hcast : ((Nat.choose (k + m + 1) (2 * k + 1) * (k + (m + 1) + 1) : ℕ) : ℤ) =
        ((Nat.choose (k + (m + 1) + 1) (2 * k + 1) * (m + 1 - k) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : k ≤ m + 1)] at hcast
    linarith
  have hs_sq : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1) = 1 := by
    rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hs_adj : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  have hpm_cast : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
  rw [hpm_cast] at hp
  have hp' : (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k (m + 1)) =
      (Nat.choose (k + (m + 1) + 1) (2 * k + 1) : ℤ) *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (((m : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1))) := by
    calc
      (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k (m + 1))
        = (-1 : ℤ) ^ (m + 1) * ((-1 : ℤ) ^ (m + 1) * (Nat.choose (k + (m + 1) + 1) (2 * k + 1) : ℤ) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
              (∏ r ∈ Finset.range j, (((m : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
              (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1)))) := by
          rw [hp]
      _ = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) *
            ((Nat.choose (k + (m + 1) + 1) (2 * k + 1) : ℤ) *
              (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
                (∏ r ∈ Finset.range j, (((m : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
                (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1)))) := by
          ring
      _ = _ := by rw [hs_sq, one_mul]
  have h0' : (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k m) =
      -(Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
          (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) := by
    calc
      (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k m)
        = (-1 : ℤ) ^ (m + 1) * ((-1 : ℤ) ^ m * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
              (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
              (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)))) := by
          rw [h0]
      _ = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ m) *
            ((Nat.choose (k + m + 1) (2 * k + 1) : ℤ) *
              (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
                (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
                (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1)))) := by
          ring
      _ = _ := by rw [hs_adj]; ring
  apply mul_left_cancel₀ hch_pos
  rw [mul_zero]
  by_cases hmk : m = k
  · subst m
    rw [racahSum_sub_one k hk, mul_zero, add_zero] at hrec
    linear_combination
      (-1 : ℤ) ^ (k + 1) * (Nat.descFactorial (3 * k + 1) k : ℤ) * hrec
      - (((k : ℤ) + 1) - (k : ℤ)) ^ 3 * hp'
      - (2 * ((k : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 1)) * h0'
      + (((k : ℤ) + 1) - (k : ℤ)) ^ 2 *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, (((k : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), (((k : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1))) *
          (-hrat_p)
  · have hge : k + 1 ≤ m := by omega
    have hm1 := descFactorial_mul_racahSum_eq k (m - 1) (by omega)
    have hmm_cast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by
      have : (m - 1 : ℕ) + 1 = m := by omega
      exact_mod_cast this
    have hkm_idx : k + (m - 1) + 1 = k + m := by omega
    rw [hmm_cast, hkm_idx] at hm1
    have hrat_m :
        (((m : ℤ) + 1) + (k : ℤ)) * (Nat.choose (k + m) (2 * k + 1) : ℤ) =
          (((m : ℤ) + 1) - (k : ℤ) - 1) * (Nat.choose (k + m + 1) (2 * k + 1) : ℤ) := by
      have hnat := Nat.choose_mul_succ_eq (k + m) (2 * k + 1)
      have hsub : k + m + 1 - (2 * k + 1) = m - k := by omega
      rw [hsub] at hnat
      have hcast : ((Nat.choose (k + m) (2 * k + 1) * (k + m + 1) : ℕ) : ℤ) =
          ((Nat.choose (k + m + 1) (2 * k + 1) * (m - k) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : k ≤ m)] at hcast
      linarith
    have hs_m1 : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m - 1) = 1 := by
      rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega, pow_mul]; norm_num
    have hm1' : (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k (m - 1)) =
        (Nat.choose (k + m) (2 * k + 1) : ℤ) *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, ((m : ℤ) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), ((m : ℤ) - (k : ℤ) - (s : ℤ) - 1))) := by
      calc
        (-1 : ℤ) ^ (m + 1) * ((Nat.descFactorial (3 * k + 1) k : ℤ) * racahSum k (m - 1))
          = (-1 : ℤ) ^ (m + 1) * ((-1 : ℤ) ^ (m - 1) * (Nat.choose (k + m) (2 * k + 1) : ℤ) *
              (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
                (∏ r ∈ Finset.range j, ((m : ℤ) + (k : ℤ) + (r : ℤ) + 1)) *
                (∏ s ∈ Finset.range (k - j), ((m : ℤ) - (k : ℤ) - (s : ℤ) - 1)))) := by
            rw [hm1]
        _ = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m - 1)) *
              ((Nat.choose (k + m) (2 * k + 1) : ℤ) *
                (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
                  (∏ r ∈ Finset.range j, ((m : ℤ) + (k : ℤ) + (r : ℤ) + 1)) *
                  (∏ s ∈ Finset.range (k - j), ((m : ℤ) - (k : ℤ) - (s : ℤ) - 1)))) := by
            ring
        _ = _ := by rw [hs_m1, one_mul]
    linear_combination
      (-1 : ℤ) ^ (m + 1) * (Nat.descFactorial (3 * k + 1) k : ℤ) * hrec
      - (((m : ℤ) + 1) - (k : ℤ)) ^ 3 * hp'
      - (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((m : ℤ) + 1)) * h0'
      - (((m : ℤ) + 1) + (k : ℤ)) ^ 3 * hm1'
      + (((m : ℤ) + 1) - (k : ℤ)) ^ 2 *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, (((m : ℤ) + 2) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 2) - (k : ℤ) - (s : ℤ) - 1))) *
          (-hrat_p)
      + (((m : ℤ) + 1) + (k : ℤ)) ^ 2 *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
            (∏ r ∈ Finset.range j, ((m : ℤ) + (k : ℤ) + (r : ℤ) + 1)) *
            (∏ s ∈ Finset.range (k - j), ((m : ℤ) - (k : ℤ) - (s : ℤ) - 1))) *
          (-hrat_m)

lemma basis_shift_add_one (k r : ℕ) (x : ℤ) :
    (x + (k : ℤ) + 1) *
      (∏ i ∈ Finset.range (r + 1), ((x + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
    (x - (k : ℤ)) * (x + (k : ℤ) + (r : ℤ) + 1) * (x + (k : ℤ) + (r : ℤ) + 2) *
      (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) := by
  have hsplit :
      (∏ i ∈ Finset.range (r + 1), ((x + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
      (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - (i : ℤ))) *
      (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + 2 + (i : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hsplit0 :
      (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
      (∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ))) *
      (∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hminus :
      (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - (i : ℤ))) =
      (x - (k : ℤ)) * (∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ))) := by
    rw [Finset.prod_range_succ']
    have hcongr : (∏ i ∈ Finset.range r, (x - (k : ℤ) - ((i + 1 : ℕ) : ℤ))) =
        ∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ)) := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [hcongr]
    simp only [Nat.cast_zero, sub_zero]
    ring
  have hplus :
      (x + (k : ℤ) + 1) * (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + 2 + (i : ℤ))) =
      (x + (k : ℤ) + (r : ℤ) + 1) * (x + (k : ℤ) + (r : ℤ) + 2) *
        (∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ))) := by
    have hshift :
        (∏ i ∈ Finset.range (r + 2), (x + (k : ℤ) + 1 + (i : ℤ))) =
        (x + (k : ℤ) + 1) * (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + 2 + (i : ℤ))) := by
      rw [Finset.prod_range_succ']
      have hcongr : (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + 1 + ((i + 1 : ℕ) : ℤ))) =
          ∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + 2 + (i : ℤ)) := by
        refine Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hcongr]
      simp only [Nat.cast_zero, add_zero]
      ring
    rw [← hshift, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    ring
  rw [hsplit, hsplit0, hminus]
  linear_combination (x - (k : ℤ)) * (∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ))) * hplus

lemma basis_shift_sub_one (k r : ℕ) (x : ℤ) :
    (x - (k : ℤ) - 1) *
      (∏ i ∈ Finset.range (r + 1), ((x - 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
    (x + (k : ℤ)) * (x - (k : ℤ) - (r : ℤ) - 1) * (x - (k : ℤ) - (r : ℤ) - 2) *
      (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) := by
  have hsplit :
      (∏ i ∈ Finset.range (r + 1), ((x - 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
      (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - 2 - (i : ℤ))) *
      (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + (i : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hsplit0 :
      (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
      (∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ))) *
      (∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hplus :
      (∏ i ∈ Finset.range (r + 1), (x + (k : ℤ) + (i : ℤ))) =
      (x + (k : ℤ)) * (∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ))) := by
    rw [Finset.prod_range_succ']
    have hcongr : (∏ i ∈ Finset.range r, (x + (k : ℤ) + ((i + 1 : ℕ) : ℤ))) =
        ∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ)) := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [hcongr]
    simp only [Nat.cast_zero, add_zero]
    ring
  have hminus :
      (x - (k : ℤ) - 1) * (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - 2 - (i : ℤ))) =
      (x - (k : ℤ) - (r : ℤ) - 1) * (x - (k : ℤ) - (r : ℤ) - 2) *
        (∏ i ∈ Finset.range r, (x - (k : ℤ) - 1 - (i : ℤ))) := by
    have hshift :
        (∏ i ∈ Finset.range (r + 2), (x - (k : ℤ) - 1 - (i : ℤ))) =
        (x - (k : ℤ) - 1) * (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - 2 - (i : ℤ))) := by
      rw [Finset.prod_range_succ']
      have hcongr : (∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - 1 - ((i + 1 : ℕ) : ℤ))) =
          ∏ i ∈ Finset.range (r + 1), (x - (k : ℤ) - 2 - (i : ℤ)) := by
        refine Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hcongr]
      simp only [Nat.cast_zero, sub_zero]
      ring
    rw [← hshift, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    ring
  rw [hsplit, hsplit0, hplus]
  linear_combination (x + (k : ℤ)) * (∏ i ∈ Finset.range r, (x + (k : ℤ) + 1 + (i : ℤ))) * hminus

lemma basis_recurrence_succ (k r : ℕ) (x : ℤ) :
    (x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) *
      (∏ i ∈ Finset.range (r + 1), ((x + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) -
    (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) *
      (∏ i ∈ Finset.range (r + 1), (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) +
    (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) *
      (∏ i ∈ Finset.range (r + 1), ((x - 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
    x * (((k : ℤ) - 2 * ((r : ℤ) + 1)) * ((k : ℤ) - 2 * ((r : ℤ) + 1) - 1) *
        (∏ i ∈ Finset.range (r + 1), (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) +
      2 * ((r : ℤ) + 1) ^ 3 * (2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1) *
        (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2))) := by
  have hp := basis_shift_add_one k r x
  have hm := basis_shift_sub_one k r x
  have hcur :
      (∏ i ∈ Finset.range (r + 1), (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) =
      (x ^ 2 - ((k : ℤ) + (r : ℤ) + 1) ^ 2) *
        (∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) := by
    rw [Finset.prod_range_succ]; ring
  rw [hcur]
  linear_combination (x - (k : ℤ)) ^ 2 * hp + (x + (k : ℤ)) ^ 2 * hm

lemma scaled_residual_eq_basis_sum (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    (((k / 2).factorial : ℤ) ^ 3 * (2 : ℤ) ^ (k / 2) *
      (∏ i ∈ Finset.range (k / 2), (2 * (k : ℤ) + 2 * (i : ℤ) + 3))) *
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (((m : ℤ) + 1) + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ s ∈ Finset.range (k - j), (((m : ℤ) + 1) - (k : ℤ) - (s : ℤ) - 1))) =
    ∑ r ∈ Finset.range (k / 2 + 1),
      (-1 : ℤ) ^ r *
        ((Nat.descFactorial (3 * k + 1) k : ℤ) * (k.descFactorial (2 * r) : ℤ) *
          (((k / 2).descFactorial (k / 2 - r) : ℤ) ^ 3) * (2 : ℤ) ^ (k / 2 - r) *
          (∏ i ∈ Finset.range (k / 2 - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3))) *
        (∏ i ∈ Finset.range r, (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)) := by
  set d : ℕ := k / 2
  let D : ℤ := ((d.factorial : ℤ) ^ 3 * (2 : ℤ) ^ d *
    (∏ i ∈ Finset.range d, (2 * (k : ℤ) + 2 * (i : ℤ) + 3)))
  let a : ℕ → ℤ := fun r =>
    (Nat.descFactorial (3 * k + 1) k : ℤ) * (k.descFactorial (2 * r) : ℤ) *
      ((d.descFactorial (d - r) : ℤ) ^ 3) * (2 : ℤ) ^ (d - r) *
      (∏ i ∈ Finset.range (d - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3))
  let B : ℕ → ℤ → ℤ := fun r x =>
    ∏ i ∈ Finset.range r, (x ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)
  let F : ℤ → ℤ := fun x =>
    ∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * a r * B r x
  let R : ℤ → ℤ := fun x =>
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
      (∏ r ∈ Finset.range j, (x + (k : ℤ) + (r : ℤ) + 1)) *
      (∏ s ∈ Finset.range (k - j), (x - (k : ℤ) - (s : ℤ) - 1))
  change D * R ((m : ℤ) + 1) = F ((m : ℤ) + 1)
  have ha0 : a 0 = D * (Nat.descFactorial (3 * k + 1) k : ℤ) := by
    simp only [a, D, mul_zero, Nat.descFactorial_zero, Nat.sub_zero, Nat.descFactorial_self,
      Nat.cast_one, Nat.cast_zero, zero_add]
    ring
  have ha_rec : ∀ r < d,
      2 * ((r : ℤ) + 1) ^ 3 * (2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1) * a (r + 1) =
        ((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) * a r := by
    intro r hr
    have h2r : 2 * r + 2 ≤ k := by omega
    have hk_df : (k.descFactorial (2 * (r + 1)) : ℤ) =
        (k.descFactorial (2 * r) : ℤ) * ((k : ℤ) - 2 * (r : ℤ)) *
          ((k : ℤ) - 2 * (r : ℤ) - 1) := by
      have h1 : k.descFactorial (2 * (r + 1)) =
          k.descFactorial (2 * r) * (k - 2 * r) * (k - 2 * r - 1) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
            Nat.descFactorial_succ]
        have : k - (2 * r + 1) = k - 2 * r - 1 := by omega
        rw [this]; ring
      have hcast : ((k.descFactorial (2 * (r + 1)) : ℕ) : ℤ) =
          ((k.descFactorial (2 * r) * (k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℤ) := by
        exact_mod_cast h1
      push_cast [Nat.cast_sub (by omega : 2 * r ≤ k), Nat.cast_sub (by omega : 1 ≤ k - 2 * r)]
        at hcast
      linarith
    have hd_sub : d - r = (d - (r + 1)) + 1 := by omega
    have hd_df : (d.descFactorial (d - r) : ℤ) =
        ((r : ℤ) + 1) * (d.descFactorial (d - (r + 1)) : ℤ) := by
      have h1 : d.descFactorial (d - r) = (r + 1) * d.descFactorial (d - (r + 1)) := by
        rw [hd_sub, Nat.descFactorial_succ]
        have : d - (d - (r + 1)) = r + 1 := by omega
        rw [this]
      exact_mod_cast h1
    have hpow : (2 : ℤ) ^ (d - r) = 2 * (2 : ℤ) ^ (d - (r + 1)) := by
      rw [hd_sub, pow_succ]; ring
    have hprod :
        (∏ i ∈ Finset.range (d - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3)) =
        (2 * (k : ℤ) + 2 * (r : ℤ) + 3) *
          (∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * (((r + 1 : ℕ) : ℤ) + (i : ℤ)) + 3)) := by
      rw [hd_sub, Finset.prod_range_succ']
      have hcongr :
          (∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * ((r : ℤ) + ((i + 1 : ℕ) : ℤ)) + 3)) =
          ∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * (((r + 1 : ℕ) : ℤ) + (i : ℤ)) + 3) := by
        refine Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hcongr]
      simp only [Nat.cast_zero, add_zero]
      ring
    simp only [a]
    rw [hk_df, hd_df, hpow, hprod]
    ring
  have hLF : ∀ x : ℤ,
      (x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) * F (x + 1) -
      (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) * F x +
      (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) * F (x - 1) = 0 := by
    intro x
    have hlin :
        (x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) * F (x + 1) -
        (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) * F x +
        (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) * F (x - 1) =
        ∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * a r *
          ((x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) * B r (x + 1) -
           (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) * B r x +
           (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) * B r (x - 1)) := by
      simp only [F, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hlin, Finset.sum_range_succ']
    let u : ℕ → ℤ := fun r =>
      (-1 : ℤ) ^ r * a r * ((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) * B r x
    have hterm0 :
        (-1 : ℤ) ^ 0 * a 0 *
          ((x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) * B 0 (x + 1) -
           (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) * B 0 x +
           (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) * B 0 (x - 1)) =
        x * u 0 := by
      simp only [u, B, Finset.prod_range_zero, pow_zero, Nat.cast_zero]
      ring
    have hrest :
        (∑ r ∈ Finset.range d, (-1 : ℤ) ^ (r + 1) * a (r + 1) *
          ((x - (k : ℤ)) ^ 2 * (x + (k : ℤ) + 1) * B (r + 1) (x + 1) -
           (2 * x ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * x) * B (r + 1) x +
           (x + (k : ℤ)) ^ 2 * (x - (k : ℤ) - 1) * B (r + 1) (x - 1))) =
        x * (∑ r ∈ Finset.range d, (u (r + 1) - u r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r < d := Finset.mem_range.mp hr
      have hbr := basis_recurrence_succ k r x
      have har := ha_rec r hrlt
      have hp1 : (-1 : ℤ) ^ (r + 1) = -((-1 : ℤ) ^ r) := by rw [pow_succ]; ring
      dsimp only [B, u] at hbr ⊢
      rw [hbr]
      push_cast
      linear_combination x * (-1 : ℤ) ^ (r + 1) * B r x * har +
        x * a r * ((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) * B r x *
          (by linarith [hp1] : (-1 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r = 0)
    rw [hterm0, hrest, Finset.sum_range_sub u d]
    have hud : u d = 0 := by
      dsimp only [u]
      have hkd : k - 2 * d = 0 ∨ k - 2 * d = 1 := by omega
      rcases hkd with h0 | h1
      · have : (k : ℤ) - 2 * (d : ℤ) = 0 := by omega
        rw [this]; ring
      · have : (k : ℤ) - 2 * (d : ℤ) - 1 = 0 := by omega
        rw [this]; ring
    rw [hud]; ring
  have hind : ∀ n : ℕ, D * R (((k + n : ℕ) : ℤ) + 1) = F (((k + n : ℕ) : ℤ) + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n'
      · -- n = 0: x = k + 1
        simp only [Nat.add_zero]
        have hRk : R ((k : ℤ) + 1) = (Nat.descFactorial (3 * k + 1) k : ℤ) := residual_at_diag k
        have hFk : F ((k : ℤ) + 1) = a 0 := by
          simp only [F]
          rw [Finset.sum_range_succ']
          have hz :
              (∑ r ∈ Finset.range d, (-1 : ℤ) ^ (r + 1) * a (r + 1) * B (r + 1) ((k : ℤ) + 1)) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hB0 : B (r + 1) ((k : ℤ) + 1) = 0 := by
              dsimp only [B]
              rw [Finset.prod_range_succ']
              simp only [Nat.cast_zero, add_zero, sub_self, mul_zero]
            rw [hB0, mul_zero]
          rw [hz, zero_add]
          simp only [B, Finset.prod_range_zero, pow_zero, one_mul, mul_one]
        rw [hRk, hFk, ha0]
      · -- n = 1: x = k + 2, from recurrence at m = k (where (x - k - 1) = 0!)
        have hRrec := residual_recurrence k k hk (le_refl k)
        have hFrec := hLF ((k : ℤ) + 1)
        have h0eq : D * R ((k : ℤ) + 1) = F ((k : ℤ) + 1) := by
          simpa using ih 0 (by omega)
        have hlead : ((((k : ℤ) + 1) - (k : ℤ)) ^ 2 * (((k : ℤ) + 1) + (k : ℤ) + 1)) ≠ 0 := by
          have : (0 : ℤ) < 2 * (k : ℤ) + 2 := by omega
          nlinarith
        have hshift : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by push_cast; ring
        have hshift2 : ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 := by ring
        rw [hshift]
        rw [hshift2] at hFrec
        apply mul_left_cancel₀ hlead
        have hRrec' :
            (((k : ℤ) + 1) - (k : ℤ)) ^ 2 * (((k : ℤ) + 1) + (k : ℤ) + 1) * R ((k : ℤ) + 2) -
            (2 * ((k : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 1)) * R ((k : ℤ) + 1) = 0 := by
          dsimp only [R]
          linear_combination hRrec
        have hFrec' :
            (((k : ℤ) + 1) - (k : ℤ)) ^ 2 * (((k : ℤ) + 1) + (k : ℤ) + 1) * F ((k : ℤ) + 2) -
            (2 * ((k : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 1)) * F ((k : ℤ) + 1) = 0 := by
          linear_combination hFrec
        linear_combination D * hRrec' - hFrec' +
          (2 * ((k : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 1)) * h0eq
      · -- n = n' + 2: x = k + n' + 3, from recurrence at m = k + n' + 1
        set m' : ℕ := k + n' + 1
        have hRrec := residual_recurrence k m' hk (by omega)
        have hFrec := hLF ((m' : ℤ) + 1)
        have hih1 : D * R ((m' : ℤ) + 1) = F ((m' : ℤ) + 1) := by
          simpa [m', Nat.add_assoc] using ih (n' + 1) (by omega)
        have hih0 : D * R (m' : ℤ) = F (m' : ℤ) := by
          have := ih n' (by omega)
          have hcast : (((k + n' : ℕ) : ℤ) + 1) = (m' : ℤ) := by
            simp only [m']; push_cast; ring
          rwa [hcast] at this
        have hlead : ((((m' : ℤ) + 1) - (k : ℤ)) ^ 2 * (((m' : ℤ) + 1) + (k : ℤ) + 1)) ≠ 0 := by
          have h1 : (0 : ℤ) < ((m' : ℤ) + 1) - (k : ℤ) := by simp only [m']; push_cast; omega
          have h2 : (0 : ℤ) < ((m' : ℤ) + 1) + (k : ℤ) + 1 := by simp only [m']; push_cast; omega
          positivity
        have htarget : (((k + (n' + 2) : ℕ) : ℤ) + 1) = (m' : ℤ) + 2 := by
          simp only [m']; push_cast; ring
        have hp1 : ((m' : ℤ) + 1) + 1 = (m' : ℤ) + 2 := by ring
        have hm1 : ((m' : ℤ) + 1) - 1 = (m' : ℤ) := by ring
        rw [hp1, hm1] at hFrec
        rw [htarget]
        apply mul_left_cancel₀ hlead
        have hRrec' :
            (((m' : ℤ) + 1) - (k : ℤ)) ^ 2 * (((m' : ℤ) + 1) + (k : ℤ) + 1) * R ((m' : ℤ) + 2) -
            (2 * ((m' : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((m' : ℤ) + 1)) * R ((m' : ℤ) + 1) +
            (((m' : ℤ) + 1) + (k : ℤ)) ^ 2 * (((m' : ℤ) + 1) - (k : ℤ) - 1) * R (m' : ℤ) = 0 := hRrec
        linear_combination D * hRrec' - hFrec +
          (2 * ((m' : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * ((k : ℤ) + 1) * ((m' : ℤ) + 1)) * hih1 -
          (((m' : ℤ) + 1) + (k : ℤ)) ^ 2 * (((m' : ℤ) + 1) - (k : ℤ) - 1) * hih0
  have hkm : k + (m - k) = m := by omega
  simpa [hkm] using hind (m - k)

lemma racahSum_ne_zero_of_basis_growth (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hx_lo : k + 1 + k / 2 ≤ m + 1)
    (hstep : ∀ r < k / 2,
      2 * ((r : ℤ) + 1) ^ 3 * (2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1) <
        ((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) *
          (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (r : ℤ)) ^ 2)) :
    racahSum k m ≠ 0 := by
  intro hz
  have hR0 := residual_eq_zero_of_racahSum_eq_zero k m hm hz
  have hexp := scaled_residual_eq_basis_sum k m hk hm
  rw [hR0, mul_zero] at hexp
  set d : ℕ := k / 2
  let a : ℕ → ℤ := fun r =>
    (Nat.descFactorial (3 * k + 1) k : ℤ) * (k.descFactorial (2 * r) : ℤ) *
      ((d.descFactorial (d - r) : ℤ) ^ 3) * (2 : ℤ) ^ (d - r) *
      (∏ i ∈ Finset.range (d - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3))
  let B : ℕ → ℤ := fun r =>
    ∏ i ∈ Finset.range r, (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (i : ℤ)) ^ 2)
  let T : ℕ → ℤ := fun r => a r * B r
  have hsum0 : (∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * T r) = 0 := by
    have hcongr :
        (∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * T r) =
        ∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * a r * B r := by
      refine Finset.sum_congr rfl fun r _ => by dsimp only [T]; ring
    rw [hcongr, ← hexp]
  have ha_pos : ∀ r ≤ d, 0 < a r := by
    intro r hr
    dsimp only [a]
    have h1 : 0 < (Nat.descFactorial (3 * k + 1) k : ℤ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have h2 : 0 < (k.descFactorial (2 * r) : ℤ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have h3 : 0 < ((d.descFactorial (d - r) : ℤ) ^ 3) := by
      have : 0 < (d.descFactorial (d - r) : ℤ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      positivity
    have h4 : (0 : ℤ) < (2 : ℤ) ^ (d - r) := by positivity
    have h5 : 0 < ∏ i ∈ Finset.range (d - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3) := by
      refine Finset.prod_pos fun i _ => by omega
    positivity
  have hB_pos : ∀ r ≤ d, 0 < B r := by
    intro r hr
    dsimp only [B]
    refine Finset.prod_pos fun i hi => ?_
    have hilt : i < r := Finset.mem_range.mp hi
    have hlt : (k : ℤ) + 1 + (i : ℤ) < (m : ℤ) + 1 := by omega
    have hnonneg : (0 : ℤ) ≤ (k : ℤ) + 1 + (i : ℤ) := by omega
    nlinarith
  have hT_pos : ∀ r ≤ d, 0 < T r := fun r hr => mul_pos (ha_pos r hr) (hB_pos r hr)
  have hT_mono : ∀ r < d, T r < T (r + 1) := by
    intro r hr
    have ha_rec :
        2 * ((r : ℤ) + 1) ^ 3 * (2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1) * a (r + 1) =
          ((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) * a r := by
      have hk_df : (k.descFactorial (2 * (r + 1)) : ℤ) =
          (k.descFactorial (2 * r) : ℤ) * ((k : ℤ) - 2 * (r : ℤ)) *
            ((k : ℤ) - 2 * (r : ℤ) - 1) := by
        have h1 : k.descFactorial (2 * (r + 1)) =
            k.descFactorial (2 * r) * (k - 2 * r) * (k - 2 * r - 1) := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
              Nat.descFactorial_succ]
          have : k - (2 * r + 1) = k - 2 * r - 1 := by omega
          rw [this]; ring
        have hcast : ((k.descFactorial (2 * (r + 1)) : ℕ) : ℤ) =
            ((k.descFactorial (2 * r) * (k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℤ) := by
          exact_mod_cast h1
        push_cast [Nat.cast_sub (by omega : 2 * r ≤ k), Nat.cast_sub (by omega : 1 ≤ k - 2 * r)]
          at hcast
        linarith
      have hd_sub : d - r = (d - (r + 1)) + 1 := by omega
      have hd_df : (d.descFactorial (d - r) : ℤ) =
          ((r : ℤ) + 1) * (d.descFactorial (d - (r + 1)) : ℤ) := by
        have h1 : d.descFactorial (d - r) = (r + 1) * d.descFactorial (d - (r + 1)) := by
          rw [hd_sub, Nat.descFactorial_succ]
          have : d - (d - (r + 1)) = r + 1 := by omega
          rw [this]
        exact_mod_cast h1
      have hpow : (2 : ℤ) ^ (d - r) = 2 * (2 : ℤ) ^ (d - (r + 1)) := by
        rw [hd_sub, pow_succ]; ring
      have hprod :
          (∏ i ∈ Finset.range (d - r), (2 * (k : ℤ) + 2 * ((r : ℤ) + (i : ℤ)) + 3)) =
          (2 * (k : ℤ) + 2 * (r : ℤ) + 3) *
            (∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * (((r + 1 : ℕ) : ℤ) + (i : ℤ)) + 3)) := by
        rw [hd_sub, Finset.prod_range_succ']
        have hcongr :
            (∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * ((r : ℤ) + ((i + 1 : ℕ) : ℤ)) + 3)) =
            ∏ i ∈ Finset.range (d - (r + 1)), (2 * (k : ℤ) + 2 * (((r + 1 : ℕ) : ℤ) + (i : ℤ)) + 3) := by
          refine Finset.prod_congr rfl fun i _ => by push_cast; ring
        rw [hcongr]
        simp only [Nat.cast_zero, add_zero]
        ring
      simp only [a]
      rw [hk_df, hd_df, hpow, hprod]
      ring
    have hB_succ : B (r + 1) = B r * (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (r : ℤ)) ^ 2) := by
      dsimp only [B]; rw [Finset.prod_range_succ]
    set C : ℤ := 2 * ((r : ℤ) + 1) ^ 3 * (2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1)
    have hC_pos : 0 < C := by
      dsimp only [C]
      have : (0 : ℤ) < (r : ℤ) + 1 := by omega
      have : (0 : ℤ) < 2 * (k : ℤ) + 2 * ((r : ℤ) + 1) + 1 := by omega
      positivity
    have hmul : C * T r < C * T (r + 1) := by
      have hTr1 : C * T (r + 1) =
          (((k : ℤ) - 2 * (r : ℤ)) * ((k : ℤ) - 2 * (r : ℤ) - 1) *
            (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (r : ℤ)) ^ 2)) * T r := by
        dsimp only [T]
        rw [hB_succ]
        linear_combination B r * (((m : ℤ) + 1) ^ 2 - ((k : ℤ) + 1 + (r : ℤ)) ^ 2) * ha_rec
      rw [hTr1]
      exact mul_lt_mul_of_pos_right (hstep r hr) (hT_pos r (by omega))
    nlinarith
  have hpos := alt_sum_sign_of_strict_mono T d hT_pos hT_mono
  rw [hsum0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

lemma racahSum_ne_zero_of_even_large (k m : ℕ) (hk : 6 ≤ k) (hev : Even k) (hm : k ≤ m)
    (hbig : k ^ 4 ≤ 2 * (m + 1) ^ 2) : racahSum k m ≠ 0 := by
  obtain ⟨d, hd⟩ := hev
  have hk_eq : k = 2 * d := by omega
  have hd_eq : k / 2 = d := by omega
  have hd3 : 3 ≤ d := by omega
  have hx_lo : k + 1 + k / 2 ≤ m + 1 := by
    have h1' : 2 * (3 * d + 1) ^ 2 ≤ (2 * d) ^ 4 := by
      have hsq : 9 ≤ d ^ 2 := by nlinarith
      have h4 : 9 * d ^ 2 ≤ d ^ 4 := by
        calc
          9 * d ^ 2 ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hsq
          _ = d ^ 4 := by ring
      have h2 : 2 * (3 * d + 1) ^ 2 = 18 * d ^ 2 + 12 * d + 2 := by ring
      have h3 : (2 * d) ^ 4 = 16 * d ^ 4 := by ring
      have hd12 : 12 * d + 2 ≤ 5 * d ^ 2 := by nlinarith
      omega
    have h1 : (k + 1 + k / 2) ^ 2 ≤ (m + 1) ^ 2 := by
      have : k + 1 + k / 2 = 3 * d + 1 := by omega
      rw [this]
      rw [hk_eq] at hbig
      omega
    nlinarith
  refine racahSum_ne_zero_of_basis_growth k m (by omega) hm hx_lo fun r hr => ?_
  have hrd : r + 1 ≤ d := by omega
  have hr_int : (r : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hrd
  have hd_int : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd3
  have hbig_int : 16 * (d : ℤ) ^ 4 ≤ 2 * ((m : ℤ) + 1) ^ 2 := by
    have : 16 * d ^ 4 ≤ 2 * (m + 1) ^ 2 := by
      have h1 : (2 * d) ^ 4 = 16 * d ^ 4 := by ring
      rw [hk_eq, h1] at hbig
      exact hbig
    exact_mod_cast this
  have hkeq_int : (k : ℤ) = 2 * (d : ℤ) := by exact_mod_cast hk_eq
  rw [hkeq_int]
  have hfac1 : (2 : ℤ) ≤ (2 * (d : ℤ) - 2 * (r : ℤ)) * (2 * (d : ℤ) - 2 * (r : ℤ) - 1) := by
    have ha : (2 : ℤ) ≤ 2 * (d : ℤ) - 2 * (r : ℤ) := by omega
    have hb : (1 : ℤ) ≤ 2 * (d : ℤ) - 2 * (r : ℤ) - 1 := by omega
    exact mul_le_mul ha hb (by norm_num) (by omega)
  have hsq_bnd : (2 * (d : ℤ) + 1 + (r : ℤ)) ^ 2 ≤ 9 * (d : ℤ) ^ 2 := by
    have h1 : 0 ≤ 2 * (d : ℤ) + 1 + (r : ℤ) := by omega
    have h2 : 2 * (d : ℤ) + 1 + (r : ℤ) ≤ 3 * (d : ℤ) := by omega
    calc
      (2 * (d : ℤ) + 1 + (r : ℤ)) ^ 2 ≤ (3 * (d : ℤ)) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      _ = 9 * (d : ℤ) ^ 2 := by ring
  have hdiff_lo : 8 * (d : ℤ) ^ 4 - 9 * (d : ℤ) ^ 2 ≤
      ((m : ℤ) + 1) ^ 2 - (2 * (d : ℤ) + 1 + (r : ℤ)) ^ 2 := by
    linarith
  have hd_sq : (9 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
  have hd_four : 9 * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 4 := by
    calc
      9 * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 * (d : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right hd_sq (sq_nonneg (d : ℤ))
      _ = (d : ℤ) ^ 4 := by ring
  have hdiff_base_nonneg : (0 : ℤ) ≤ 8 * (d : ℤ) ^ 4 - 9 * (d : ℤ) ^ 2 := by linarith
  have hcube_bnd : ((r : ℤ) + 1) ^ 3 ≤ (d : ℤ) ^ 3 :=
    pow_le_pow_left₀ (by omega) hr_int 3
  have hlin_bnd : 2 * (2 * (d : ℤ)) + 2 * ((r : ℤ) + 1) + 1 ≤ 6 * (d : ℤ) + 1 := by omega
  have hrhs_bnd :
      2 * ((r : ℤ) + 1) ^ 3 * (2 * (2 * (d : ℤ)) + 2 * ((r : ℤ) + 1) + 1) ≤
        2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 1) := by
    have h1 : 2 * ((r : ℤ) + 1) ^ 3 ≤ 2 * (d : ℤ) ^ 3 := by linarith
    have h0 : 0 ≤ 2 * (2 * (d : ℤ)) + 2 * ((r : ℤ) + 1) + 1 := by omega
    have h0' : 0 ≤ 2 * (d : ℤ) ^ 3 := by positivity
    exact mul_le_mul h1 hlin_bnd h0 h0'
  have hlhs_bnd :
      2 * (8 * (d : ℤ) ^ 4 - 9 * (d : ℤ) ^ 2) ≤
        (2 * (d : ℤ) - 2 * (r : ℤ)) * (2 * (d : ℤ) - 2 * (r : ℤ) - 1) *
          (((m : ℤ) + 1) ^ 2 - (2 * (d : ℤ) + 1 + (r : ℤ)) ^ 2) :=
    mul_le_mul hfac1 hdiff_lo hdiff_base_nonneg (by linarith)
  have hgap : 2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 1) < 2 * (8 * (d : ℤ) ^ 4 - 9 * (d : ℤ) ^ 2) := by
    have hpoly : 2 * (8 * (d : ℤ) ^ 4 - 9 * (d : ℤ) ^ 2) - 2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 1) =
        2 * (d : ℤ) ^ 2 * (2 * (d : ℤ) ^ 2 - (d : ℤ) - 9) := by ring
    have hquad : 0 < 2 * (d : ℤ) ^ 2 - (d : ℤ) - 9 := by nlinarith
    have hdsq : 0 < 2 * (d : ℤ) ^ 2 := by positivity
    have hprod_pos : 0 < 2 * (d : ℤ) ^ 2 * (2 * (d : ℤ) ^ 2 - (d : ℤ) - 9) :=
      mul_pos hdsq hquad
    linarith
  linarith

lemma racahSum_ne_zero_of_odd_large (k m : ℕ) (hk : 5 ≤ k) (hodd : Odd k) (hm : k ≤ m)
    (hbig : k ^ 2 ≤ 2 * (m + 1)) : racahSum k m ≠ 0 := by
  obtain ⟨d, hd⟩ := hodd
  have hd_eq : k / 2 = d := by omega
  have hd2 : 2 ≤ d := by omega
  have hx_lo : k + 1 + k / 2 ≤ m + 1 := by
    have h1 : 2 * (3 * d + 2) ≤ (2 * d + 1) ^ 2 := by
      have : 4 ≤ d ^ 2 := by nlinarith
      nlinarith
    have h2 : (2 * d + 1) ^ 2 ≤ 2 * (m + 1) := by simpa [hd] using hbig
    omega
  refine racahSum_ne_zero_of_basis_growth k m (by omega) hm hx_lo fun r hr => ?_
  have hrd : r + 1 ≤ d := by omega
  have hr_int : (r : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hrd
  have hd_int : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
  have hbig_int : (2 * (d : ℤ) + 1) ^ 2 ≤ 2 * ((m : ℤ) + 1) := by
    have : (2 * d + 1) ^ 2 ≤ 2 * (m + 1) := by simpa [hd] using hbig
    exact_mod_cast this
  have hsq_big : (2 * (d : ℤ) + 1) ^ 4 ≤ 4 * ((m : ℤ) + 1) ^ 2 := by
    calc
      (2 * (d : ℤ) + 1) ^ 4 = ((2 * (d : ℤ) + 1) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((m : ℤ) + 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hbig_int 2
      _ = 4 * ((m : ℤ) + 1) ^ 2 := by ring
  have hkeq_int : (k : ℤ) = 2 * (d : ℤ) + 1 := by exact_mod_cast hd
  rw [hkeq_int]
  have hfac1 : (6 : ℤ) ≤
      (2 * (d : ℤ) + 1 - 2 * (r : ℤ)) * (2 * (d : ℤ) + 1 - 2 * (r : ℤ) - 1) := by
    have ha : (3 : ℤ) ≤ 2 * (d : ℤ) + 1 - 2 * (r : ℤ) := by omega
    have hb : (2 : ℤ) ≤ 2 * (d : ℤ) + 1 - 2 * (r : ℤ) - 1 := by omega
    exact mul_le_mul ha hb (by norm_num) (by omega)
  have hsq_bnd : (2 * (d : ℤ) + 1 + 1 + (r : ℤ)) ^ 2 ≤ (3 * (d : ℤ) + 1) ^ 2 := by
    have h1 : 0 ≤ 2 * (d : ℤ) + 1 + 1 + (r : ℤ) := by omega
    have h2 : 2 * (d : ℤ) + 1 + 1 + (r : ℤ) ≤ 3 * (d : ℤ) + 1 := by omega
    exact pow_le_pow_left₀ h1 h2 2
  have hdiff4 : (2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2 ≤
      4 * (((m : ℤ) + 1) ^ 2 - (2 * (d : ℤ) + 1 + 1 + (r : ℤ)) ^ 2) := by
    linarith
  have hd_sq : (4 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
  have hd_cube : 4 * (d : ℤ) ≤ (d : ℤ) ^ 3 := by
    calc
      4 * (d : ℤ) ≤ (d : ℤ) ^ 2 * (d : ℤ) := mul_le_mul_of_nonneg_right hd_sq (by omega)
      _ = (d : ℤ) ^ 3 := by ring
  have hd_four : 4 * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 4 := by
    calc
      4 * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 * (d : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right hd_sq (sq_nonneg (d : ℤ))
      _ = (d : ℤ) ^ 4 := by ring
  have hdiff_base_nonneg : (0 : ℤ) ≤ (2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2 := by
    have hpoly : (2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2 =
        16 * (d : ℤ) ^ 4 + 32 * (d : ℤ) ^ 3 - 12 * (d : ℤ) ^ 2 - 16 * (d : ℤ) - 3 := by ring
    linarith
  have hcube_bnd : ((r : ℤ) + 1) ^ 3 ≤ (d : ℤ) ^ 3 :=
    pow_le_pow_left₀ (by omega) hr_int 3
  have hlin_bnd : 2 * (2 * (d : ℤ) + 1) + 2 * ((r : ℤ) + 1) + 1 ≤ 6 * (d : ℤ) + 3 := by omega
  have hrhs_bnd :
      2 * ((r : ℤ) + 1) ^ 3 * (2 * (2 * (d : ℤ) + 1) + 2 * ((r : ℤ) + 1) + 1) ≤
        2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 3) := by
    have h1 : 2 * ((r : ℤ) + 1) ^ 3 ≤ 2 * (d : ℤ) ^ 3 := by linarith
    have h0 : 0 ≤ 2 * (2 * (d : ℤ) + 1) + 2 * ((r : ℤ) + 1) + 1 := by omega
    have h0' : 0 ≤ 2 * (d : ℤ) ^ 3 := by positivity
    exact mul_le_mul h1 hlin_bnd h0 h0'
  have hlhs4 :
      6 * ((2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2) ≤
        4 * ((2 * (d : ℤ) + 1 - 2 * (r : ℤ)) * (2 * (d : ℤ) + 1 - 2 * (r : ℤ) - 1) *
          (((m : ℤ) + 1) ^ 2 - (2 * (d : ℤ) + 1 + 1 + (r : ℤ)) ^ 2)) := by
    have hmul := mul_le_mul hfac1 hdiff4 hdiff_base_nonneg (by linarith)
    linarith
  have hgap :
      4 * (2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 3)) <
        6 * ((2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2) := by
    have hpoly :
        6 * ((2 * (d : ℤ) + 1) ^ 4 - 4 * (3 * (d : ℤ) + 1) ^ 2) -
          4 * (2 * (d : ℤ) ^ 3 * (6 * (d : ℤ) + 3)) =
        48 * (d : ℤ) ^ 4 + 168 * (d : ℤ) ^ 3 - 72 * (d : ℤ) ^ 2 - 96 * (d : ℤ) - 18 := by ring
    linarith
  linarith

/-! ### Part 7: Explicit small cases k = 2 and k = 3, and main reduction -/

lemma racahSum_k2 (m : ℕ) (hm : 2 ≤ m) : racahSum 2 m = 0 ↔ m = 3 := by
  constructor
  · intro hz
    have h := residual_eq_zero_of_racahSum_eq_zero 2 m hm hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero] at h
    norm_num at h
    have hsq : ((m : ℤ) + 1) ^ 2 = 16 := by linarith
    have hm1 : (m : ℤ) + 1 = 4 := by nlinarith
    omega
  · rintro rfl
    have h := racahSum_add_one 2 (by norm_num)
    simpa using h

lemma racahSum_k3 (m : ℕ) (hm : 3 ≤ m) : racahSum 3 m ≠ 0 := by
  intro hz
  have h := residual_eq_zero_of_racahSum_eq_zero 3 m hm hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero] at h
  norm_num at h
  have hsq : ((m : ℤ) + 1) ^ 2 = 19 := by linarith
  have hle : m + 1 ≤ 4 ∨ 5 ≤ m + 1 := by omega
  rcases hle with h4 | h5
  · have : ((m : ℤ) + 1) ≤ 4 := by exact_mod_cast h4
    nlinarith
  · have : (5 : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast h5
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_304251.main := by
  intro h1 h2 k m hk hm
  by_cases hk2 : k = 2
  · subst hk2
    simpa using racahSum_k2 m hm
  · have hne23 : ¬ (k = 2 ∧ m = 3) := fun h => hk2 h.1
    rw [iff_false_right hne23]
    by_cases hk3 : k = 3
    · subst hk3
      exact racahSum_k3 m hm
    · have hk4 : 4 ≤ k := by omega
      by_cases hpk : Nat.Prime k
      · have hk5 : 5 ≤ k := by
          by_contra hlt
          have : k = 4 := by omega
          subst this
          exact (by decide : ¬ Nat.Prime 4) hpk
        exact racahSum_ne_zero_of_prime k m hpk hk5 hm
      · by_cases hpk1 : Nat.Prime (k - 1)
        · have hk1_3 : 3 ≤ k - 1 := by omega
          have hkeq : (k - 1) + 1 = k := by omega
          have := racahSum_ne_zero_of_prime_add_one (k - 1) m hpk1 hk1_3 (by omega)
          rwa [hkeq] at this
        · -- Neither k nor k - 1 is prime, and k >= 4, hence k >= 9!
          have hk9 : 9 ≤ k := by
            by_contra hlt
            interval_cases k
            · exact hpk1 (by decide : Nat.Prime 3)
            · exact hpk (by decide : Nat.Prime 5)
            · exact hpk1 (by decide : Nat.Prime 5)
            · exact hpk (by decide : Nat.Prime 7)
            · exact hpk1 (by decide : Nat.Prime 7)
          -- Discharge boundary cases m = k, k+1, k+2, k+3, k+4
          by_cases hm0 : m = k
          · subst hm0
            rw [racahSum_diag]
            exact pow_ne_zero _ (by norm_num)
          · by_cases hm1 : m = k + 1
            · subst hm1
              rw [racahSum_add_one k (by omega)]
              intro hz
              have h1' : (-1 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
              have h2' : ((k : ℤ) + 1) ^ 2 ≠ 0 := by positivity
              have h3' : (2 - (k : ℤ)) ≠ 0 := by omega
              exact mul_ne_zero (mul_ne_zero h1' h2') h3' hz
            · by_cases hm2 : m = k + 2
              · subst hm2; exact racahSum_add_two_ne_zero k hk
              · by_cases hm3 : m = k + 3
                · subst hm3; exact racahSum_add_three_ne_zero k hk
                · by_cases hm4 : m = k + 4
                  · subst hm4; exact racahSum_add_four_ne_zero k hk
                  · have hm5 : k + 5 ≤ m := by omega
                    rcases Nat.even_or_odd k with hev | hodd
                    · have hk10 : 10 ≤ k := by
                        obtain ⟨t, ht⟩ := hev
                        omega
                      by_cases hbig : k ^ 4 ≤ 2 * (m + 1) ^ 2
                      · exact racahSum_ne_zero_of_even_large k m (by omega) hev hm hbig
                      · intro hz
                        have h6 := six_dvd_choose_of_racahSum_eq_zero k m hz
                        have hdf := dvd_descFactorial_of_racahSum_eq_zero k m hm hz
                        exact h1 k m hk10 hev hpk1 hm5 (by omega) h6 hdf hz
                    · by_cases hbig : k ^ 2 ≤ 2 * (m + 1)
                      · exact racahSum_ne_zero_of_odd_large k m (by omega) hodd hm hbig
                      · intro hz
                        have h6 := six_dvd_choose_of_racahSum_eq_zero k m hz
                        have hdf := dvd_descFactorial_of_racahSum_eq_zero k m hm hz
                        exact h2 k m hk9 hodd hpk hm5 (by omega) h6 hdf hz

end OMA.R_mo_304251_R1
