import OMAStatements.S_oeis_a069994
import Mathlib

/-!
# Proof of OEIS A069994

For `n ≥ 1` and `m = 2 * n - 1`:
1. `a n = 6 ^ m * B_m(1 / 6)`.
2. Expanding `B_m(1/6 + 2/6) + B_m(1/6 - 2/6)` via Taylor shift and using `B_m(1/2) = 0`,
   `B_m(5/6) = -B_m(1/6)`, and `B_m(5/6) - B_m(-1/6) = m * (-1/6)^(m-1)` yields the recurrence
   `3 * (a n / 2) + 2 * ∑_{k=1}^{n-1} C(m, 2k) * 4^k * (a (n - k) / 2) = -3 * m`,
   so `a n / 2 = z / 3^k` with `z` odd.
3. From Faulhaber's formula for `n = 3`, strong induction shows `3 * B_i` is 3-locally integral
   for all `i`, so `a n = 1 + 3 * q` with `q` 3-locally integral.
4. Combining (2) and (3) shows `a n / 2 = c` for an integer `c` coprime to `6`.
   Hence `B_m(1/6) = c / (2^(m-1) * 3^m)` is in lowest terms, so `(B_m(1/6)).num = c`
   and `a n = 2 * c`.
-/

open OMA.S_oeis_a069994

namespace OMA.Proof_oeis_a069994

private lemma eval_bernoulli_eq (m : ℕ) (x : ℚ) :
    (Polynomial.bernoulli m).eval x =
      ∑ i ∈ Finset.range (m + 1), bernoulli i * (m.choose i : ℚ) * x ^ (m - i) := by
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← Finset.sum_range_reflect (fun i => bernoulli (m - i) * (m.choose i : ℚ) * x ^ i) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : m + 1 - 1 - i = m - i := by omega
  have h2 : m - (m - i) = i := Nat.sub_sub_self him
  rw [h1, h2, Nat.choose_symm him]

private lemma a_eq_six_pow_mul_eval {n : ℕ} (_hn : 1 ≤ n) :
    a n = 6 ^ (2 * n - 1) * (Polynomial.bernoulli (2 * n - 1)).eval (1 / 6 : ℚ) := by
  unfold a
  set m := 2 * n - 1
  rw [eval_bernoulli_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (6 : ℚ) ^ m * (1 / 6 : ℚ) ^ (m - i) = (6 : ℚ) ^ i := by
    have hsplit : (6 : ℚ) ^ m = (6 : ℚ) ^ i * (6 : ℚ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le him]
    rw [hsplit, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  calc
    bernoulli i * (m.choose i : ℚ) * 6 ^ i
        = bernoulli i * (m.choose i : ℚ) * ((6 : ℚ) ^ m * (1 / 6 : ℚ) ^ (m - i)) := by rw [hpow]
    _ = 6 ^ m * (bernoulli i * (m.choose i : ℚ) * (1 / 6 : ℚ) ^ (m - i)) := by ring

private lemma eval_bernoulli_add (m : ℕ) (x y : ℚ) :
    (Polynomial.bernoulli m).eval (x + y) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval x * y ^ r := by
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  have hexp :
      ∑ t ∈ Finset.range (m + 1), bernoulli (m - t) * (m.choose t : ℚ) * (x + y) ^ t =
        ∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (t + 1),
          bernoulli (m - t) * (m.choose t : ℚ) * (t.choose r : ℚ) * x ^ (t - r) * y ^ r := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_comm x y, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hexp]
  have hswap :
      (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (t + 1),
          bernoulli (m - t) * (m.choose t : ℚ) * (t.choose r : ℚ) * x ^ (t - r) * y ^ r) =
        ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m - r + 1),
          bernoulli (m - (s + r)) * (m.choose (s + r) : ℚ) * ((s + r).choose r : ℚ) *
            x ^ s * y ^ r := by
    have hL :
        (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (t + 1),
            bernoulli (m - t) * (m.choose t : ℚ) * (t.choose r : ℚ) * x ^ (t - r) * y ^ r) =
          ∑ p ∈ (Finset.range (m + 1)).sigma (fun t => Finset.range (t + 1)),
            bernoulli (m - p.1) * (m.choose p.1 : ℚ) * (p.1.choose p.2 : ℚ) *
              x ^ (p.1 - p.2) * y ^ p.2 :=
      (Finset.sum_sigma (Finset.range (m + 1)) (fun t => Finset.range (t + 1))
        (fun p => bernoulli (m - p.1) * (m.choose p.1 : ℚ) * (p.1.choose p.2 : ℚ) *
          x ^ (p.1 - p.2) * y ^ p.2)).symm
    have hR :
        (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m - r + 1),
            bernoulli (m - (s + r)) * (m.choose (s + r) : ℚ) * ((s + r).choose r : ℚ) *
              x ^ s * y ^ r) =
          ∑ q ∈ (Finset.range (m + 1)).sigma (fun r => Finset.range (m - r + 1)),
            bernoulli (m - (q.2 + q.1)) * (m.choose (q.2 + q.1) : ℚ) * ((q.2 + q.1).choose q.1 : ℚ) *
              x ^ q.2 * y ^ q.1 :=
      (Finset.sum_sigma (Finset.range (m + 1)) (fun r => Finset.range (m - r + 1))
        (fun q => bernoulli (m - (q.2 + q.1)) * (m.choose (q.2 + q.1) : ℚ) *
          ((q.2 + q.1).choose q.1 : ℚ) * x ^ q.2 * y ^ q.1)).symm
    rw [hL, hR]
    refine Finset.sum_nbij (fun p : (t : ℕ) × ℕ => (⟨p.2, p.1 - p.2⟩ : (r : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨t1, r1⟩
      rcases p2 with ⟨t2, r2⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hs⟩
      congr 1
      omega
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2 + q.1, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · ext <;> simp
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsr : p.1 - p.2 + p.2 = p.1 := Nat.sub_add_cancel (by omega)
      simp only [hsr]
  rw [hswap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hch : m.choose (s + r) * (s + r).choose r = m.choose r * (m - r).choose s := by
    have h1 := Nat.choose_mul (n := m) (k := s + r) (s := r) (by omega)
    simpa [Nat.add_sub_cancel] using h1
  have hchQ : (m.choose (s + r) : ℚ) * ((s + r).choose r : ℚ) =
      (m.choose r : ℚ) * ((m - r).choose s : ℚ) := by exact_mod_cast hch
  have hsub : m - (s + r) = m - r - s := by omega
  rw [hsub]
  calc
    bernoulli (m - r - s) * (m.choose (s + r) : ℚ) * ((s + r).choose r : ℚ) * x ^ s * y ^ r
        = bernoulli (m - r - s) * ((m.choose (s + r) : ℚ) * ((s + r).choose r : ℚ)) * x ^ s * y ^ r := by ring
    _ = bernoulli (m - r - s) * ((m.choose r : ℚ) * ((m - r).choose s : ℚ)) * x ^ s * y ^ r := by rw [hchQ]
    _ = (m.choose r : ℚ) * (bernoulli (m - r - s) * ((m - r).choose s : ℚ) * x ^ s) * y ^ r := by ring

private lemma bernoulli_eval_one (j : ℕ) :
    (Polynomial.bernoulli j).eval 1 = bernoulli j + if j = 1 then 1 else 0 := by
  rw [eval_bernoulli_eq, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_comm]
  congr 1
  have h := sum_bernoulli j
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eval_bernoulli_add_one {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    (Polynomial.bernoulli m).eval (x + 1) - (Polynomial.bernoulli m).eval x =
      (m : ℚ) * x ^ (m - 1) := by
  rw [add_comm, eval_bernoulli_add m 1 x, eval_bernoulli_eq m x]
  have h0 :
      ∑ i ∈ Finset.range (m + 1), bernoulli i * (m.choose i : ℚ) * x ^ (m - i) =
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * bernoulli (m - r) * x ^ r := by
    rw [← Finset.sum_range_reflect (fun r => (m.choose r : ℚ) * bernoulli (m - r) * x ^ r) (m + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : m + 1 - 1 - i = m - i := by omega
    have h2 : m - (m - i) = i := Nat.sub_sub_self him
    rw [h1, h2, Nat.choose_symm him]
    ring
  rw [h0, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval 1 * x ^ r -
            (m.choose r : ℚ) * bernoulli (m - r) * x ^ r) =
        ∑ r ∈ Finset.range (m + 1), if r = m - 1 then (m : ℚ) * x ^ (m - 1) else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [bernoulli_eval_one (m - r)]
    split_ifs with h1 h2
    · subst h2
      have hc : m.choose (m - 1) = m := by
        rw [← Nat.choose_symm (by omega), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
      rw [hc]
      ring
    · exfalso; omega
    · exfalso; omega
    · ring
  rw [hterm, Finset.sum_ite_eq']
  have hmem : m - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  simp [hmem]

private lemma eval_bernoulli_half_of_odd {m : ℕ} (hodd : Odd m) :
    (Polynomial.bernoulli m).eval (1 / 2 : ℚ) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub m (1 / 2 : ℚ)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hodd.neg_one_pow] at h
  linarith

private lemma recurrence_half_a {n : ℕ} (hn : 1 ≤ n) :
    3 * (a n / 2) +
      2 * ∑ k ∈ Finset.Ico 1 n,
        (((2 * n - 1).choose (2 * k) : ℚ) * 4 ^ k * (a (n - k) / 2)) =
      -3 * ((2 * n - 1 : ℕ) : ℚ) := by
  set m := 2 * n - 1
  have hm1 : 1 ≤ m := by omega
  have hmodd : Odd m := ⟨n - 1, by omega⟩
  have h1 := eval_bernoulli_add m (1 / 6 : ℚ) (1 / 3 : ℚ)
  have h2 := eval_bernoulli_add m (1 / 6 : ℚ) (-(1 / 3 : ℚ))
  have hhalf : (Polynomial.bernoulli m).eval (1 / 6 + 1 / 3 : ℚ) = 0 := by
    rw [show (1 / 6 : ℚ) + 1 / 3 = 1 / 2 by norm_num]
    exact eval_bernoulli_half_of_odd hmodd
  have hneg : (Polynomial.bernoulli m).eval (1 / 6 + -(1 / 3) : ℚ) =
      -(Polynomial.bernoulli m).eval (1 / 6 : ℚ) - (m : ℚ) * (-(1 / 6 : ℚ)) ^ (m - 1) := by
    have hshift := eval_bernoulli_add_one hm1 (-(1 / 6 : ℚ))
    have hsym := Polynomial.bernoulli_eval_one_sub m (1 / 6 : ℚ)
    rw [hmodd.neg_one_pow] at hsym
    have h56 : (-(1 / 6 : ℚ)) + 1 = 1 - 1 / 6 := by norm_num
    rw [h56, hsym] at hshift
    rw [show (1 / 6 : ℚ) + -(1 / 3) = -(1 / 6 : ℚ) by norm_num]
    linarith
  have hmeven : Even (m - 1) := ⟨n - 1, by omega⟩
  have hnegpow : (-(1 / 6 : ℚ)) ^ (m - 1) = (1 / 6 : ℚ) ^ (m - 1) := by
    rcases hmeven with ⟨t, ht⟩
    rw [ht, show t + t = 2 * t by omega, pow_mul, pow_mul]
    norm_num
  rw [hnegpow] at hneg
  have hsum :
      -(Polynomial.bernoulli m).eval (1 / 6 : ℚ) - (m : ℚ) * (1 / 6 : ℚ) ^ (m - 1) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval (1 / 6 : ℚ) *
            ((1 / 3 : ℚ) ^ r + (-(1 / 3 : ℚ)) ^ r) := by
    have hadd : (Polynomial.bernoulli m).eval (1 / 6 + 1 / 3 : ℚ) +
        (Polynomial.bernoulli m).eval (1 / 6 + -(1 / 3) : ℚ) =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval (1 / 6 : ℚ) * (1 / 3 : ℚ) ^ r +
           (m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval (1 / 6 : ℚ) * (-(1 / 3 : ℚ)) ^ r) := by
      rw [h1, h2, ← Finset.sum_add_distrib]
    rw [hhalf, zero_add, hneg] at hadd
    rw [hadd]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hscale := congrArg (fun t : ℚ => (6 : ℚ) ^ m * t) hsum
  simp only [Finset.mul_sum] at hscale
  have hlhs :
      (6 : ℚ) ^ m * (-(Polynomial.bernoulli m).eval (1 / 6 : ℚ) - (m : ℚ) * (1 / 6 : ℚ) ^ (m - 1)) =
        -a n - 6 * (m : ℚ) := by
    rw [mul_sub, mul_neg, ← a_eq_six_pow_mul_eval hn]
    have hp : (6 : ℚ) ^ m * (1 / 6 : ℚ) ^ (m - 1) = 6 := by
      have h6split : (6 : ℚ) ^ m = 6 * (6 : ℚ) ^ (m - 1) := by
        have hm_eq : m = 1 + (m - 1) := by omega
        conv_lhs => rw [hm_eq, pow_add, pow_one]
      rw [h6split, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    linarith [show (6 : ℚ) ^ m * ((m : ℚ) * (1 / 6 : ℚ) ^ (m - 1)) = 6 * (m : ℚ) by
      calc (6 : ℚ) ^ m * ((m : ℚ) * (1 / 6 : ℚ) ^ (m - 1))
          = (m : ℚ) * ((6 : ℚ) ^ m * (1 / 6 : ℚ) ^ (m - 1)) := by ring
        _ = 6 * (m : ℚ) := by rw [hp]; ring]
  have hrhs :
      (∑ r ∈ Finset.range (m + 1),
          (6 : ℚ) ^ m * ((m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval (1 / 6 : ℚ) *
            ((1 / 3 : ℚ) ^ r + (-(1 / 3 : ℚ)) ^ r))) =
        2 * ∑ k ∈ Finset.range n, (m.choose (2 * k) : ℚ) * 4 ^ k * a (n - k) := by
    have sum_two_mul : ∀ (f : ℕ → ℚ) (t : ℕ),
        ∑ r ∈ Finset.range (2 * t), f r =
          (∑ k ∈ Finset.range t, f (2 * k)) + ∑ k ∈ Finset.range t, f (2 * k + 1) := by
      intro f t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have hsplit :
        (∑ r ∈ Finset.range (m + 1),
            (6 : ℚ) ^ m * ((m.choose r : ℚ) * (Polynomial.bernoulli (m - r)).eval (1 / 6 : ℚ) *
              ((1 / 3 : ℚ) ^ r + (-(1 / 3 : ℚ)) ^ r))) =
          ∑ k ∈ Finset.range n,
            (6 : ℚ) ^ m * ((m.choose (2 * k) : ℚ) * (Polynomial.bernoulli (m - 2 * k)).eval (1 / 6 : ℚ) *
              ((1 / 3 : ℚ) ^ (2 * k) + (-(1 / 3 : ℚ)) ^ (2 * k))) := by
      have hm1_eq : m + 1 = 2 * n := by omega
      rw [hm1_eq, sum_two_mul]
      have hodd_zero :
          ∑ k ∈ Finset.range n,
            (6 : ℚ) ^ m * ((m.choose (2 * k + 1) : ℚ) *
              (Polynomial.bernoulli (m - (2 * k + 1))).eval (1 / 6 : ℚ) *
              ((1 / 3 : ℚ) ^ (2 * k + 1) + (-(1 / 3 : ℚ)) ^ (2 * k + 1))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hpo : (-(1 / 3 : ℚ)) ^ (2 * k + 1) = -((1 / 3 : ℚ) ^ (2 * k + 1)) := by
          rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
        rw [hpo, add_neg_cancel, mul_zero, mul_zero]
      rw [hodd_zero, add_zero]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hnk : 1 ≤ n - k := by omega
    have hsub : m - 2 * k = 2 * (n - k) - 1 := by omega
    have hpe : (-(1 / 3 : ℚ)) ^ (2 * k) = (1 / 3 : ℚ) ^ (2 * k) := by
      rw [pow_mul, pow_mul]; norm_num
    rw [hpe, hsub]
    have hp6 : (6 : ℚ) ^ m = (6 : ℚ) ^ (2 * (n - k) - 1) * (6 : ℚ) ^ (2 * k) := by
      rw [← pow_add, show 2 * (n - k) - 1 + 2 * k = m by omega]
    have h63 : (6 : ℚ) ^ (2 * k) * (1 / 3 : ℚ) ^ (2 * k) = 4 ^ k := by
      rw [← mul_pow, show (6 : ℚ) * (1 / 3) = 2 by norm_num, pow_mul]
      norm_num
    calc
      (6 : ℚ) ^ m * ((m.choose (2 * k) : ℚ) * (Polynomial.bernoulli (2 * (n - k) - 1)).eval (1 / 6 : ℚ) *
          ((1 / 3 : ℚ) ^ (2 * k) + (1 / 3 : ℚ) ^ (2 * k)))
          = 2 * ((m.choose (2 * k) : ℚ) * ((6 : ℚ) ^ (2 * k) * (1 / 3 : ℚ) ^ (2 * k)) *
              ((6 : ℚ) ^ (2 * (n - k) - 1) * (Polynomial.bernoulli (2 * (n - k) - 1)).eval (1 / 6 : ℚ))) := by
            rw [hp6]; ring
      _ = 2 * ((m.choose (2 * k) : ℚ) * 4 ^ k * a (n - k)) := by
            rw [h63, ← a_eq_six_pow_mul_eval hnk]
  rw [hlhs, hrhs] at hscale
  have hrange :
      (∑ k ∈ Finset.range n, (m.choose (2 * k) : ℚ) * 4 ^ k * a (n - k)) =
        a n + ∑ k ∈ Finset.Ico 1 n, (m.choose (2 * k) : ℚ) * 4 ^ k * a (n - k) := by
    have hunion : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hunion, Finset.sum_insert (by simp)]
    simp
  rw [hrange] at hscale
  have hsum2 :
      2 * ∑ k ∈ Finset.Ico 1 n, (m.choose (2 * k) : ℚ) * 4 ^ k * (a (n - k) / 2) =
        ∑ k ∈ Finset.Ico 1 n, (m.choose (2 * k) : ℚ) * 4 ^ k * a (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

private lemma half_a_pow_three (n : ℕ) (hn : 1 ≤ n) :
    ∃ (k : ℕ) (z : ℤ), a n / 2 = (z : ℚ) / (3 : ℚ) ^ k ∧ z % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hex : ∀ j ∈ Finset.Ico 1 n,
        ∃ (k : ℕ) (z : ℤ), a (n - j) / 2 = (z : ℚ) / (3 : ℚ) ^ k ∧ z % 2 = 1 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      exact ih (n - j) (by omega) (by omega)
    choose kf zf hzf using hex
    let K : ℕ := (Finset.Ico 1 n).attach.sup (fun j => kf j.1 j.2)
    have hK_le : ∀ (j : ℕ) (hj : j ∈ Finset.Ico 1 n), kf j hj ≤ K := fun j hj =>
      Finset.le_sup (f := fun p : {x // x ∈ Finset.Ico 1 n} => kf p.1 p.2)
        (Finset.mem_attach _ ⟨j, hj⟩)
    let m := 2 * n - 1
    let S : ℤ := ∑ p ∈ (Finset.Ico 1 n).attach,
      (m.choose (2 * p.1) : ℤ) * (4 : ℤ) ^ p.1 * (3 : ℤ) ^ (K - kf p.1 p.2) * zf p.1 p.2
    have hSQ :
        (3 : ℚ) ^ K * ∑ j ∈ Finset.Ico 1 n,
            (m.choose (2 * j) : ℚ) * 4 ^ j * (a (n - j) / 2) = (S : ℚ) := by
      rw [← Finset.sum_attach (Finset.Ico 1 n), Finset.mul_sum]
      simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      refine Finset.sum_congr rfl fun p _ => ?_
      have heq := (hzf p.1 p.2).1
      have hle := hK_le p.1 p.2
      have hp3 : (3 : ℚ) ^ K = (3 : ℚ) ^ (K - kf p.1 p.2) * (3 : ℚ) ^ (kf p.1 p.2) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [heq, hp3]
      field_simp
    have hrec := recurrence_half_a hn
    let Z : ℤ := -((3 : ℤ) ^ (K + 1) * (m : ℤ)) - 2 * S
    refine ⟨K + 1, Z, ?_, ?_⟩
    · have h3pos : (3 : ℚ) ^ (K + 1) ≠ 0 := by positivity
      rw [eq_div_iff h3pos]
      have hmul : (3 : ℚ) ^ K * (3 * (a n / 2) +
          2 * ∑ j ∈ Finset.Ico 1 n, (m.choose (2 * j) : ℚ) * 4 ^ j * (a (n - j) / 2)) =
          (3 : ℚ) ^ K * (-3 * (m : ℚ)) := congrArg (fun t => (3 : ℚ) ^ K * t) hrec
      have hstep : (3 : ℚ) ^ (K + 1) * (a n / 2) + 2 * (S : ℚ) =
          -((3 : ℚ) ^ (K + 1) * (m : ℚ)) := by
        calc
          (3 : ℚ) ^ (K + 1) * (a n / 2) + 2 * (S : ℚ)
              = (3 : ℚ) ^ K * (3 * (a n / 2)) +
                  2 * ((3 : ℚ) ^ K * ∑ j ∈ Finset.Ico 1 n,
                    (m.choose (2 * j) : ℚ) * 4 ^ j * (a (n - j) / 2)) := by
                rw [pow_succ, hSQ]; ring
          _ = (3 : ℚ) ^ K * (3 * (a n / 2) +
                2 * ∑ j ∈ Finset.Ico 1 n,
                  (m.choose (2 * j) : ℚ) * 4 ^ j * (a (n - j) / 2)) := by ring
          _ = (3 : ℚ) ^ K * (-3 * (m : ℚ)) := hmul
          _ = -((3 : ℚ) ^ (K + 1) * (m : ℚ)) := by rw [pow_succ]; ring
      simp only [Z, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat]
      linarith
    · have h3odd_all : ∀ t : ℕ, ((3 : ℤ) ^ t) % 2 = 1 := fun t => by
        induction t with
        | zero => norm_num
        | succ t ih => rw [pow_succ]; omega
      have h3odd : ((3 : ℤ) ^ (K + 1)) % 2 = 1 := h3odd_all (K + 1)
      have hmodd : (m : ℤ) % 2 = 1 := by omega
      have hprod : ((3 : ℤ) ^ (K + 1) * (m : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, h3odd, hmodd]
        norm_num
      dsimp only [Z]
      omega

private def ThreeLocal (q : ℚ) : Prop :=
  ∃ (u : ℤ) (v : ℕ), ¬ (3 ∣ v) ∧ q = (u : ℚ) / (v : ℚ)

private lemma threeLocal_int (z : ℤ) : ThreeLocal (z : ℚ) :=
  ⟨z, 1, by norm_num, by simp⟩

private lemma threeLocal_nat (n : ℕ) : ThreeLocal (n : ℚ) :=
  ⟨n, 1, by norm_num, by simp⟩

private lemma threeLocal_add {p q : ℚ} (hp : ThreeLocal p) (hq : ThreeLocal q) :
    ThreeLocal (p + q) := by
  rcases hp with ⟨u1, v1, hv1, rfl⟩
  rcases hq with ⟨u2, v2, hv2, rfl⟩
  have hv1' : (v1 : ℚ) ≠ 0 := by
    exact_mod_cast (show v1 ≠ 0 from fun h => hv1 (h ▸ dvd_zero 3))
  have hv2' : (v2 : ℚ) ≠ 0 := by
    exact_mod_cast (show v2 ≠ 0 from fun h => hv2 (h ▸ dvd_zero 3))
  refine ⟨u1 * v2 + u2 * v1, v1 * v2, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h1 | h2
    · exact hv1 h1
    · exact hv2 h2
  · push_cast
    field_simp

private lemma threeLocal_sub {p q : ℚ} (hp : ThreeLocal p) (hq : ThreeLocal q) :
    ThreeLocal (p - q) := by
  rcases hq with ⟨u2, v2, hv2, rfl⟩
  have hneg : ThreeLocal (-(u2 : ℚ) / (v2 : ℚ)) := ⟨-u2, v2, hv2, by push_cast; ring⟩
  simpa [sub_eq_add_neg, neg_div] using threeLocal_add hp hneg

private lemma threeLocal_mul {p q : ℚ} (hp : ThreeLocal p) (hq : ThreeLocal q) :
    ThreeLocal (p * q) := by
  rcases hp with ⟨u1, v1, hv1, rfl⟩
  rcases hq with ⟨u2, v2, hv2, rfl⟩
  refine ⟨u1 * u2, v1 * v2, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h1 | h2
    · exact hv1 h1
    · exact hv2 h2
  · push_cast
    ring

private lemma threeLocal_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ThreeLocal (f i)) : ThreeLocal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using threeLocal_int 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact threeLocal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma split_pow_three (n : ℕ) (hn : 0 < n) :
    ∃ (e v : ℕ), ¬ (3 ∣ v) ∧ n = 3 ^ e * v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : 3 ∣ n
    · rcases h3 with ⟨k, rfl⟩
      have hk : 0 < k := by omega
      obtain ⟨e, v, hv, rfl⟩ := ih k (by omega) hk
      exact ⟨e + 1, v, hv, by rw [pow_succ']; ring⟩
    · exact ⟨0, n, h3, by simp⟩

private lemma pow_three_ge_succ (r : ℕ) (hr : 1 ≤ r) : r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have := ih hk
      rw [pow_succ]
      omega

private lemma threeLocal_three_pow_div {r : ℕ} (hr : 1 ≤ r) :
    ThreeLocal ((3 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) := by
  obtain ⟨e, v, hv, hrv⟩ := split_pow_three (r + 1) (by omega)
  have hvpos : 1 ≤ v := by
    by_contra h
    have hv0 : v = 0 := by omega
    exact hv (hv0 ▸ dvd_zero 3)
  have he_le : e ≤ r := by
    by_contra hgt
    have h1 : r + 1 ≤ e := by omega
    have h2 : 3 ^ (r + 1) ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 3 ^ e ≤ r + 1 := by
      calc 3 ^ e = 3 ^ e * 1 := (mul_one _).symm
        _ ≤ 3 ^ e * v := Nat.mul_le_mul_left _ hvpos
        _ = r + 1 := hrv.symm
    have h4 := pow_three_ge_succ (r + 1) (by omega)
    omega
  refine ⟨(3 : ℤ) ^ (r - e), v, hv, ?_⟩
  have hsplit : (3 : ℚ) ^ r = (3 : ℚ) ^ (r - e) * (3 : ℚ) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he_le]
  have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have hrvQ : ((r + 1 : ℕ) : ℚ) = (3 : ℚ) ^ e * (v : ℚ) := by exact_mod_cast hrv
  rw [hrvQ, hsplit]
  push_cast
  field_simp

private lemma threeLocal_three_mul_bernoulli (m : ℕ) : ThreeLocal (3 * bernoulli m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub 3 m
    simp only [Nat.succ_eq_add_one, Nat.cast_ofNat] at hfaul
    rw [eval_bernoulli_eq (m + 1) 3] at hfaul
    rw [Finset.sum_range_succ _ (m + 1), Nat.sub_self, pow_zero, Nat.choose_self] at hfaul
    simp only [Nat.cast_one, mul_one, add_sub_cancel_right] at hfaul
    rw [Finset.sum_range_succ _ m] at hfaul
    have hm1 : (m + 1).choose m = m + 1 := by
      rw [← Nat.choose_symm (by omega), show m + 1 - m = 1 by omega, Nat.choose_one_right]
    rw [hm1, show m + 1 - m = 1 by omega, pow_one] at hfaul
    have hmp : ((m : ℚ) + 1) ≠ 0 := by positivity
    have h3b :
        3 * bernoulli m =
          (∑ k ∈ Finset.range 3, (k : ℚ) ^ m) -
            ∑ k ∈ Finset.range m,
              (m.choose k : ℚ) * (3 * bernoulli k) * ((3 : ℚ) ^ (m - k) / ((m + 1 - k : ℕ) : ℚ)) := by
      have hdiv :
          ∑ k ∈ Finset.range 3, (k : ℚ) ^ m =
            3 * bernoulli m +
              ∑ k ∈ Finset.range m,
                bernoulli k * (((m + 1).choose k : ℚ) / ((m : ℚ) + 1)) * (3 : ℚ) ^ (m + 1 - k) := by
        apply mul_left_cancel₀ hmp
        rw [hfaul, mul_add, Finset.mul_sum]
        have hterm1 : ((m : ℚ) + 1) * (3 * bernoulli m) = bernoulli m * ((m + 1 : ℕ) : ℚ) * 3 := by
          push_cast; ring
        rw [add_comm, hterm1]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [hdiv]
      suffices hsum_eq :
          ∑ k ∈ Finset.range m,
              bernoulli k * (((m + 1).choose k : ℚ) / ((m : ℚ) + 1)) * (3 : ℚ) ^ (m + 1 - k) =
            ∑ k ∈ Finset.range m,
              (m.choose k : ℚ) * (3 * bernoulli k) * ((3 : ℚ) ^ (m - k) / ((m + 1 - k : ℕ) : ℚ)) by
        linarith
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hch_nat : (m + 1) * m.choose k = (m + 1 - k) * (m + 1).choose k := by
        have h1 := Nat.choose_mul (n := m + 1) (k := m) (s := k) (by omega)
        have hcm : (m + 1).choose m = m + 1 := by
          rw [← Nat.choose_symm (by omega), show m + 1 - m = 1 by omega, Nat.choose_one_right]
        have hcr : (m + 1 - k).choose (m - k) = m + 1 - k := by
          rw [← Nat.choose_symm (by omega), show m + 1 - k - (m - k) = 1 by omega,
            Nat.choose_one_right]
        rw [hcm, hcr] at h1
        linarith
      have hch_q : ((m : ℚ) + 1) * (m.choose k : ℚ) =
          ((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ) := by
        exact_mod_cast hch_nat
      have hmk_pos : ((m + 1 - k : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (show m + 1 - k ≠ 0 by omega)
      have hp3 : (3 : ℚ) ^ (m + 1 - k) = 3 * (3 : ℚ) ^ (m - k) := by
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
      rw [hp3]
      have hfrac : ((m + 1).choose k : ℚ) / ((m : ℚ) + 1) =
          (m.choose k : ℚ) / ((m + 1 - k : ℕ) : ℚ) := by
        rw [div_eq_div_iff hmp hmk_pos]
        linarith
      rw [hfrac]
      ring
    rw [h3b]
    refine threeLocal_sub ?_ ?_
    · refine threeLocal_sum _ _ fun k _ => ?_
      simpa using threeLocal_nat (k ^ m)
    · refine threeLocal_sum _ _ fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hr : 1 ≤ m - k := by omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub]
      exact threeLocal_mul (threeLocal_mul (threeLocal_nat (m.choose k)) (ih k hkm))
        (threeLocal_three_pow_div hr)

private lemma a_eq_one_add_three_mul_threeLocal {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℚ, ThreeLocal q ∧ a n = 1 + 3 * q := by
  unfold a
  set m := 2 * n - 1
  have hm1 : 1 ≤ m := by omega
  have hsplit :
      (∑ i ∈ Finset.range (m + 1), bernoulli i * (m.choose i : ℚ) * 6 ^ i) =
        1 + 3 * (-(m : ℚ) +
          ∑ i ∈ Finset.Ico 2 (m + 1),
            (3 * bernoulli i) * (m.choose i : ℚ) * (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2)) := by
    have hr : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1))) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [bernoulli_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      bernoulli_one, Nat.choose_one_right, pow_one]
    rw [mul_add, Finset.mul_sum]
    have htail :
        ∑ i ∈ Finset.Ico 2 (m + 1), bernoulli i * (m.choose i : ℚ) * 6 ^ i =
          ∑ i ∈ Finset.Ico 2 (m + 1),
            3 * ((3 * bernoulli i) * (m.choose i : ℚ) * (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have h6 : (6 : ℚ) ^ i = (2 : ℚ) ^ i * (3 : ℚ) ^ i := by
        rw [← mul_pow]; norm_num
      have h3 : (3 : ℚ) ^ i = 3 * 3 * (3 : ℚ) ^ (i - 2) := by
        have : i = 2 + (i - 2) := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      rw [h6, h3]
      ring
    rw [htail]
    ring
  refine ⟨-(m : ℚ) + ∑ i ∈ Finset.Ico 2 (m + 1),
      (3 * bernoulli i) * (m.choose i : ℚ) * (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2), ?_, hsplit⟩
  refine threeLocal_add (threeLocal_int (-m)) ?_
  refine threeLocal_sum _ _ fun i _ => ?_
  exact threeLocal_mul
    (threeLocal_mul
      (threeLocal_mul (threeLocal_three_mul_bernoulli i) (threeLocal_nat (m.choose i)))
      (by simpa using threeLocal_nat (2 ^ i)))
    (by simpa using threeLocal_nat (3 ^ (i - 2)))

private lemma rat_num_of_coprime (c : ℤ) (D : ℕ) (hD : 0 < D) (hcop : Nat.Coprime c.natAbs D) :
    ((c : ℚ) / (D : ℚ)).num = c := by
  set q : ℚ := (c : ℚ) / (D : ℚ)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hqden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hcrossQ : (q.num : ℚ) * (D : ℚ) = (c : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (c : ℚ) / (D : ℚ) := by
      simpa [q] using Rat.num_div_den q
    rwa [div_eq_div_iff hqden0 hD0] at h1
  have hcross : q.num * (D : ℤ) = c * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hnat : q.num.natAbs * D = c.natAbs * q.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have h1 : D ∣ q.den := by
    have hdiv : D ∣ c.natAbs * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdiv
  have h2 : q.den ∣ D := by
    have hdiv : q.den ∣ q.num.natAbs * D := ⟨c.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdiv
  have hden : q.den = D := Nat.dvd_antisymm h2 h1
  rw [hden] at hcross
  have hDint : (D : ℤ) ≠ 0 := by omega
  exact mul_right_cancel₀ hDint hcross

end OMA.Proof_oeis_a069994

theorem OMA.solution : type_of% @OMA.S_oeis_a069994.main := by
  intro n hn
  set m := 2 * n - 1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, z, hz_eq, hz_odd⟩ := OMA.Proof_oeis_a069994.half_a_pow_three n hn
  obtain ⟨q, ⟨u, v, hv3, hq⟩, ha_loc⟩ :=
    OMA.Proof_oeis_a069994.a_eq_one_add_three_mul_threeLocal hn
  have hv0 : v ≠ 0 := fun h => hv3 (h ▸ dvd_zero 3)
  have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast hv0
  have h3kQ : (3 : ℚ) ^ k ≠ 0 := by positivity
  have ha_eq1 : a n = (((v : ℤ) + 3 * u : ℤ) : ℚ) / (v : ℚ) := by
    rw [ha_loc, hq]
    push_cast
    field_simp
  have ha_eq2 : a n = (2 * z : ℚ) / (3 : ℚ) ^ k := by
    have : a n = 2 * (a n / 2) := by ring
    rw [this, hz_eq]
    ring
  have hcrossQ : (((v : ℤ) + 3 * u : ℤ) : ℚ) * (3 : ℚ) ^ k = (2 * z : ℚ) * (v : ℚ) := by
    have h := ha_eq1.symm.trans ha_eq2
    rwa [div_eq_div_iff hvQ h3kQ] at h
  have hcross : ((v : ℤ) + 3 * u) * (3 : ℤ) ^ k = 2 * z * (v : ℤ) := by
    exact_mod_cast hcrossQ
  have h3k_dvd_z : (3 : ℤ) ^ k ∣ z := by
    have hcop1 : Nat.Coprime (3 ^ k) (2 * v) := by
      refine Nat.Coprime.pow_left k ?_
      refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ?_
      intro h
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h2 | hv
      · norm_num at h2
      · exact hv3 hv
    have hdvd_nat : 3 ^ k ∣ (2 * v) * z.natAbs := by
      have hna := congrArg Int.natAbs hcross
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
      change ((v : ℤ) + 3 * u).natAbs * 3 ^ k = 2 * z.natAbs * v at hna
      refine ⟨((v : ℤ) + 3 * u).natAbs, ?_⟩
      linarith
    have hdvd_abs : 3 ^ k ∣ z.natAbs := hcop1.dvd_of_dvd_mul_left hdvd_nat
    exact Int.natCast_dvd.mpr hdvd_abs
  rcases h3k_dvd_z with ⟨c, hc⟩
  have ha_2c : a n = 2 * (c : ℚ) := by
    rw [ha_eq2, hc]
    push_cast
    field_simp
  have hc_odd : ¬ (2 ∣ c.natAbs) := by
    intro h2
    have h2z : (2 : ℤ) ∣ z := by
      rw [hc]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h2) _
    omega
  have hc_not3 : ¬ (3 ∣ c.natAbs) := by
    intro h3
    have hcross2 : ((v : ℤ) + 3 * u) * (3 : ℤ) ^ k = (2 * c * (v : ℤ)) * (3 : ℤ) ^ k := by
      rw [hcross, hc]; ring
    have h3k_ne : (3 : ℤ) ^ k ≠ 0 := by positivity
    have heq_v : (v : ℤ) + 3 * u = 2 * c * (v : ℤ) := mul_right_cancel₀ h3k_ne hcross2
    have h3c : (3 : ℤ) ∣ c := Int.natCast_dvd.mpr h3
    have h3v : (3 : ℤ) ∣ (v : ℤ) := by
      have h1 : (3 : ℤ) ∣ 2 * c * (v : ℤ) - 3 * u :=
        dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3c 2) _) (dvd_mul_right 3 u)
      rwa [show 2 * c * (v : ℤ) - 3 * u = (v : ℤ) by linarith] at h1
    exact hv3 (Int.natCast_dvd_natCast.mp h3v)
  let D : ℕ := 2 ^ (m - 1) * 3 ^ m
  have hD_pos : 0 < D := by positivity
  have hcop : Nat.Coprime c.natAbs D := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact Nat.Coprime.pow_right (m - 1)
        (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr hc_odd).symm)
    · exact Nat.Coprime.pow_right m
        (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hc_not3).symm)
  have heval_eq : (Polynomial.bernoulli m).eval (1 / 6 : ℚ) = (c : ℚ) / (D : ℚ) := by
    have ha6 := OMA.Proof_oeis_a069994.a_eq_six_pow_mul_eval hn
    have h6m : (6 : ℚ) ^ m = 2 * (D : ℚ) := by
      dsimp only [D]
      push_cast
      have h2m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
        have hm_eq : m = 1 + (m - 1) := by omega
        conv_lhs => rw [hm_eq, pow_add, pow_one]
      rw [show (6 : ℚ) = 2 * 3 by norm_num, mul_pow, h2m]
      ring
    have h6ne : (6 : ℚ) ^ m ≠ 0 := by positivity
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    apply mul_left_cancel₀ h6ne
    rw [← ha6, ha_2c, h6m]
    field_simp
  rw [heval_eq, OMA.Proof_oeis_a069994.rat_num_of_coprime c D hD_pos hcop, ha_2c]
