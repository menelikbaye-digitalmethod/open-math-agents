import OMAStatements.S_oeis_a391958
import Mathlib

/-!
# A391958: 2-adic valuations of `∏_{k ≤ n} k^(4k - 2n - 1)`

With `v = v₂`, `a(N) = ∑_{k ≤ N} (4k - 2N - 1) v(k) = 4 A(N) - (2N + 1) B(N)`, where
`A(N) = ∑ k v(k)` and `B(N) = ∑ v(k)`. Splitting off the odd terms gives
`B(2N) = N + B(N)` and `A(2N) = N(N+1) + 2 A(N)`. So `B(2^j) = 2^j - 1` and
`B(n 2^m) = n 2^m - n + B(n)`.

* `a(2M) - 2a(M) = 3M + B(M)`, and `B(M) = M - 1` for `M = 2^(n-1)`.
* For `P = n 2^m`, `h = 2^(m-1)` and `1 ≤ j ≤ h`, `v(P + j) = v(j)`. Splitting the sum at `P` gives
  `a(P + h) = a(P) + a(h) - 2h B(P) + 2P B(h)`, and this equals
  `a(P) + a(h) - 2^m (n + B(n))`. Finally `∑_{i ≤ n} v(2i) = n + B(n)`.
-/

namespace OMA.P391958

open OMA.S_oeis_a391958 Finset

/-- `v k = v₂(k)` as an integer. -/
def v (k : ℕ) : ℤ := padicValNat 2 k

def B (N : ℕ) : ℤ := ∑ k ∈ Icc 1 N, v k
def A (N : ℕ) : ℤ := ∑ k ∈ Icc 1 N, (k : ℤ) * v k

lemma padicValRat_prod (s : Finset ℕ) (e : ℕ → ℤ) (hs : ∀ k ∈ s, k ≠ 0) :
    padicValRat 2 (∏ k ∈ s, (k : ℚ) ^ e k) = ∑ k ∈ s, e k * v k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx]
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hs x (mem_insert_self x s)
    have hprod : (∏ k ∈ s, (k : ℚ) ^ e k) ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk =>
        zpow_ne_zero _ (by exact_mod_cast hs k (mem_insert_of_mem hk))
    rw [padicValRat.mul (zpow_ne_zero _ hx0) hprod, padicValRat.zpow, padicValRat.of_nat,
      ih fun k hk => hs k (mem_insert_of_mem hk)]
    rfl

lemma a_eq (n : ℕ) : a n = ∑ k ∈ Icc 1 n, (4 * (k : ℤ) - 2 * n - 1) * v k := by
  unfold a A391956
  exact padicValRat_prod (Icc 1 n) (fun k => 4 * (k : ℤ) - 2 * n - 1)
    (fun k hk => by simp at hk; omega)

lemma a_AB (n : ℕ) : a n = 4 * A n - (2 * n + 1) * B n := by
  rw [a_eq]; unfold A B
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma B_succ (N : ℕ) : B (N + 1) = B N + v (N + 1) := by
  unfold B; rw [sum_Icc_succ_top (by omega)]

lemma A_succ (N : ℕ) : A (N + 1) = A N + ((N : ℤ) + 1) * v (N + 1) := by
  unfold A; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

lemma v_two_mul (m : ℕ) (hm : m ≠ 0) : v (2 * m) = 1 + v m := by
  unfold v; rw [padicValNat.mul (by norm_num) hm]; simp

lemma v_odd (m : ℕ) : v (2 * m + 1) = 0 := by
  unfold v; rw [padicValNat.eq_zero_of_not_dvd (by omega)]; rfl

lemma v_one : v 1 = 0 := by unfold v; simp

lemma B_double (N : ℕ) : B (2 * N) = N + B N := by
  induction N with
  | zero => simp [B]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, B_succ, B_succ, ih, B_succ, v_odd,
      show 2 * N + 1 + 1 = 2 * (N + 1) by ring, v_two_mul _ (by omega)]
    push_cast; ring

lemma A_double (N : ℕ) : A (2 * N) = (N : ℤ) * (N + 1) + 2 * A N := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, A_succ, A_succ, ih, A_succ, v_odd,
      show 2 * N + 1 + 1 = 2 * (N + 1) by ring, v_two_mul _ (by omega)]
    push_cast; ring

lemma B_pow2 (j : ℕ) : B (2 ^ j) = 2 ^ j - 1 := by
  induction j with
  | zero => simp [B, v_one]
  | succ j ih => rw [pow_succ, mul_comm, B_double, ih]; push_cast; ring

lemma B_mul_pow2 (n m : ℕ) : B (n * 2 ^ m) = n * 2 ^ m - n + B n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n * 2 ^ (m + 1) = 2 * (n * 2 ^ m) by ring, B_double, ih]; push_cast; ring

lemma v_shift (n : ℕ) : ∀ m j : ℕ, 1 ≤ j → j < 2 ^ m → v (n * 2 ^ m + j) = v j := by
  intro m
  induction m with
  | zero => intro j h1 h2; simp at h2; omega
  | succ m ih =>
    intro j h1 h2
    rcases Nat.even_or_odd j with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hs1 : 1 ≤ s := by omega
      have hs2 : s < 2 ^ m := by rw [pow_succ] at h2; omega
      rw [show n * 2 ^ (m + 1) + j = 2 * (n * 2 ^ m + s) by rw [hs, pow_succ]; ring,
        show j = 2 * s by omega, v_two_mul _ (by omega), v_two_mul _ (by omega), ih s hs1 hs2]
    · have hd : 2 ∣ n * 2 ^ (m + 1) := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) n
      obtain ⟨t, ht⟩ := hd
      rw [show n * 2 ^ (m + 1) + j = 2 * (t + s) + 1 by omega, hs, v_odd, v_odd]

lemma sum_split (f : ℕ → ℤ) (P : ℕ) : ∀ h : ℕ,
    ∑ k ∈ Icc 1 (P + h), f k = ∑ k ∈ Icc 1 P, f k + ∑ j ∈ Icc 1 h, f (P + j) := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega)]
    ring

theorem main' :
    a 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a (2 ^ n) = 2 * a (2 ^ (n - 1)) + 2 ^ (n + 1) - 1) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      a (n * 2 ^ m + 2 ^ (m - 1)) =
        a (n * 2 ^ m) + a (2 ^ (m - 1)) - 2 ^ m * ∑ i ∈ Finset.Icc 1 n, (A001511 i : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq]; simp [v_one]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, mul_comm, a_AB, a_AB, A_double, B_double, B_pow2]
    push_cast
    ring
  · intro n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set P := n * 2 ^ (k + 1) with hP
    set h := 2 ^ k with hh
    have hsplit := sum_split (fun i => (4 * (i : ℤ) - 2 * ((P + h : ℕ) : ℤ) - 1) * v i) P h
    have e1 : ∑ i ∈ Icc 1 P, (4 * (i : ℤ) - 2 * ((P + h : ℕ) : ℤ) - 1) * v i =
        a P - 2 * h * B P := by
      rw [a_eq]; unfold B
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    have e2 : ∑ j ∈ Icc 1 h, (4 * ((P + j : ℕ) : ℤ) - 2 * ((P + h : ℕ) : ℤ) - 1) * v (P + j) =
        a h + 2 * P * B h := by
      rw [a_eq]; unfold B
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      have hv : v (P + j) = v j := by
        rw [hP]
        apply v_shift n (k + 1) j hj.1
        rw [pow_succ]; omega
      rw [hv]; push_cast; ring
    have hA : ∑ i ∈ Icc 1 n, (A001511 i : ℤ) = n + B n := by
      unfold B
      rw [show (n : ℤ) = ∑ _i ∈ Icc 1 n, (1 : ℤ) by simp, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_Icc] at hi
      unfold A001511
      have := v_two_mul i (by omega)
      unfold v at this
      rw [this]; rfl
    rw [a_eq (P + h)]
    rw [hsplit, e1, e2, hA, B_mul_pow2, hh, B_pow2]
    have hP' : ((P : ℕ) : ℤ) = (n : ℤ) * 2 ^ k * 2 := by rw [hP]; push_cast; ring
    rw [hP']
    push_cast
    rw [pow_succ]
    ring

end OMA.P391958

theorem OMA.solution : type_of% @OMA.S_oeis_a391958.main := OMA.P391958.main'
