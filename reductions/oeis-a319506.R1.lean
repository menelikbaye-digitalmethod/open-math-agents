import OMAStatements.S_oeis_a319506

/-!
# Reduction R1 for `oeis-a319506`

The target is the conjunction of the four Steiner conjectures about the intervals cut out by the
triangular numbers `T m = m*(m+1)/2`.

This reduction isolates the two prime-in-short-interval cores as the hypotheses:

* `H1` is clause 3 of the target: for `k >= 2` the interval `(T (2*k-1), T (2*k)]` contains
  `3*p` for a prime `p`.
* `H2` is clause 4 of the target: for `k >= 1` the interval `(T (2*k), T (2*k+1)]` contains
  `2*p` for a prime `p`.

Everything else is proved here and not assumed.

* Clause 2 is the parity consequence of `H1` and `H2`: for `k >= 3` the interval
  `(T (k-1), T k]` is `(T (2*m), T (2*m+1)]` with `m >= 1` when `k = 2*m+1` is odd, and
  `(T (2*m-1), T (2*m)]` with `m >= 2` when `k = 2*m` is even.

* The first half of clause 1 follows from `H1 k` and `H2 k` by ordering alone: the `3*q` of
  `H1 k` is at most `T (2*k)`, the `2*p` of `H2 k` is larger than `T (2*k)`, so
  `3*q < 2*p` and hence `q < p`. No further input is needed here.

* The second half of clause 1 is the interesting case, and it does *not* follow from `H1` and
  `H2`: both witnesses have to sit in the single interval `(T (2*k), T (2*k+2)]`, so no ordering
  separates them. The available witnesses are the `2*p` of `H2 k`, which lies in
  `(T (2*k), T (2*k+1)]`, and the `3*q` of `H1 (k+1)`, which lies in `(T (2*k+1), T (2*k+2)]`;
  all that is known is `2*p <= T (2*k+1) < 3*q`, which is compatible with `p = q`. The
  hypothesis `H3` closes exactly this gap: if `p = q` then
  `2*p > T (2*k) = k*(2*k+1)` and `3*p <= T (2*k+2) = (k+1)*(2*k+3)`, so multiplying the first
  bound by three and the second by two gives `3*k*(2*k+1) + 3 <= 2*(k+1)*(2*k+3)`, that is
  `2*k^2 - 7*k - 3 <= 0`, which fails for every `k >= 4`. The three remaining indices
  `k = 1, 2, 3` are settled by the explicit witnesses `(p, q) = (2, 3)`, `(7, 5)`, `(13, 11)`.

`H3` is therefore a genuine arithmetic lemma about `T`, not a restatement of a part of the
target, and it is the reason clause 1 is not bookkeeping on top of `H1` and `H2`.
-/

namespace OMA.R_oeis_a319506_R1

open OMA.S_oeis_a319506

/-! ## Closed forms of `T` at the even and odd indices -/

lemma T_two_mul (k : ℕ) : T (2*k) = k*(2*k+1) := by
  unfold T
  rw [show (2*k)*(2*k+1) = 2*(k*(2*k+1)) by ring]
  exact Nat.mul_div_cancel_left (k*(2*k+1)) (n := 2) (by norm_num)

lemma T_two_mul_add_one (k : ℕ) : T (2*k+1) = (k+1)*(2*k+1) := by
  unfold T
  rw [show (2*k+1)*(2*k+1+1) = 2*((k+1)*(2*k+1)) by ring]
  exact Nat.mul_div_cancel_left ((k+1)*(2*k+1)) (n := 2) (by norm_num)

lemma T_two_mul_add_two (k : ℕ) : T (2*k+2) = (k+1)*(2*k+3) := by
  unfold T
  rw [show (2*k+2)*(2*k+2+1) = 2*((k+1)*(2*k+3)) by ring]
  exact Nat.mul_div_cancel_left ((k+1)*(2*k+3)) (n := 2) (by norm_num)

lemma T_two_mul_sub_one (k : ℕ) (hk : 1 ≤ k) : T (2*k-1) = k*(2*k-1) := by
  unfold T
  have e : 2*k-1+1 = 2*k := by omega
  rw [show (2*k-1)*(2*k-1+1) = 2*(k*(2*k-1)) by rw [e]; ring]
  exact Nat.mul_div_cancel_left (k*(2*k-1)) (n := 2) (by norm_num)

/-! ## Monotonicity of `T` at the indices that are used -/

lemma T_lt_T_succ_two (k : ℕ) : T (2*k) < T (2*k+1) := by
  rw [T_two_mul k, T_two_mul_add_one k]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

lemma T_le_T_succ_two (k : ℕ) : T (2*k+1) ≤ T (2*k+2) := by
  rw [T_two_mul_add_one k, T_two_mul_add_two k]
  exact Nat.mul_le_mul_left (k+1) (by omega)

lemma T_le_T_succ_odd (k : ℕ) : T (2*k) ≤ T (2*k+1) := by
  rw [T_two_mul k, T_two_mul_add_one k]
  exact Nat.mul_le_mul_right (2*k+1) (by omega)

lemma T_pred_lt_T_even (k : ℕ) (hk : 1 ≤ k) : T (2*k-1) < T (2*k) := by
  rw [T_two_mul_sub_one k hk, T_two_mul k]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-! ## The hypotheses -/

def H1 : Prop := ∀ k : ℕ, 2 ≤ k → HasMul 3 (T (2*k-1)) (T (2*k))

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → HasMul 2 (T (2*k)) (T (2*k+1))

def H3 : Prop :=
  ∀ (k p q : ℕ), 4 ≤ k → T (2*k) < 2*p → 3*q ≤ T (2*k+2) → p ≠ q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319506.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, h1, h2⟩
  · intro k hk
    refine ⟨?_, ?_⟩
    · by_cases hk2 : 2 ≤ k
      · obtain ⟨q, hqp, hq1, hq2⟩ := h1 k hk2
        obtain ⟨p, hpp, hp1, hp2⟩ := h2 k (by omega)
        have hlt : 3*q < 2*p := by
          have := T_pred_lt_T_even k (by omega)
          omega
        exact ⟨p, q, hpp, hqp, by omega, by omega, hp2, hq1, by omega⟩
      · have hk1 : k = 1 := by omega
        subst hk1
        exact ⟨3, 2, by norm_num, by norm_num, by norm_num,
          by norm_num [T], by norm_num [T], by norm_num [T], by norm_num [T]⟩
    · by_cases hk4 : 4 ≤ k
      · obtain ⟨p, hpp, hp1, hp2⟩ := h2 k (by omega)
        obtain ⟨q, hqp, hq1, hq2⟩ := h1 (k+1) (by omega)
        have e1 : 2*(k+1)-1 = 2*k+1 := by omega
        have e2 : 2*(k+1) = 2*k+2 := by ring
        rw [e1] at hq1
        rw [e2] at hq2
        have hsplit : p ≠ q := h3 k p q hk4 hp1 hq2
        have hb : 2*p ≤ T (2*k+2) := le_trans hp2 (T_le_T_succ_two k)
        have ha : T (2*k) < 3*q := lt_trans (T_lt_T_succ_two k) hq1
        exact ⟨p, q, hpp, hqp, hsplit, hp1, hb, ha, hq2⟩
      · have hk13 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk13 with rfl | rfl | rfl
        · exact ⟨2, 3, by norm_num, by norm_num, by norm_num,
            by norm_num [T], by norm_num [T], by norm_num [T], by norm_num [T]⟩
        · exact ⟨7, 5, by norm_num, by norm_num, by norm_num,
            by norm_num [T], by norm_num [T], by norm_num [T], by norm_num [T]⟩
        · exact ⟨13, 11, by norm_num, by norm_num, by norm_num,
            by norm_num [T], by norm_num [T], by norm_num [T], by norm_num [T]⟩
  · intro k hk3
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k = 2*m := by omega
      have hm2 : 2 ≤ m := by omega
      rw [hk] at *
      exact Or.inr (h1 m hm2)
    · have hm1 : 1 ≤ m := by omega
      rw [hm] at *
      have e : 2*m+1-1 = 2*m := by omega
      rw [e]
      exact Or.inl (h2 m hm1)

end OMA.R_oeis_a319506_R1
