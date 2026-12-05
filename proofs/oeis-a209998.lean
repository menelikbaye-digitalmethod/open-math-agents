import OMAStatements.S_oeis_a209998
import Mathlib

/-!
OEIS A209998. Write `u_m, v_m` for the coefficient functions `uv m`. Both have degree `m` with top
coefficient `3^m`, and the coefficients of degree `m - 1` satisfy, for `m ≥ 1`,
`9 u_m(m-1) = (2m+1) 3^m` and `9 v_m(m-1) = 2(m+2) 3^m` (induction:
`u_{m+1}(m) = u_m(m-1) + 2 v_m(m-1)`, `v_{m+1}(m) = u_{m+1}(m) + 3^m`).
On the other side `S(j) = ∑_{k=0}^{3^j} gcd(k, 3^j)` satisfies `S(j+1) = 3 S(j) + 2·3^j` (split `k`
by its residue mod 3), so `3 S(j) = 2(j+3) 3^j`. With `n = m + 1`, `T n (n-2) = v_m(m-1)` and
`A199923(n-1) = S(m-1)`, and both are `2(m+2) 3^m / 9`.
-/

namespace OMA.A209998

open OMA.S_oeis_a209998

lemma high (m : ℕ) : ∀ k, m < k → (uv m).1 k = 0 ∧ (uv m).2 k = 0 := by
  induction m with
  | zero =>
    intro k hk
    simp [uv, show k ≠ 0 by omega]
  | succ m ih =>
    intro k hk
    have h1 := ih (k - 1) (by omega)
    have h2 := ih k (by omega)
    simp only [uv, show k ≠ 0 by omega, if_false]
    omega

lemma top (m : ℕ) : (uv m).1 m = 3 ^ m ∧ (uv m).2 m = 3 ^ m := by
  induction m with
  | zero => simp [uv]
  | succ m ih =>
    have h2 := (high m (m + 1) (by omega)).1
    simp only [uv, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, h2, add_zero, ih.1, ih.2]
    constructor <;> ring

lemma sub (m : ℕ) (hm : 1 ≤ m) :
    9 * (uv m).1 (m - 1) = (2 * m + 1) * 3 ^ m ∧ 9 * (uv m).2 (m - 1) = 2 * (m + 2) * 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    obtain ⟨hU, hV⟩ := ih
    have hu : (uv (m + 1)).1 m = (uv m).1 (m - 1) + 2 * (uv m).2 (m - 1) := by
      simp only [uv, show m ≠ 0 by omega, if_false]
    have hv : (uv (m + 1)).2 m = (uv (m + 1)).1 m + 3 ^ m := by
      simp only [uv, show m ≠ 0 by omega, if_false, (top m).1]
    simp only [Nat.add_sub_cancel]
    rw [hv, hu]
    zify at hU hV ⊢
    constructor
    · linear_combination hU + 2 * hV
    · linear_combination hU + 2 * hV

lemma split (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range (3 * N + 1), f k =
      ∑ k ∈ Finset.range (N + 1), f (3 * k) +
        ∑ k ∈ Finset.range N, (f (3 * k + 1) + f (3 * k + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) + 1 = 3 * N + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => f (3 * k)) (N + 1),
      Finset.sum_range_succ (fun k => f (3 * k + 1) + f (3 * k + 2)) N]
    rw [show 3 * N + 1 + 1 = 3 * N + 2 by ring, show 3 * N + 2 + 1 = 3 * (N + 1) by ring]
    ring

lemma cop (k j : ℕ) (r : ℕ) (hr : r = 1 ∨ r = 2) : Nat.gcd (3 * k + r) (3 ^ j) = 1 := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

lemma gsum (j : ℕ) :
    3 * ∑ k ∈ Finset.range (3 ^ j + 1), Nat.gcd k (3 ^ j) = 2 * (j + 3) * 3 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3 ^ (j + 1) = 3 * 3 ^ j by ring, split]
    have e1 : ∀ k ∈ Finset.range (3 ^ j + 1), Nat.gcd (3 * k) (3 * 3 ^ j) = 3 * Nat.gcd k (3 ^ j) :=
      fun k _ => Nat.gcd_mul_left 3 k (3 ^ j)
    have e2 : ∀ k ∈ Finset.range (3 ^ j),
        Nat.gcd (3 * k + 1) (3 * 3 ^ j) + Nat.gcd (3 * k + 2) (3 * 3 ^ j) = 2 := by
      intro k _
      rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring, cop k (j + 1) 1 (Or.inl rfl),
        cop k (j + 1) 2 (Or.inr rfl)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have : 3 * (3 * ∑ k ∈ Finset.range (3 ^ j + 1), Nat.gcd k (3 ^ j)) =
        3 * (2 * (j + 3) * 3 ^ j) := by rw [ih]
    nlinarith

end OMA.A209998

open OMA.S_oeis_a209998 OMA.A209998 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209998.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  unfold T A199923
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega, if_neg (by omega)]
  have hV := (sub m hm).2
  have hS := gsum (m - 1)
  have h3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hm2 : ((m - 1 : ℕ) + 3) = m + 2 := by omega
  rw [hm2] at hS
  rw [h3] at hV
  nlinarith
