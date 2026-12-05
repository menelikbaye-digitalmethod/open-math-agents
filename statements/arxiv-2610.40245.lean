import Mathlib

/-!
# Counting sums in `S_m + S_n` for the index sets `S_k = {0} ∪ {2, …, k}`

Source: https://arxiv.org/abs/2610.40245, Lemma 3.6 (Krishnendu Kar, "Skein reduction and
stabilization for the odd Khovanov spectra of T(2,m)⊔T(2,n)")

For `k ≥ 0` let `S_k = {0} ∪ {2, …, k}`, the set of integers `0 ≤ i ≤ k` with `i ≠ 1`, and let
`P_{m,n}(t)` be the number of pairs `(i₁, i₂) ∈ S_m × S_n` with `i₁ + i₂ = t`. The lemma says:

* every sum `i₁ + i₂` with `(i₁, i₂) ∈ S_m × S_n` is `0` or lies in `[2, m + n]`;
* consequently `P_{m,n}(t) = 0` for `t ≤ -1`, for `t = 1` and for `t ≥ m + n + 1`;
* if `m, n ≥ t`, then `P_{m,n}(t)` is the number of pairs of nonnegative integers, neither
  equal to `1`, with sum `t`, and it equals `1`, `0`, `2` for `t = 0, 1, 2` and `t - 1` for
  `t ≥ 3`.

Modelling notes: `m, n` are natural numbers and `t` is an integer, as in the paper (which
allows negative `t`); no lower bound on `m, n` is assumed, since the lemma does not use the
paper's standing assumption `m, n ≥ 2`. The unbounded count is a `Set.ncard`. This is the
elementary counting lemma of the paper; nothing about Khovanov spectra is stated here.
-/

namespace OMA.S_arxiv_2610_40245

/-- The index set `S_k = {0} ∪ {2, …, k}` as a finite set of integers. -/
noncomputable def S (k : ℕ) : Finset ℤ := (Finset.Icc (0 : ℤ) (k : ℤ)).erase 1

/-- `P m n t` is the number of pairs `(i₁, i₂) ∈ S_m × S_n` with `i₁ + i₂ = t`. -/
noncomputable def P (m n : ℕ) (t : ℤ) : ℕ := ((S m ×ˢ S n).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)).card

/-- Lemma 3.6: support of `P_{m,n}` and its values in the stable range `m, n ≥ t`. -/
theorem main :
    (∀ (m n : ℕ) (i₁ i₂ : ℤ), i₁ ∈ S m → i₂ ∈ S n →
      i₁ + i₂ = 0 ∨ (2 ≤ i₁ + i₂ ∧ i₁ + i₂ ≤ (m : ℤ) + n)) ∧
    (∀ (m n : ℕ) (t : ℤ), t ≤ -1 ∨ t = 1 ∨ (m : ℤ) + n + 1 ≤ t → P m n t = 0) ∧
    (∀ (m n : ℕ) (t : ℤ), t ≤ m → t ≤ n →
      P m n t = Set.ncard {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 ≠ 1 ∧ 0 ≤ p.2 ∧ p.2 ≠ 1 ∧ p.1 + p.2 = t} ∧
      (t = 0 → P m n t = 1) ∧ (t = 1 → P m n t = 0) ∧ (t = 2 → P m n t = 2) ∧
      (3 ≤ t → (P m n t : ℤ) = t - 1)) := by
  sorry

end OMA.S_arxiv_2610_40245
