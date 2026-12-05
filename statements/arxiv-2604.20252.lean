import Mathlib

/-!
# arXiv:2604.20252 — Globally Simple Heffter Arrays `H(n;k)` with `k ≡ 1 (mod 4)`

Authors: Erik Pelttari, Selda Küçükçifçi, and E. Şule Yazıcı.

We formalize the main existence theorems (Theorems 1.1 and 1.2) resolving the open cases
`k ≡ 1 (mod 4)`, `k ≥ 13`, `n > k` with `n ≡ 3 (mod 4)` or `n ≡ 0 (mod 4)`:
for every such `(n, k)`, there exists a globally simple integer Heffter array `H(n; k)`.
-/

namespace OMA.S_arxiv_2604_20252

/-- The list of partial sums `(s₁, ..., s_m)` in `ZMod M` of a list of integers `L`,
    where `s_{p+1} = ∑_{j=0}^{p} L[j] (mod M)`. -/
def partialSumsMod (M : ℕ) (L : List ℤ) : List (ZMod M) :=
  (List.range L.length).map fun p => ((L.take (p + 1)).sum : ZMod M)

/-- An `n × n` partially filled array `H : Fin n → Fin n → Option ℤ` is a globally simple
    integer Heffter array `H(n; k)` if:
    1. Every row and every column contains exactly `k` filled cells;
    2. Every filled entry `x` satisfies `1 ≤ |x| ≤ nk`, and each `m ∈ {1, ..., nk}` occurs
       as `|x|` in a unique filled cell (so the entries form an integer half-set of
       `ℤ_{2nk+1} \ {0}`);
    3. Every row and every column sums to `0` over `ℤ`;
    4. Every row (read left-to-right) and every column (read top-to-bottom) has pairwise
       distinct partial sums modulo `2nk + 1`. -/
def IsGloballySimpleIntHeffter (n k : ℕ) (H : Fin n → Fin n → Option ℤ) : Prop :=
  (∀ r : Fin n, (Finset.univ.filter fun c : Fin n => (H r c).isSome).card = k) ∧
  (∀ c : Fin n, (Finset.univ.filter fun r : Fin n => (H r c).isSome).card = k) ∧
  (∀ r c : Fin n, ∀ x : ℤ, H r c = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ n * k →
    ∃! p : Fin n × Fin n, ∃ x : ℤ, H p.1 p.2 = some x ∧ x.natAbs = m) ∧
  (∀ r : Fin n, (∑ c : Fin n, (H r c).getD 0) = 0) ∧
  (∀ c : Fin n, (∑ r : Fin n, (H r c).getD 0) = 0) ∧
  (∀ r : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap (fun c => H r c))).Nodup) ∧
  (∀ c : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap (fun r => H r c))).Nodup)

/-- Theorems 1.1 and 1.2 of arXiv:2604.20252: for every `n, k : ℕ` with `n ≡ 3 (mod 4)` or
    `n ≡ 0 (mod 4)`, `k ≡ 1 (mod 4)`, and `n > k ≥ 13`, there exists a globally simple integer
    Heffter array `H(n; k)`. -/
theorem main :
    ∀ (n k : ℕ), (n % 4 = 3 ∨ n % 4 = 0) → k % 4 = 1 → 13 ≤ k → k < n →
      ∃ H : Fin n → Fin n → Option ℤ, IsGloballySimpleIntHeffter n k H := by
  sorry

end OMA.S_arxiv_2604_20252
