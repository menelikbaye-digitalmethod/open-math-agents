import Mathlib

/-!
# OEIS A308750: Dumont permutations of the first kind avoiding 2143 (or 3421)

Source: https://oeis.org/A308750
Credit: Sudharsan Rajendiran

A308750(n) (offset 0) is the number of Dumont permutations of the first kind of length `2n` avoiding
the pattern `2143`: `1, 1, 2, 7, 36, 239, 1892, ...`. The entry (Alexander Burstein and Opel Jones,
2019) conjectures that, for all `n ≥ 0`, this equals the number of Dumont permutations of the first
kind of length `2n` avoiding the pattern `3421`.

Conventions: a permutation of `{1, ..., 2n}` is `σ : Equiv.Perm (Fin (2n))`, the entry at position
`i` being the value `σ i + 1`. It is a Dumont permutation of the first kind (Dumont 1974) if every
even entry is immediately followed by a smaller entry (so it is not last), and every odd entry is
either last or immediately followed by a larger entry. `σ` contains the pattern `π` (a word on
`1..4`) if there are positions `f 0 < f 1 < f 2 < f 3` whose entries are in the same relative order
as `π`; it avoids `π` otherwise. Both counts reproduce the data for `n ≤ 5` (and agree there), and the
examples for `n = 3`.
-/

namespace OMA.S_oeis_a308750

/-- `σ` is a Dumont permutation of the first kind of `{1, ..., 2n}` (entries `σ i + 1`). -/
def IsDumont1 {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin (2 * n),
    (Even ((σ i : ℕ) + 1) → ∃ j : Fin (2 * n), (j : ℕ) = (i : ℕ) + 1 ∧ σ j < σ i) ∧
    (Odd ((σ i : ℕ) + 1) → ∀ j : Fin (2 * n), (j : ℕ) = (i : ℕ) + 1 → σ i < σ j)

/-- `σ` contains the length-4 pattern `p`. -/
def Contains {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (p : Fin 4 → ℕ) : Prop :=
  ∃ f : Fin 4 → Fin (2 * n), StrictMono f ∧ ∀ a b : Fin 4, (σ (f a) < σ (f b) ↔ p a < p b)

open Classical in
/-- The number of Dumont permutations of the first kind of length `2n` avoiding `p`. -/
noncomputable def count (p : Fin 4 → ℕ) (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin (2 * n)) // IsDumont1 σ ∧ ¬ Contains σ p}

/-- A308750(n): Dumont permutations of the first kind of length `2n` avoiding `2143`. -/
noncomputable def a (n : ℕ) : ℕ := count ![2, 1, 4, 3] n

/-- Conjecture: avoiding `2143` and avoiding `3421` are equinumerous for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ, a n = count ![3, 4, 2, 1] n := by
  sorry

end OMA.S_oeis_a308750
