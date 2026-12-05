import Mathlib

/-!
# Dumont permutations of the fourth kind avoiding 1234 or 1324

Source: arXiv:2002.12189 (Alexander Burstein, Opel Jones), Enumeration of Dumont permutations
avoiding certain four-letter patterns, Theorems 3.1 and 3.7.
Credit: @marcusbuffett

Positions and values are `0, …, 2n - 1` here; in the paper's `1`-based numbering, position `i`
and value `π i` become `i + 1` and `π i + 1`. A permutation `π` of size `2n` is a Dumont
permutation of the fourth kind when every deficiency is an even value at an even position: if
`π i < i` then `i + 1` and `π i + 1` are both even.

A permutation contains a pattern `p` of length `4` when some four positions `f 0 < f 1 < f 2 <
f 3` carry values in the same relative order as `p`.

Theorem 3.1: for `n ≥ 4` no Dumont permutation of the fourth kind of size `2n` avoids `1234`.
Theorem 3.7: for `n ≥ 0` exactly `n² - n + 1` of them avoid `1324`.
-/

namespace OMA.S_arxiv_2002_12189

/-- `π` is a Dumont permutation of the fourth kind: each deficiency `π i < i` has `i + 1` and
`π i + 1` even (the paper's positions and values are `1`-based). -/
def IsDumont4 {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, π i < i → Even (i.val + 1) ∧ Even ((π i).val + 1)

/-- `π` contains the pattern `p` of length `4`. -/
def Contains {m : ℕ} (π : Equiv.Perm (Fin m)) (p : Fin 4 → ℕ) : Prop :=
  ∃ f : Fin 4 → Fin m, StrictMono f ∧ ∀ a b, π (f a) < π (f b) ↔ p a < p b

/-- arXiv:2002.12189, Theorems 3.1 and 3.7: no Dumont permutation of the fourth kind of size
`2n` with `n ≥ 4` avoids `1234`, and exactly `n² - n + 1` of size `2n` avoid `1324`. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      {π : Equiv.Perm (Fin (2 * n)) | IsDumont4 π ∧ ¬ Contains π ![0, 1, 2, 3]}.ncard = 0) ∧
    (∀ n : ℕ,
      {π : Equiv.Perm (Fin (2 * n)) | IsDumont4 π ∧ ¬ Contains π ![0, 2, 1, 3]}.ncard =
        n ^ 2 - n + 1) := by
  sorry

end OMA.S_arxiv_2002_12189
