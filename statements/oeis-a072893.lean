import Mathlib

/-!
# OEIS A072893: a parity-dependent averaging/difference recurrence

Source: https://oeis.org/A072893 (OEIS Foundation, CC BY-SA 4.0).
Credit: @koolkao

Entry (Benoit Cloitre), offset 1: Let c(k) be defined as follows: c(1)=1, c(2)=x, c(k+2) = c(k+1)/2 + c(k)/2 if
c(k+1) and c(k) have the same parity; c(k+2) = c(k+1) - c(k) otherwise. Sequence gives values of x such that
c(k)=1 for any k large enough.
Comment: Conjectures: (1) Lim n ->infinity a(n)/n = C = 3.5.... (2) For any n > 2, a(n+1)-a(n) = 2, 3, 5, 7, 8
or 10 only. (3) If x is not in this sequence, for k large enough, c(k)= -1 or c(k) reaches one of the two cycles
{3, 1, 2, -1} or {0, -1, 1, 0, 1, -1}.

Formalization notes.
* The recurrence is formalized exactly as in the entry's name (and its worked example for x = 6:
  c(3..15) = 5, -1, 2, 3, 1, 2, 1, -1, 0, 1, 1, 1, 1). `step` maps the pair (c(k), c(k+1)) to (c(k+1), c(k+2));
  when c(k) and c(k+1) have the same parity their sum is even and c(k+2) = (c(k) + c(k+1)) / 2 exactly.
  `c x k` is c(k) for k >= 1 (`c x 1 = 1`, `c x 2 = x`).
* The entry's data list is not consistent with its name: for x = 3 the name's recurrence gives the cycle
  1, 3, 2, -1, -3, -2, 1, 3, ..., so 3 is not a term, while the data list starts 1, 2, 3, 6, 8, 11, ...
  We follow the definition in the name, which the worked example also follows.
* `InSeq x` says x >= 1 and c(k) = 1 for every large k; `a n` is the n-th such x (counted from 1). The data list
  contains only positive values, so x ranges over positive integers.
* `main` is the conjunction of the three numbered conjectures. (1): a(n)/n tends to a real C whose decimal
  expansion starts 3.5 (C in [35/10, 36/10)). (2): every gap a(n+1) - a(n) with n > 2 lies in {2, 3, 5, 7, 8, 10}
  (the listed differences are examples, not part of the claim). (3): for every positive x not in the sequence,
  from some K on, either c(k) = -1 for all k >= K, or c(K), c(K+1), ... runs through the cycle 3, 1, 2, -1, or
  through the cycle 0, -1, 1, 0, 1, -1 (from some starting point in it, which is absorbed into K).
-/

namespace OMA.S_oeis_a072893

open Filter Topology

/-- One step of the recurrence on consecutive pairs (c(k), c(k+1)) ↦ (c(k+1), c(k+2)). -/
def step (p : ℤ × ℤ) : ℤ × ℤ :=
  if (p.1 - p.2) % 2 = 0 then (p.2, (p.1 + p.2) / 2) else (p.2, p.2 - p.1)

/-- c(k) for the starting value x (meaningful for k >= 1): c(1) = 1, c(2) = x. -/
def c (x : ℤ) (k : ℕ) : ℤ := (step^[k - 1] (1, x)).1

/-- x is a term: x >= 1 and c(k) = 1 for all large k. -/
def InSeq (x : ℤ) : Prop := 1 ≤ x ∧ ∀ᶠ k in atTop, c x k = 1

/-- A072893(n), n >= 1: the n-th term. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m : ℕ => InSeq (m : ℤ)) (n - 1)

/-- Cloitre's three conjectures. -/
theorem main :
    (∃ C : ℝ, (35 : ℝ) / 10 ≤ C ∧ C < (36 : ℝ) / 10 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 C)) ∧
    (∀ n : ℕ, 2 < n → a (n + 1) - a n ∈ ({2, 3, 5, 7, 8, 10} : Finset ℕ)) ∧
    (∀ x : ℤ, 1 ≤ x → ¬ InSeq x → ∃ K : ℕ,
      (∀ k, K ≤ k → c x k = -1) ∨
      (∀ j : ℕ, c x (K + j) = [3, 1, 2, -1][j % 4]'(Nat.mod_lt _ (by decide))) ∨
      (∀ j : ℕ, c x (K + j) = [0, -1, 1, 0, 1, -1][j % 6]'(Nat.mod_lt _ (by decide)))) := by
  sorry

end OMA.S_oeis_a072893
