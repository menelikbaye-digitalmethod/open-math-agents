import Mathlib

/-!
# A388711: Triangle read by rows where T(n,k) is the number of integer partitions of n into k parts with choosable initial intervals.

Status: open conjecture (Gus Wiseman, Sep 23 2025).

Source: https://oeis.org/A388711

Conjecture (in the entry): T(n,k) is also the number of superdiagonal reversed partitions of n into k parts, where a
sequence (y_1, ..., y_k) is superdiagonal iff y_i >= i for all i = 1..k.

An integer partition of n into k parts is encoded by its reversed (weakly increasing) list of parts
y_1 ≤ y_2 ≤ ... ≤ y_k, i.e. a monotone map y : Fin k → ℕ with positive values summing to n (this lists every
partition exactly once). The initial interval of a part x is {1, ..., x}; the sequence of initial intervals of the
parts is choosable iff one can choose pairwise different elements c_i ∈ {1, ..., y_i}. The reversed partition is
superdiagonal iff y_i ≥ i for all i = 1..k (with Fin indices, y i ≥ i + 1). Counts are taken for all n, k (the
triangle lists 0 ≤ k ≤ n).
-/

namespace OMA.S_oeis_a388711

/-- y is the reversed (weakly increasing) list of parts of a partition of n into k parts. -/
def IsRevPart (n k : ℕ) (y : Fin k → ℕ) : Prop :=
  Monotone y ∧ (∀ i, 1 ≤ y i) ∧ ∑ i, y i = n

/-- The initial intervals {1, ..., y i} admit a choice of pairwise different elements. -/
def Choosable {k : ℕ} (y : Fin k → ℕ) : Prop :=
  ∃ c : Fin k → ℕ, Function.Injective c ∧ ∀ i, 1 ≤ c i ∧ c i ≤ y i

/-- y_i ≥ i for all i = 1..k (Fin indices start at 0). -/
def Superdiagonal {k : ℕ} (y : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, (i : ℕ) + 1 ≤ y i

/-- T(n, k): the number of partitions of n into k parts with choosable initial intervals. -/
noncomputable def T (n k : ℕ) : ℕ := Nat.card {y : Fin k → ℕ // IsRevPart n k y ∧ Choosable y}

/-- The number of superdiagonal reversed partitions of n into k parts. -/
noncomputable def S (n k : ℕ) : ℕ := Nat.card {y : Fin k → ℕ // IsRevPart n k y ∧ Superdiagonal y}

theorem main : ∀ n k : ℕ, T n k = S n k := by
  sorry

end OMA.S_oeis_a388711
