import Mathlib

/-!
# OEIS A307786: Valid hook configurations of 312-avoiding permutations and Motzkin intervals

OEIS entry A307786:
- Name: Number of valid hook configurations of 312-avoiding permutations of [n].
- Offset: 0, 3
- Data: 1, 1, 2, 5, 14, 44, 148, 528, 1972, 7647, 30605, 125801, 529131, ...
- Comment: The class of a Motzkin path is the set of indices i such that the i-th
  non-down step is an east step. For n > 0, a(n) is the number of pairs (P, Q) of
  Motzkin paths such that P and Q have the same class and P lies below or is equal to Q.
- Conjecture: This sequence is the binomial transform of A151347.

OEIS entry A151347:
- Name: Number of walks within N^2 (the first quadrant of Z^2) starting and ending at
  (0, 0) and consisting of n steps taken from {(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1)}.
- Offset: 0, 5
- Data: 1, 0, 1, 1, 3, 8, 19, 65, 177, 611, 1928, 6648, 22928, ...

Note on indexing:
For every n >= 0, both the number of valid hook configurations of 312-avoiding
permutations of Fin (n + 1) and the number of pairs (P, Q) of Motzkin paths of
length n with the same class and P <= Q equal the n-th term of A307786
(1, 1, 2, 5, 14, 44, 148, 528, ... for n = 0, 1, 2, 3, 4, 5, 6, 7, ...),
and equal the binomial transform of A151347 at n.
-/

namespace OMA.S_oeis_a307786

/-- The five allowed steps for OEIS A151347. -/
def stepSet151347 : Finset (ℤ × ℤ) :=
  {(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1)}

/-- The x-coordinate after the first k steps of a lattice walk. -/
def walkX {n : ℕ} (w : Fin n → ℤ × ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (w i).1 else 0

/-- The y-coordinate after the first k steps of a lattice walk. -/
def walkY {n : ℕ} (w : Fin n → ℤ × ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (w i).2 else 0

/-- A walk of length n using steps in stepSet151347 staying in the first quadrant
and returning to (0, 0). -/
def IsValidWalk151347 (n : ℕ) (w : Fin n → stepSet151347) : Prop :=
  (∀ k ≤ n, 0 ≤ walkX (fun i => (w i).val) k ∧ 0 ≤ walkY (fun i => (w i).val) k) ∧
  walkX (fun i => (w i).val) n = 0 ∧ walkY (fun i => (w i).val) n = 0

/-- OEIS A151347(n): number of walks in N^2 from (0, 0) to (0, 0) of length n with steps
in {(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1)}. -/
noncomputable def a151347 (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → stepSet151347 // IsValidWalk151347 n w}

/-- The three step heights of a Motzkin path: up (1), east (0), down (-1). -/
def motzkinSteps : Finset ℤ := {1, 0, -1}

/-- The height after the first k steps of a Motzkin path. -/
def motzkinHeight {n : ℕ} (p : Fin n → motzkinSteps) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (p i).val else 0

/-- Predicate that a length-n sequence of steps in {1, 0, -1} is a Motzkin path. -/
def IsMotzkinPath (n : ℕ) (p : Fin n → motzkinSteps) : Prop :=
  (∀ k ≤ n, 0 ≤ motzkinHeight p k) ∧ motzkinHeight p n = 0

/-- The sequence of non-down steps (values in {1, 0}) of a Motzkin path.
Two Motzkin paths of the same length have the same class (set of indices where the
i-th non-down step is an east step) if and only if they have the same non-down list. -/
def motzkinNonDownList {n : ℕ} (p : Fin n → motzkinSteps) : List ℤ :=
  (List.ofFn (fun i => (p i).val)).filter (· ≠ -1)

/-- Pointwise comparison P <= Q between two Motzkin paths of length n. -/
def MotzkinBelowEq {n : ℕ} (p q : Fin n → motzkinSteps) : Prop :=
  ∀ k ≤ n, motzkinHeight p k ≤ motzkinHeight q k

/-- Number of pairs (P, Q) of Motzkin paths of length n with the same class and P <= Q. -/
noncomputable def motzkinPairCount (n : ℕ) : ℕ :=
  Nat.card {pq : (Fin n → motzkinSteps) × (Fin n → motzkinSteps) //
    IsMotzkinPath n pq.1 ∧ IsMotzkinPath n pq.2 ∧
    motzkinNonDownList pq.1 = motzkinNonDownList pq.2 ∧
    MotzkinBelowEq pq.1 pq.2}

/-- A permutation of Fin m avoids the pattern 312. -/
def Avoids312 {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j k : Fin m, i < j → j < k → ¬ (π j < π k ∧ π k < π i)

/-- Index i is a descent of π (i.e. i + 1 < m and π (i + 1) < π i). -/
def IsDescent {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : Prop :=
  ∃ h : i.val + 1 < m, π ⟨i.val + 1, h⟩ < π i

/-- A valid hook configuration of a permutation π of Fin m, represented as a map
assigning each descent i to its northeast endpoint j = some j (and none to non-descents),
satisfying Colin Defant's axioms:
1. Southwest endpoints are precisely the descents of π.
2. Each hook goes upward and rightward: i < j and π i < π j.
3. No point of the plot of π lies directly above a horizontal segment: for i < k < j, π k < π j.
4. No two distinct hooks intersect except possibly when the northeast endpoint of one
   is the southwest endpoint of the other. -/
def IsValidHookConfig {m : ℕ} (π : Equiv.Perm (Fin m)) (h : Fin m → Option (Fin m)) : Prop :=
  (∀ i : Fin m, (h i).isSome ↔ IsDescent π i) ∧
  (∀ i j : Fin m, h i = some j → i < j ∧ π i < π j) ∧
  (∀ i j k : Fin m, h i = some j → i < k → k < j → π k < π j) ∧
  (∀ i₁ j₁ i₂ j₂ : Fin m, h i₁ = some j₁ → h i₂ = some j₂ → i₁ < i₂ →
    j₁ ≠ j₂ ∧ ¬ (i₂ < j₁ ∧ π i₂ ≤ π j₁ ∧ π j₁ ≤ π j₂))

/-- Number of valid hook configurations of 312-avoiding permutations of Fin m. -/
noncomputable def vhc312Count (m : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin m) × (Fin m → Option (Fin m)) //
    Avoids312 p.1 ∧ IsValidHookConfig p.1 p.2}

/-- Conjecture on OEIS A307786: for every n >= 0, both the number of valid hook
configurations of 312-avoiding permutations of Fin (n + 1) and the number of
Motzkin path pairs (P, Q) of length n with the same class and P <= Q equal
the binomial transform of OEIS A151347. -/
theorem main : ∀ n : ℕ,
    vhc312Count (n + 1) =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * a151347 k ∧
    motzkinPairCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * a151347 k := by
  sorry

end OMA.S_oeis_a307786
