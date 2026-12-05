import Mathlib

/-!
# Two t-analogues of the tree inversion enumerator

Source: https://arxiv.org/abs/2510.22385

Sam Hopkins (2025) introduced two t-analogues `I_n(q, t)` and `\widetilde{I}_n(q, t)` of the
tree inversion enumerator `I_n(q)` and conjectured that their `q = -1` specializations refine the
zigzag (Euler) numbers via simsun permutations (OEIS A094503) and alternating permutations with
big returns (OEIS A205497):
1. For all `n >= 1`, `I_n(-1, t) = \sum_{w \in Simsun(n - 1)} t^{n - 1 - des(w)}`.
2. For all `n >= 2`, `\widetilde{I}_n(-1, t) = \sum_{w \in Alt_n} t^{des_1(w^{-1}) + 1}`.

Conventions:
- Trees in `Tree(n + 1)` are `SimpleGraph (Fin (n + 1))` satisfying `IsTree`, rooted at `0`.
  Non-root leaves are vertices `v != 0` of degree `1` in `T`.
- Parking functions of length `n` are functions `Fin n -> Fin n` representing 1-based spot
  preferences `(pi i).val + 1` in `{1, ..., n}` whose weakly increasing rearrangement satisfies
  `b_j <= j`.
- Permutations in `S_n` are `Equiv.Perm (Fin n)` with 0-based positions and values.
-/

namespace OMA.S_arxiv_2510_22385

open scoped Classical

/-- Number of inversions of a tree `T` on `{0, ..., n}` rooted at `0`: pairs `(i, j)` with
`1 <= i < j <= n` such that `j` lies on the unique path from `i` to `0`. -/
noncomputable def treeInv {n : ℕ} (T : SimpleGraph (Fin (n + 1))) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p =>
    0 < p.1 ∧ p.1 < p.2 ∧ ∃ w : T.Walk p.1 0, w.IsPath ∧ p.2 ∈ w.support).card

/-- Number of non-root leaves of a tree `T` on `{0, ..., n}` rooted at `0`. -/
noncomputable def treeLeaves {n : ℕ} (T : SimpleGraph (Fin (n + 1))) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1))).filter fun v => v ≠ 0 ∧ T.degree v = 1).card

/-- First `t`-analogue `I_n(q, t)` of the tree inversion enumerator, evaluated at `q : ℤ` as a
polynomial in `t`. -/
noncomputable def treeInvEnum (n : ℕ) (q : ℤ) : Polynomial ℤ :=
  ∑ T ∈ (Finset.univ : Finset (SimpleGraph (Fin (n + 1)))).filter SimpleGraph.IsTree,
    Polynomial.C (q ^ treeInv T) * Polynomial.X ^ (treeLeaves T - 1)

/-- Parking function predicate on 0-based preference sequences `Fin n -> Fin n`. -/
def IsParkingFunction {n : ℕ} (π : Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Monotone (π ∘ σ) ∧ ∀ j : Fin n, π (σ j) ≤ j

/-- Cosum statistic `n(n+1)/2 - \sum_{i=1}^n pi_i` of a parking function (with 1-based values
`(pi i).val + 1`). -/
def pfCosum {n : ℕ} (π : Fin n → Fin n) : ℕ :=
  Nat.choose (n + 1) 2 - ∑ i : Fin n, ((π i : ℕ) + 1)

/-- Number of strict excedances `i` where `pi_i > i`. -/
noncomputable def pfExced {n : ℕ} (π : Fin n → Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => i < π i).card

/-- Second `t`-analogue `\widetilde{I}_n(q, t)`, evaluated at `q : ℤ` as a polynomial in `t`. -/
noncomputable def tildeTreeInvEnum (n : ℕ) (q : ℤ) : Polynomial ℤ :=
  ∑ π ∈ (Finset.univ : Finset (Fin n → Fin n)).filter IsParkingFunction,
    Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π

/-- A word has no double descent: no three consecutive strictly decreasing entries. -/
def NoDoubleDescent {α : Type*} [LinearOrder α] (l : List α) : Prop :=
  ∀ i : ℕ, (h : i + 2 < l.length) → ¬ (l[i + 1] < l[i] ∧ l[i + 2] < l[i + 1])

/-- Simsun permutation: for every threshold `j`, deleting entries `>= j` leaves no double
descent. -/
def IsSimsun {m : ℕ} (w : Equiv.Perm (Fin m)) : Prop :=
  ∀ j : ℕ, NoDoubleDescent (((List.finRange m).map w).filter fun x => (x : ℕ) < j)

/-- Number of descents `i` with `w(i) > w(i+1)` of a permutation `w`. -/
noncomputable def permDes {m : ℕ} (w : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun i : Fin m =>
    ∃ h : (i : ℕ) + 1 < m, w ⟨(i : ℕ) + 1, h⟩ < w i).card

/-- Up-down alternating permutation `w_1 < w_2 > w_3 < ...`. -/
def IsAlt {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n),
    if Even i then w ⟨i, Nat.lt_of_succ_lt h⟩ < w ⟨i + 1, h⟩
    else w ⟨i + 1, h⟩ < w ⟨i, Nat.lt_of_succ_lt h⟩

/-- Number of big descents `i` with `w(i) > w(i+1) + 1` of a permutation `w`. -/
noncomputable def permBigDes {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
    ∃ h : (i : ℕ) + 1 < n, (w ⟨(i : ℕ) + 1, h⟩ : ℕ) + 1 < (w i : ℕ)).card

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      treeInvEnum n (-1) =
        ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).filter IsSimsun,
          Polynomial.X ^ (n - 1 - permDes w)) ∧
    (∀ n : ℕ, 2 ≤ n →
      tildeTreeInvEnum n (-1) =
        ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
          Polynomial.X ^ (permBigDes w⁻¹ + 1)) := by
  sorry

end OMA.S_arxiv_2510_22385
