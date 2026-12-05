import Mathlib

/-!
# OEIS A378944: counting stamp foldings with one fold over stamp two

[Source](https://oeis.org/A378944)
[Rooted foldings](https://oeis.org/A000682) and [meanders with two ends](https://oeis.org/A077054)

The conjecture counts rooted stamp foldings where exactly one fold strictly
covers stamp two, and that fold joins stamps `2*k` and `2*k+1`. It expresses
this count as a product of a semi-meander count and a meander count.
-/

namespace OMA.S_oeis_a378944

/-- Whether a position lies strictly between the two endpoints. -/
def Between (x a b : ℕ) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- Two arcs cross exactly when their positions interleave. -/
def Crosses (a b c d : ℕ) : Prop :=
  (Between c a b ∧ ¬ Between d a b ∧ d ≠ a ∧ d ≠ b) ∨
  (Between d a b ∧ ¬ Between c a b ∧ c ≠ a ∧ c ≠ b)

/-- The list records, for each stamp, its height in the folded stack.
Successive folds alternate sides, and arcs on the same side never cross. -/
def RootedFolding (n : ℕ) (positions : List ℕ) : Prop :=
  positions.length = n ∧ positions.Nodup ∧ (∀ j ∈ positions, j < n) ∧
    positions[0]! = 0 ∧
    ∀ i j : ℕ, i + 1 < n → j + 1 < n → i % 2 = j % 2 →
      ¬ Crosses positions[i]! positions[i + 1]! positions[j]! positions[j + 1]!

noncomputable def semiMeanders (n : ℕ) : ℕ :=
  Set.ncard {p : List ℕ | RootedFolding n p}

/-- A noncrossing partner involution, with fixed points for unmatched positions. -/
def NoncrossingInvolution {m : ℕ} (a : Equiv.Perm (Fin (2 * m))) : Prop :=
  Function.Involutive a ∧ ∀ i j, ¬ Crosses i.val (a i).val j.val (a j).val

/-- The two unmatched positions on the lower side connect to infinity. -/
noncomputable def meanders (m : ℕ) : ℕ :=
  Set.ncard {pair : Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)) |
    NoncrossingInvolution pair.1 ∧ NoncrossingInvolution pair.2 ∧
      (∀ i, pair.1 i ≠ i) ∧
      Set.ncard {i | pair.2 i = i} = 2 ∧
      (∀ i j, pair.2 i = i → ¬ Between i.val j.val (pair.2 j).val) ∧
      ∀ i j, Relation.ReflTransGen (fun a b => pair.1 a = b ∨ pair.2 a = b) i j}

noncomputable def coveredCount (n k : ℕ) : ℕ :=
  Set.ncard {p : List ℕ | RootedFolding n p ∧
    ∀ i : ℕ, i + 1 < n → (Between p[1]! p[i]! p[i + 1]! ↔ i + 1 = 2 * k)}

theorem main : ∀ n k : ℕ, 2 ≤ k → 2 * k + 1 ≤ n →
    coveredCount n k = 2 * semiMeanders (n + 1 - 2 * k) * meanders (k - 1) := by
  sorry

end OMA.S_oeis_a378944
