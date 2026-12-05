import Mathlib

namespace OMA.S_arxiv_2611_17465

/-- Each packet is ordered by its deleted element in decreasing order.
The intersection with a consistent family is an initial or final segment. -/
def IsConsistent (n k : ℕ) (X : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ X, A.card = k + 1) ∧
    ∀ M : Finset (Fin n), M.card = k + 2 →
      (∀ i ∈ M, ∀ j ∈ M, i < j → M.erase i ∈ X → M.erase j ∈ X) ∨
      (∀ i ∈ M, ∀ j ∈ M, i < j → M.erase j ∈ X → M.erase i ∈ X)

abbrev Consistent (n k : ℕ) := {X : Finset (Finset (Fin n)) // IsConsistent n k X}

def inclusion {n k : ℕ} (A B : Consistent n k) : Prop :=
  A.val ⊆ B.val

def elementaryFlip {n k : ℕ} (A B : Consistent n k) : Prop :=
  ∃ T : Finset (Fin n), T ∉ A.val ∧ B.val = insert T A.val

def flipOrder {n k : ℕ} : Consistent n k → Consistent n k → Prop :=
  Relation.ReflTransGen elementaryFlip

/-- For a finite poset it suffices to use natural-number chains,
by replacing the finite image in each factor with its ranks. -/
noncomputable def orderDimension {P : Type} (r : P → P → Prop) : ℕ :=
  sInf {d : ℕ | ∃ code : P → Fin d → ℕ, Function.Injective code ∧
    ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i}

def CoversLR (n k : ℕ) (L R : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ L, A.card = k) ∧ (∀ A ∈ R, A.card = k) ∧
    ∀ A : Finset (Fin n), A.card = k + 1 →
      ∃ x ∈ A,
        (A.erase x ∈ L ∧ ∃ y ∈ A, x < y) ∨
        (A.erase x ∈ R ∧ ∃ y ∈ A, y < x)

noncomputable def turanLR (n k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ L R : Finset (Finset (Fin n)), CoversLR n k L R ∧ L.card + R.card = d}

/-- Poliakova, Theorems 14 and 15, with the positive denominators
cleared in the inclusion and flip dimension bounds. -/
theorem main :
    (∀ n k : ℕ, 2 ≤ k → k + 1 ≤ n →
      let d := orderDimension (@inclusion n k)
      let t := turanLR n k
      Nat.choose n (k + 1) ≤ n * d ∧
        d ≤ t ∧ (1 + (k + 1) / 2) * t ≤ 2 * Nat.choose n k) ∧
    (∀ n k : ℕ, 3 ≤ k → 2 * k + 2 ≤ n →
      let l := n / 2
      let m := (n + 1) / 2
      let d := orderDimension (@flipOrder n k)
      Nat.choose l (k + 1) * Nat.choose m (k + 1) ≤
        ((k + 1) * (n - (2 * k + 2)) + 1) * d) := by
  sorry

end OMA.S_arxiv_2611_17465
