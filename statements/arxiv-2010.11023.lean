import Mathlib

namespace OMA.S_arxiv_2010_11023

abbrev Vertex (m n : ℕ) := Fin n × Fin m

def xGap {m n : ℕ} (u v : Vertex m n) : ℕ :=
  Nat.dist u.1.val v.1.val

def yGap {m n : ℕ} (u v : Vertex m n) : ℕ :=
  Nat.dist u.2.val v.2.val

def gridDistance {m n : ℕ} (u v : Vertex m n) : ℕ :=
  xGap u v + yGap u v

/-- A shortest path uses the extra edge at most once, in either direction. -/
def augmentedDistance {m n : ℕ} (e f u v : Vertex m n) : ℕ :=
  min (gridDistance u v)
    (min (gridDistance u e + 1 + gridDistance f v)
      (gridDistance u f + 1 + gridDistance e v))

def IsCorner {m n : ℕ} (v : Vertex m n) : Prop :=
  (v.1.val = 0 ∨ v.1.val + 1 = n) ∧ (v.2.val = 0 ∨ v.2.val + 1 = m)

def Resolves {m n : ℕ} (e f : Vertex m n) (S : Finset (Vertex m n)) : Prop :=
  ∀ u v : Vertex m n, u ≠ v →
    ∃ w ∈ S, augmentedDistance e f u w ≠ augmentedDistance e f v w

/-- The metric dimension in the cases specified by Conjecture 1. -/
noncomputable def predictedDimension {m n : ℕ} (e f : Vertex m n) : ℕ := by
  classical
  let dx : ℤ := xGap e f
  let dy : ℤ := yGap e f
  let gain := dx + dy - 1
  let gain' := |dy - dx| - 1
  exact if ¬ IsCorner e ∧ ¬ IsCorner f ∧ 0 < gain' ∧ Even gain' ∧
      gain' / 2 + 2 ≤ min dx dy then 4
    else if gain = 1 ∨ (Odd gain ∧
      (((gain' ≤ 1 ∨ (3 ≤ gain' ∧ gain - gain' ≤ 2)) ∧ (IsCorner e ∨ IsCorner f)) ∨
        (IsCorner e ∧ IsCorner f))) then 2
    else 3

/-- Conjecture 1 on metric dimension after augmenting a rectangular grid.
The zero-based coordinates give the same distances and corners as the source.
Source: https://arxiv.org/html/2010.11023 -/
theorem main :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      ∀ e f : Vertex m n, 2 ≤ gridDistance e f →
        IsLeast {k : ℕ | ∃ S : Finset (Vertex m n), S.card = k ∧ Resolves e f S}
          (predictedDimension e f) := by
  sorry

end OMA.S_arxiv_2010_11023
