import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2306_17816

def quarterSquare (n : ℤ) : ℤ := n ^ 2 / 4

def halfSquare (n : ℤ) : ℤ := n ^ 2 / 2

def tRegion (n i h q : ℤ) : Prop :=
  0 ≤ h ∧ h ≤ quarterSquare n ∧ halfSquare n - 2 * n + 1 + i ≤ q - h

def sRegion (n i h q : ℤ) : Prop :=
  0 ≤ h ∧ h ≤ quarterSquare n + (i + 1) / 2 ∧
    halfSquare n - n + i ≤ q - h ∧ quarterSquare n - n + i ≤ q - 2 * h

abbrev Support := ℕ → ℕ → ℤ → ℤ → Prop

/-- The base support computations and support inclusions from the skein triangles
in Equations (10) through (12). A support predicate records nonvanishing. -/
structure SkeinSupports (T S : Support) : Prop where
  tOne : ∀ h q, T 1 0 h q → h = 0 ∧ (q = -1 ∨ q = 1)
  sOne : ∀ h q, S 1 0 h q → h = 0 ∧ (q = -1 ∨ q = 1)
  tTwoZero : ∀ h q, T 2 0 h q → h = 0 ∧ (q = -1 ∨ q = 1)
  tTwoOne : ∀ h q, T 2 1 h q → (h, q) ∈ [(0, 0), (0, 2), (1, 1), (1, 3)]
  sTwoOne : ∀ h q, S 2 1 h q →
    (h, q) ∈ [(0, 1), (0, 3), (1, 2), (2, 6), (1, 4), (2, 4)]
  tZero : ∀ n h q, 0 < n → T (n + 2) 0 h q → S n (n - 1) h q
  sZero : ∀ n h q, S (n + 1) 0 h q → T (n + 1) n h q
  tStep : ∀ n i h q, 0 < n → i ≤ n → T (n + 2) (i + 1) h q →
    T (n + 2) i h (q - 1) ∨
      (i < n ∧ T n i (h - (n + 1 : ℤ)) (q - (3 * n + 2 : ℤ))) ∨
      (i = n ∧ ∃ e : ℤ, (e = -1 ∨ e = 1) ∧
        T n (n - 1) (h - (n + 1 : ℤ)) (q - (3 * n + 2 : ℤ) - e))
  sStep : ∀ n i h q, 0 < n → i ≤ n → S (n + 2) (i + 1) h q →
    S (n + 2) i h (q - 1) ∨
      (0 < i ∧ S n (i - 1) (h - (n + 2 : ℤ)) (q - (3 * n + 5 : ℤ))) ∨
      (i = 0 ∧ ∃ e : ℤ, (e = -1 ∨ e = 1) ∧
        S n 0 (h - (n + 2 : ℤ)) (q - (3 * n + 5 : ℤ) - e))

/-- Lemma 8 at the level of bigraded supports, given the independently computed
base cases and the support inclusions of the skein exact triangles. -/
theorem main : ∀ (T S : Support), SkeinSupports T S →
    ∀ (n i : ℕ), i < n → ∀ h q : ℤ,
      (T n i h q → tRegion n i h q) ∧ (S n i h q → sRegion n i h q) := by
  sorry

end OMA.S_arxiv_2306_17816
