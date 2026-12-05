import Mathlib

/-!
# A272719: Length bounds for nontouching paths with distinct step lengths

Sources: https://oeis.org/A272719 and https://oeis.org/A226595
-/

namespace OMA.S_oeis_a272719

abbrev GridPoint (n : ℕ) := Fin n × Fin n

def coordinates {n : ℕ} (p : GridPoint n) : ℝ × ℝ := (p.1.val, p.2.val)

def lengthSq {n : ℕ} (p q : GridPoint n) : ℤ :=
  ((p.1.val : ℤ) - q.1.val) ^ 2 + ((p.2.val : ℤ) - q.2.val) ^ 2

def edge {n k : ℕ} (path : Fin (k + 1) → GridPoint n) (i : Fin k) : Set (ℝ × ℝ) :=
  segment ℝ (coordinates (path i.castSucc)) (coordinates (path i.succ))

/-- Consecutive segments may meet only at their shared endpoint. Segments
separated by at least one step have empty intersection. -/
def Nontouching {n k : ℕ} (path : Fin (k + 1) → GridPoint n) : Prop :=
  Function.Injective path ∧
    ∀ i j : Fin k, i < j →
      if i.val + 1 = j.val then
        edge path i ∩ edge path j = {coordinates (path j.castSucc)}
      else Disjoint (edge path i) (edge path j)

noncomputable def maxSteps (n : ℕ) (allowed : ∀ k, (Fin k → ℤ) → Prop) : ℕ :=
  sSup {k : ℕ | ∃ path : Fin (k + 1) → GridPoint n,
    Nontouching path ∧ allowed k (fun i => lengthSq (path i.castSucc) (path i.succ))}

/-- A272719 allows the distinct lengths in any order. A226595 requires them
to increase strictly. The floors and ceilings use the stated rational constants. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      let distinct := maxSteps n (fun _ => Function.Injective)
      let increasing := maxSteps n (fun _ => StrictMono)
      ⌊(119 / 100 : ℚ) * increasing⌋ ≤ (distinct : ℤ) ∧
        (distinct : ℤ) ≤ ⌈(3 / 2 : ℚ) * increasing⌉ := by
  sorry

end OMA.S_oeis_a272719
