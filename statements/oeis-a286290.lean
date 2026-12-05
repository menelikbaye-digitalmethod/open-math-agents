import Mathlib

namespace OMA.S_oeis_a286290

open Finset Filter

/-- One stage of the permutation A064736. Zero is a sentinel which ensures
that the least unused natural number is positive. -/
structure Stage where
  used : Finset ℕ
  last : ℕ

noncomputable def mex (s : Finset ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, k ∉ s from
    ⟨s.sup id + 1,fun h => by
      have e : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
      omega⟩)

noncomputable def stage : ℕ → Stage
  | 0 => ⟨{0,1,2},2⟩
  | n+1 =>
    let old := stage n
    let k := mex old.used
    ⟨insert (old.last*k) (insert k old.used), k⟩

/-- The smaller, least-unused entries. The first is 2. -/
noncomputable def bottom (n : ℕ) : ℕ := (stage n).last

/-- A286290 uses the odd positions of the permutation, starting with 1. -/
noncomputable def top : ℕ → ℕ
  | 0 => 1
  | n+1 => bottom n * bottom (n+1)

/-- The OEIS index starts at 1. -/
noncomputable def a (n : ℕ) : ℕ := top (n-1)

def Statement : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) /
    ((n:ℝ)^2 * (1 + (3/2:ℝ)/Real.sqrt n))) atTop (nhds 1) ∧
  Tendsto (fun n : ℕ => ((a n : ℝ)-(n:ℝ)^2) /
    ((n:ℝ)*Real.sqrt n)) atTop (nhds 2)

theorem main : Statement := by sorry

end OMA.S_oeis_a286290
