import Mathlib

namespace OMA.S_oeis_a075568

/-- A prime eligible for the next term of A075568. The initial 1 is
followed by the least unused prime that makes the new sum composite. -/
def eligible (used : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ used ∧ ¬ (used.sum + p).Prime

/-- Use a finite search for the small candidates, with a least-element
definition for candidates beyond that search. -/
noncomputable def next (used : List ℕ) : ℕ :=
  match (List.range 128).find? (fun p =>
      decide (Nat.Prime p) && !used.contains p && !decide (Nat.Prime (used.sum + p))) with
  | some p => p
  | none => sInf {p | eligible used p}

/-- Terms in reverse order, including the current term. Index 0
corresponds to the first term of the OEIS sequence. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n

noncomputable def value (n : ℕ) : ℕ := (terms n).headD 0

/-- After the term 53, each term is the next prime after its predecessor. -/
theorem main : ∀ i : ℕ, value i = 53 → ∀ j : ℕ, i ≤ j →
    IsLeast {p : ℕ | p.Prime ∧ value j < p} (value (j + 1)) := by
  sorry

end OMA.S_oeis_a075568
