import Mathlib
/-! # Segre's theorem in 3 dimensions with a twist
https://mathoverflow.net/questions/391665
-/
namespace OMA.S_mo_391665
abbrev Pt (K : Type*) := K × K × K
/-- All minors of the two displacement vectors vanish. -/
def OnLine {K : Type*} [Field K] (a b c : Pt K) : Prop :=
  (b.1-a.1)*(c.2.1-a.2.1) = (c.1-a.1)*(b.2.1-a.2.1) ∧
  (b.1-a.1)*(c.2.2-a.2.2) = (c.1-a.1)*(b.2.2-a.2.2) ∧
  (b.2.1-a.2.1)*(c.2.2-a.2.2) = (c.2.1-a.2.1)*(b.2.2-a.2.2)
def Admissible {K : Type*} [Field K] (s : Finset (Pt K)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
    ¬ OnLine a (c.1,b.2) (b.1,c.2)
theorem main : ∀ (K : Type*) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ s : Finset (Pt K), Admissible s → s.card ≤ Fintype.card K ^ 2 := by sorry
end OMA.S_mo_391665
