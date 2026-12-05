import Mathlib
/-! # Direct limit of the orbifolds ℝⁿ/Sₙ?
https://mathoverflow.net/questions/445382

Set-level interpretation, choosing insertion of a zero as bonding map. A multiset of cardinality n is an unordered n-tuple. -/
namespace OMA.S_mo_445382
abbrev Stage (n : ℕ) := {s : Multiset ℝ // s.card = n}
def pad {n} (s : Stage n) : Stage (n+1) := ⟨0 ::ₘ s.val, by simp [s.property]⟩
abbrev Limit := {s : Multiset ℝ // (0:ℝ) ∉ s}
noncomputable def strip {n} (s : Stage n) : Limit := ⟨s.val.filter (· ≠ 0), by simp⟩
def proj (l : List ℝ) : Stage l.length := ⟨l, by simp⟩
/-- Universal property, nontriviality, and stabilization of the finite quotient projections in the common target along zero-padding. -/
theorem main : (∀ (X : Type) (f : (n : ℕ) → Stage n → X), (∀ n s, f (n+1) (pad s) = f n s) → ∃! g : Limit → X, ∀ n s, g (strip s) = f n s) ∧ Nontrivial Limit ∧ (∀ (l : List ℝ), Filter.Tendsto (fun k => strip (proj (List.replicate k 0 ++ l))) Filter.atTop (pure (strip (proj l)))) := by sorry
end OMA.S_mo_445382
