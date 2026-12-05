import Mathlib
/-! # If M is an inner model containing all the reals, might every game in M be strongly determined in V?
https://mathoverflow.net/questions/126592

The QUESTION quantifies `A ⊆ X^ω ∩ M`, NOT `A ∈ M`. The triage explicitly requires the external-subset reading. We refute that universal statement at X = ℕ, which belongs to every inner model. Here `M` denotes its trace on ℕ^ℕ, full because every sequence is coded by a real. No claim is made about payoffs required to be elements of the model. -/
namespace OMA.S_mo_126592
abbrev Play := ℕ → ℕ
abbrev Strategy := List ℕ → ℕ
def follows (k : ℕ) (s : Strategy) (p : Play) : Prop :=
  ∀ n, n % 2 = k → p n = s (List.ofFn fun i : Fin n => p i)
def determined (A : Set Play) : Prop :=
  (∃ s, ∀ p, follows 0 s p → p ∈ A) ∨ (∃ s, ∀ p, follows 1 s p → p ∉ A)
def exceptional (M : Set Play) : Set Play :=
  {p | (fun n => p (2*n)) ∈ M ∧ (fun n => p (2*n+1)) ∉ M}
theorem main : ¬ ∃ M : Set Play, (∀ p, p ∈ M) ∧ ∀ A : Set Play, A ⊆ M → determined (A ∪ exceptional M) := by sorry
end OMA.S_mo_126592
