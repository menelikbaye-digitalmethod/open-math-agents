import Mathlib

/-!
# Distribution-free prediction on an infinite cardinal
Source: Dmytro Taranovsky, https://mathoverflow.net/questions/478719.
The opponent chooses an arbitrary finite support and real probability masses.
One additional sample, independent with the same law, is tested against the
finite set returned by the learner. A strategy reads the list in reverse
chronological order, which allows the same class of strategies.
-/
namespace OMA.S_mo_478719

noncomputable section
open scoped Cardinal
open Classical

/-- At each observation, condition on its value. At time zero in the recursion
the next fresh sample is tested against the strategy's finite prediction. -/
def win {X : Type} (s : Finset X) (w : X → ℝ) (g : List X → Finset X) :
    ℕ → List X → ℝ
  | 0, l => ∑ y ∈ s, if y ∈ g l then w y else 0
  | n+1, l => ∑ x ∈ s, w x * win s w g n (x :: l)

def guarantees (X : Type) (n : ℕ) : Set ℝ :=
  {p | ∃ g : List X → Finset X, ∀ (s : Finset X) (w : X → ℝ),
    (∀ x ∈ s, 0 ≤ w x) → (∑ x ∈ s, w x) = 1 → p ≤ win s w g n []}

/-- The natural subtraction implements the positive part in the conjectured
value max(0,(n-k)/(n+1)). -/
theorem main : ∀ (k n : ℕ) (X : Type), Cardinal.mk X = Cardinal.aleph k →
    IsLUB (guarantees X n) (((n-k : ℕ) : ℝ) / (n+1)) := by
  sorry

end
end OMA.S_mo_478719
