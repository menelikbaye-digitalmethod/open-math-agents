import Mathlib

open Finset Filter Topology

namespace OMA.S_oeis_a252594

/-- The function whose record positions are listed in A252594. -/
def countRoots (n : ℕ) : ℕ :=
  ((range n).filter (fun k => 0 < k ∧ k ^ n % n = 1)).card

def IsRecord (n : ℕ) : Prop :=
  0 < n ∧ ∀ m, 0 < m → m < n → countRoots m < countRoots n

/-- The conjectured limit of the normalized root count along record positions. -/
theorem main : Tendsto (fun n : ℕ => (countRoots n : ℝ) / n)
    (atTop ⊓ 𝓟 {n | IsRecord n}) (𝓝 (5 / 12 : ℝ)) := by
  sorry

end OMA.S_oeis_a252594
