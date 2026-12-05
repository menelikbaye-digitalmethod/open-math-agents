import Mathlib

/-!
# OEIS A213978: solid standard Young tableaux of shape [[n,n,n],[n]]

Source: https://oeis.org/A213978
Credit: @max-otc

Claim: the limit of a(n)^(1/n) as n → ∞ is 256 (Kotesovec's conjecture).
Conventions: offset 0. The shape is the 3D cell set with layer 0 = 3 rows of length n and
layer 1 = one row of length n, so 4n cells. A tableau is a bijection to Fin (4n) that is strictly
increasing in the componentwise order on cells. The count is taken as a Nat.card of that set.
-/

namespace OMA.S_oeis_a213978

/-- Cells of the solid shape [[n,n,n],[n]] as points (row, column, layer). -/
def cells (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range 3 ×ˢ Finset.range n ×ˢ ({0} : Finset ℕ)) ∪
  (({0} : Finset ℕ) ×ˢ Finset.range n ×ˢ ({1} : Finset ℕ))

/-- Number of solid standard Young tableaux of shape [[n,n,n],[n]]. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {f : {x // x ∈ cells n} → Fin (4 * n) //
    Function.Bijective f ∧ ∀ p q : {x // x ∈ cells n}, p.1 < q.1 → f p < f q}

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ)))
    Filter.atTop (nhds 256) := by
  sorry

end OMA.S_oeis_a213978
