import Mathlib

/-! Source: https://mathoverflow.net/questions/495085 -/

open Filter
open scoped Topology

namespace OMA.S_mo_495085

def mass (v : List ℝ) : ℝ := (v.map fun x => x ^ 2).sum

/-- The quadratic form of the tridiagonal matrix with diagonal
(kc,(k+1)c,ldots) and off-diagonal entries 1. -/
def energy (c : ℝ) (k : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: v => (k : ℝ) * c * x ^ 2 + 2 * x * v.headD 0 + energy c (k + 1) v

def RayleighValues (c : ℝ) (n : ℕ) : Set ℝ :=
  {q | ∃ v : List ℝ, v.length = n + 1 ∧ 0 < mass v ∧ q = energy c 0 v / mass v}

/-- By the Rayleigh variational principle, this is the smallest eigenvalue
for size (n+1). -/
noncomputable def smallest (c : ℝ) (n : ℕ) : ℝ := sInf (RayleighValues c n)

/-- The smallest eigenvalues diverge to minus infinity for negative (c)
and converge to (-2) for (c=0). For positive (c) the displayed
intervals determine the exact limit with an explicit error bound. -/
theorem main :
    (∀ c : ℝ, c < 0 → Tendsto (smallest c) atTop atBot) ∧
    Tendsto (smallest 0) atTop (𝓝 (-2)) ∧
    (∀ c : ℝ, 0 < c → ∃ L : ℝ, Tendsto (smallest c) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 < (n + 1 : ℝ) * c →
        smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ L ∧ L ≤ smallest c n) := by sorry

end OMA.S_mo_495085
