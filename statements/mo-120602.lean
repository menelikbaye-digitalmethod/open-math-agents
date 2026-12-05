import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! Convergence rate of iterated nonlinear equations. Source: user31016,
https://mathoverflow.net/questions/120602 (CC BY-SA).
The coordinate with Boolean index false is x, and true is y. Signed weights may
vanish, so the product over all sites also represents an arbitrary neighborhood.
Each in-place visit computes both new coordinates from the state before that visit.
A round visits all sites in increasing order, as in Algorithm 1 of
Weller and Jebara, https://arxiv.org/abs/1301.0015.
-/

namespace OMA.S_mo_120602
open Set
abbrev Site (n : ℕ) := Fin n × Bool
abbrev State (n : ℕ) := Site n → ℝ
def box (n : ℕ) : Set (State n) := Icc 0 1

noncomputable def strength (w : ℝ) := Real.exp |w| - 1
noncomputable def factor (a v z : ℝ) := 1 + a*z/(1+a*(1-v)*(1-z))
noncomputable def bias {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (c : Site n) :=
  if c.2 then -θ c.1 - ∑ j, max (w c.1 j) 0 else θ c.1 - ∑ j, max (-w c.1 j) 0
noncomputable def neighbor {n} (w : Fin n → Fin n → ℝ) (c : Site n) (j : Fin n) : Site n :=
  (j, if 0 ≤ w c.1 j then c.2 else !c.2)
noncomputable def step {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u : State n) : State n :=
  fun c => (1+Real.exp (-bias w θ c) /
    (∏ j, factor (strength (w c.1 j)) (u (c.1,!c.2)) (u (neighbor w c j))))⁻¹

def sweep {n} (F : State n → State n) (u : State n) : State n :=
  (List.finRange n).foldl (fun v i c => if c.1 = i then F v c else v c) u

/-- A static test involving the update, the unit box and its fixed points.
Its threshold bounds the gain in the coordinate sum away from the target. -/
def certificate {n} (F : State n → State n) (ε κ : ℝ) : Prop :=
  ∀ z ∈ box n, z ≤ F z →
    (∀ p ∈ box n, F p = p → ∃ i, ε ≤ p i - z i) →
    κ ≤ ∑ i, (F z i - z i)

noncomputable def rowSlope {n} (w : Fin n → Fin n → ℝ) (i : Fin n) :=
  (∑ j, (strength (w i j) + 2*(strength (w i j))^2))/4

/-- Every choice of signed interactions has a positive accuracy certificate.
For weak interactions the row sums give a closed-form geometric bound. -/
theorem main : ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ),
    let F := step w θ
    ∃ p ∈ box n, F p = p ∧ (∀ v ∈ box n, F v = v → p ≤ v) ∧
      (∀ k : ℕ, (sweep F)^[k] 0 ≤ p) ∧
      (∀ ε > 0, ∃ κ > 0, certificate F ε κ) ∧
      (∀ ε κ : ℝ, 0 < ε → 0 < κ → certificate F ε κ → ∀ k : ℕ,
        2*(n:ℝ) < (k:ℝ)*κ → ∀ i, p i - (sweep F)^[k] 0 i < ε) ∧
      (∀ q : ℝ, 0 ≤ q → q < 1 → (∀ i, rowSlope w i ≤ q) → ∀ (k : ℕ) i,
        p i - (sweep F)^[k] 0 i ≤ q^k) := by
  sorry

end OMA.S_mo_120602
