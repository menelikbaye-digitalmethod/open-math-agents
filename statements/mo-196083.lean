import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-!
# Existence of r-stable assignments of buyers to goods

Source: https://mathoverflow.net/questions/196083/when-does-a-stable-assignment-of-buyers-into-goods-exist

Consider `n` buyers and `m` goods with a valuation matrix `V ∈ [0, 1]^{n × m}` having pairwise
distinct entries, and a threshold parameter `r ∈ (0, 1]`.

An assignment is a function `A : Fin n → Fin m`. For each good `j`, let `c_j` be the maximum
valuation `V i j` among buyers `i` assigned to `j` (or `0` if none are assigned), and let the
qualifying buyers at `j` be those `i ∈ A⁻¹(j)` satisfying `V i j ≥ r * c_j`. Good `j` is divided
equally among its qualifying buyers, so buyer `i` earns `V i (A i) / |qualifying A (A i)|` if
`V i (A i) ≥ r * c_{A i}`, and `0` otherwise.

An assignment `A` is `r`-stable if no buyer strictly increases their payoff by deviating to another
good (i.e., `A i` is a best response for every buyer `i`). The question asks whether an `r`-stable
assignment always exists for all `n, m > 0`, all distinct `V ∈ [0, 1]^{n × m}`, and all `r ∈ (0, 1]`.
-/

namespace OMA.S_mo_196083

/-- The set of buyers assigned to good `j` under assignment `A`. -/
def assigned {n m : ℕ} (A : Fin n → Fin m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => A i = j)

/-- The maximum valuation for good `j` among buyers assigned to `j` (or `0` if none are assigned). -/
noncomputable def maxVal {n m : ℕ} (V : Fin n → Fin m → ℝ) (A : Fin n → Fin m) (j : Fin m) : ℝ :=
  if h : (assigned A j).Nonempty then
    (assigned A j).sup' h (fun i => V i j)
  else
    0

/-- The set of buyers assigned to good `j` whose valuation is at least `r` times the maximum
valuation at `j`. -/
noncomputable def qualifying {n m : ℕ} (V : Fin n → Fin m → ℝ) (r : ℝ)
    (A : Fin n → Fin m) (j : Fin m) : Finset (Fin n) :=
  open Classical in
  (assigned A j).filter (fun i => r * maxVal V A j ≤ V i j)

/-- The payoff of buyer `i` under assignment `A`. -/
noncomputable def payoff {n m : ℕ} (V : Fin n → Fin m → ℝ) (r : ℝ)
    (A : Fin n → Fin m) (i : Fin n) : ℝ :=
  open Classical in
  if r * maxVal V A (A i) ≤ V i (A i) then
    V i (A i) / ((qualifying V r A (A i)).card : ℝ)
  else
    0

/-- An assignment is `r`-stable if no buyer can strictly increase their payoff by deviating to
another good. -/
def IsStable {n m : ℕ} (V : Fin n → Fin m → ℝ) (r : ℝ) (A : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (j : Fin m), payoff V r (Function.update A i j) i ≤ payoff V r A i

/-- Conjecture from MathOverflow 196083: for every `n, m > 0`, every valuation matrix
`V ∈ [0, 1]^{n × m}` with distinct entries, and every `r ∈ (0, 1]`, there exists an `r`-stable
assignment. -/
theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (V : Fin n → Fin m → ℝ),
        (∀ i j, 0 ≤ V i j ∧ V i j ≤ 1) →
        (∀ i₁ j₁ i₂ j₂, V i₁ j₁ = V i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
        ∀ r : ℝ, 0 < r ∧ r ≤ 1 →
          ∃ A : Fin n → Fin m, IsStable V r A := by
  sorry

end OMA.S_mo_196083
