import Mathlib.Order.Partition.Finpartition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Order.Basic

/-!
# OEIS A363435: Partitions of `[2n]` with exactly `n` same-parity blocks

Source: https://oeis.org/A363435
Conjecture (Vaclav Kotesovec, Oct 21 2023):
  `Limit_{n->oo} (a(n)/n!)^(1/n) = A238258 = -2 / (LambertW(-2*exp(-2)) * (2 + LambertW(-2*exp(-2)))) = 3.0882773...`

Formalization notes:
* Offset 0 (`a(0) = 1, a(1) = 0, a(2) = 5, a(3) = 42, a(4) = 569, ...`).
* Set partitions of `[2n]` are formalized via `Finpartition (Finset.univ : Finset (Fin (2 * n)))`
  (shifting `{1, ..., 2n}` to `Fin (2 * n) = {0, ..., 2n - 1}` swaps even and odd labels and
  preserves the property that all elements of a block have the same parity).
* A block `B` has all elements of the same parity iff `(∀ x ∈ B, x.val % 2 = 0) ∨ (∀ x ∈ B, x.val % 2 = 1)`.
* Verified against direct set-partition enumeration for `0 ≤ n ≤ 4` (`1, 0, 5, 42, 569`) and via
  the `A124424(2n, n)` formula against all 19 OEIS DATA terms `a(0)..a(18)`.
* The principal Lambert W value `w = W₀(-2 * exp(-2)) ≈ -0.40637574` is uniquely characterized
  by `-1 < w < 0` and `w * exp w = -2 * exp (-2)` (the other real solution is `w = -2` on the
  `W_{-1}` branch, where `2 + w = 0`).
-/

namespace OMA.S_oeis_a363435

/-- A block of `Fin (2 * n)` has all elements of the same parity. -/
def sameParity {n : ℕ} (B : Finset (Fin (2 * n))) : Prop :=
  (∀ x ∈ B, x.val % 2 = 0) ∨ (∀ x ∈ B, x.val % 2 = 1)

instance instDecidablePredSameParity (n : ℕ) :
    DecidablePred (@sameParity n) := fun B => by
  unfold sameParity
  infer_instance

/-- OEIS A363435(n): number of set partitions of `[2n]` having exactly `n` blocks whose
elements all have the same parity. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card { P : Finpartition (Finset.univ : Finset (Fin (2 * n))) //
    (P.parts.filter sameParity).card = n }

/-- Conjecture (Vaclav Kotesovec, Oct 21 2023):
`lim_{n→∞} (a(n) / n!)^(1/n) = -2 / (W₀(-2 e⁻²) * (2 + W₀(-2 e⁻²)))`. -/
theorem main :
    ∃ w : ℝ, -1 < w ∧ w < 0 ∧ w * Real.exp w = -2 * Real.exp (-2) ∧
      Filter.Tendsto
        (fun n : ℕ => ((a n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (-2 / (w * (2 + w)))) := by
  sorry

end OMA.S_oeis_a363435
