import Mathlib

/-!
# The topological direct limit need not be dense in the metric ultralimit

Source: https://mathoverflow.net/questions/364934

Use the constant tower of copies of ℕ with the bounded discrete metric. Its topological
direct limit is discrete ℕ, and its ultralimit is the ultrapower. In this metric the
ultralimit equivalence is eventual equality, and the distance between any two distinct
classes is one. The diagonal embedding misses an open ball around the identity sequence.
-/

namespace OMA.S_mo_364934

open Filter
open scoped Topology

def seqSetoid (u : Ultrafilter ℕ) : Setoid (ℕ → ℕ) where
  r x y := x =ᶠ[(u : Filter ℕ)] y
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h h' => h.trans h'⟩

abbrev Limit (u : Ultrafilter ℕ) := Quotient (seqSetoid u)

def point (u : Ultrafilter ℕ) (x : ℕ → ℕ) : Limit u := Quotient.mk _ x

noncomputable def discreteDist {α : Type*} (x y : α) : ℝ := by
  classical
  exact if x = y then 0 else 1

theorem main :
    ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite →
      (∀ x y : ℕ → ℕ, Tendsto (fun n => discreteDist (x n) (y n)) (u : Filter ℕ)
        (𝓝 (discreteDist (point u x) (point u y)))) ∧
      (∀ a b : ℕ, discreteDist (point u (fun _ => a)) (point u (fun _ => b)) =
        discreteDist a b) ∧
      (∃ z : Limit u, ∀ a : ℕ, discreteDist z (point u (fun _ => a)) = 1) := by
  sorry

end OMA.S_mo_364934
