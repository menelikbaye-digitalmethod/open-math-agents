import Mathlib

/-!
# $T_1$ paratopological group having a dense commutative subgroup is commutative

Source: https://mathoverflow.net/questions/450815
Credit: @faddat

The question (an exercise from Arhangel'skii and Tkachenko, *Topological groups and related
structures*), quoted: A paratopological group is a group with topology such that `(x, y) ↦ xy` is
continuous. Let `G` be a `T_1` paratopological group and `H ⊆ G` a commutative dense subgroup.
It's to show that `G` is commutative.

Formalisation choices.
* A paratopological group is a group `G` with a topology for which multiplication
  `G × G → G` is jointly continuous; this is exactly Mathlib's `ContinuousMul G` (no
  continuity of inversion is assumed).
* `T_1` is Mathlib's `T1Space G` (all singletons are closed).
* `H` is a `Subgroup G`; it is dense when its underlying set is dense in `G`, and commutative
  when any two of its elements commute.
* The conclusion is that any two elements of `G` commute.

The statement below is the claim of the exercise exactly as asked. (The asker later reports
being told that the claim is false.)
-/

namespace OMA.S_mo_450815

/-- Every `T_1` paratopological group with a dense commutative subgroup is commutative. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G] [T1Space G]
    (H : Subgroup G), Dense (H : Set G) → (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
    ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mo_450815
