import Mathlib

/-! # Almost universal properties
https://mathoverflow.net/questions/110580

A continuous thin category on the Polish object space ℝ. The arrow space is
G-delta in ℝ², hence Polish. Genericity is on the actual space of pairs of
arrows with fixed targets, not just on the object space. In a thin category
existence of a mediating arrow is exactly existence and uniqueness of a
commuting factorization. -/
namespace OMA.S_mo_110580
open Set Filter
/-- Total arrow space, carrying the subspace topology. -/
abbrev Arrows (R : ℝ → ℝ → Prop) := {p : ℝ × ℝ // R p.1 p.2}
/-- The space of pairs of arrows with common source and prescribed targets. -/
abbrev Cones (R : ℝ → ℝ → Prop) (a b : ℝ) :=
  {q : Arrows R × Arrows R // q.1.val.1 = q.2.val.1 ∧ q.1.val.2 = a ∧ q.2.val.2 = b}
theorem main : ∃ (R : ℝ → ℝ → Prop) (hr : ∀ x, R x x)
    (ht : ∀ {x y z}, R x y → R y z → R x z),
    IsGδ {q : ℝ × ℝ | R q.1 q.2} ∧
    Continuous (fun x : ℝ => (⟨(x,x), hr x⟩ : Arrows R)) ∧
    Continuous (fun q : {q : Arrows R × Arrows R // q.1.val.2 = q.2.val.1} =>
      (⟨(q.val.1.val.1,q.val.2.val.2), ht q.val.1.property
        (q.property.symm ▸ q.val.2.property)⟩ : Arrows R)) ∧
    ∃ a b p : ℝ, R p a ∧ R p b ∧
      (∀ᶠ q : Cones R a b in residual (Cones R a b), R q.val.1.val.1 p) ∧
      ¬ ∃ t, R t a ∧ R t b ∧ ∀ x, R x a → R x b → R x t := by
  sorry
end OMA.S_mo_110580
