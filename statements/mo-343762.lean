import Mathlib

/-!
# Topology: what defines (non-trivial) paths as being the same trace (curve)?

Source: https://mathoverflow.net/questions/343762
Credit: @marcusbuffett

The question asks whether matching ordered pairs of visits forces an
increasing reparametrization of regular paths. It does not, even with
matching endpoints and a bijection between the visits to each value.
-/

namespace OMA.S_mo_343762

open scoped unitInterval

def RegularPath (p : I → ℝ) : Prop :=
  ∀ a b : I, a < b → ∃ c ∈ Set.Icc a b, p c ≠ p a

def OrderedVisits (p q : I → ℝ) : Prop :=
  ∀ a b : I, a < b → ∃ c d : I, c < d ∧ q c = p a ∧ q d = p b

theorem main :
    ∃ p q : C(I, ℝ), RegularPath p ∧ RegularPath q ∧
      p 0 = q 0 ∧ p 1 = q 1 ∧ Set.range p = Set.range q ∧
      (∀ y, Nonempty ({t : I // p t = y} ≃ {t : I // q t = y})) ∧
      OrderedVisits p q ∧ OrderedVisits q p ∧
      ¬ ∃ e : I ≃ₜ I, StrictMono e ∧ ∀ t, p t = q (e t) := by
  sorry

end OMA.S_mo_343762
