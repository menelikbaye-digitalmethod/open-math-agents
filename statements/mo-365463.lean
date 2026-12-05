import Mathlib

/-!
# Surjective homomorphisms between braid groups

Source: https://mathoverflow.net/questions/365463

The question asks for which `m, n ≥ 2` there is a surjective homomorphism `B_m → B_n`
between Artin braid groups. As recorded in the question's edit, the case `m > n` is
settled by a theorem of Lin; the part that remains unanswered is the case `m < n`, where
the asker expects that no surjection exists. This statement records that remaining case.

`BraidGroup n` is the braid group on `n` strands, given by the Artin presentation with
generators `σ_1, …, σ_(n-1)`, commuting relations for generators at distance at least two,
and braid relations `σ_i σ_(i+1) σ_i = σ_(i+1) σ_i σ_(i+1)`.
-/

namespace OMA.S_mo_365463

abbrev Generator (n : ℕ) := Fin (n - 1)

def artinRelators (n : ℕ) : Set (FreeGroup (Generator n)) :=
  {w | ∃ i j : Generator n,
    let a := FreeGroup.of i
    let b := FreeGroup.of j
    (i.val + 2 ≤ j.val ∧ w = a * b * (b * a)⁻¹) ∨
    (i.val + 1 = j.val ∧ w = a * b * a * (b * a * b)⁻¹)}

abbrev BraidGroup (n : ℕ) := PresentedGroup (artinRelators n)

theorem main : ∀ m n : ℕ, 2 ≤ m → m < n →
    ¬ ∃ f : BraidGroup m →* BraidGroup n, Function.Surjective f := by
  sorry

end OMA.S_mo_365463
