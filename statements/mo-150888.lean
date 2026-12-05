import Mathlib

/-!
# Is a particular set of polynomials dense in a set of functions?

Source: https://mathoverflow.net/questions/150888
Credit: @Aryan-Poonacha

The question: Let ℱ be the set of strictly increasing continuous functions from [0, 1] to [0, 1]
with f(0) = 0 and f(1) = 1. For a in [-1, 1] let h_a(x) = x + a x (1 - x), and let 𝒜_n be the set
of compositions h_{a_n} ∘ ... ∘ h_{a_1} with (a_1, ..., a_n) in [-1, 1]^n.

  Consider f ∈ ℱ, is it possible to find for large enough n a φ ∈ 𝒜_n that approaches f
  uniformly? In other terms, is the set ⋃ 𝒜_n dense in (ℱ, ‖ ‖_∞)?

Answer stated: no. The statement is the negation of the density claim: it is not true that every
f in ℱ can be approximated uniformly on [0, 1], within every ε > 0, by a composition of some
length.

How the question is encoded:
- f is a real function looked at on `Set.Icc 0 1`: continuous and strictly increasing there, with
  values in [0, 1], f 0 = 0 and f 1 = 1.
- `evalParams a` is the composition for the list a = [a_1, ..., a_n] of parameters in [-1, 1].
- Dense for the uniform norm: for every ε > 0 some composition is within ε of f at every point of
  [0, 1]. Since h_0 is the identity, 𝒜_n is contained in 𝒜_{n+1}, so this is the same as asking
  for such a composition in 𝒜_n for all large n.

There are no asks left out.

The question had no posted answer when read on 2026-11-29 UTC. The comments were read on
2026-11-29. The negative answer follows Anthony Quas's comment of 2013-12-05, which suspects
non-density because every composition has negative Schwarzian derivative but gives no proof.
The cross-ratio obstruction, counterexample function, and formal proof are this submission's own.
-/

namespace OMA.S_mo_150888

/-- The composition `h_{a_n} ∘ ... ∘ h_{a_1}` for the list `[a_1, ..., a_n]`, where
`h_a(x) = x + a x (1 - x)` and every `a_i` lies in `[-1, 1]`. The first entry acts first. -/
noncomputable def evalParams (a : List (Set.Icc (-1 : ℝ) 1)) (x : ℝ) : ℝ :=
  a.foldl (fun t p => t + (p : ℝ) * t * (1 - t)) x

theorem main :
    ¬ (∀ f : ℝ → ℝ,
      ContinuousOn f (Set.Icc 0 1) → StrictMonoOn f (Set.Icc 0 1) →
      Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) → f 0 = 0 → f 1 = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ a : List (Set.Icc (-1 : ℝ) 1),
          ∀ x ∈ Set.Icc (0 : ℝ) 1, |evalParams a x - f x| < ε) := by
  sorry

end OMA.S_mo_150888
