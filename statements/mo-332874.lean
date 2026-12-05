import Mathlib

/-!
# Quantum scattering experiments: C-modules, N-modules and their monads

Source: https://mathoverflow.net/questions/332874

The question: 'I am working on a theory of particle physics where we use monads. I have a few
conjectures that I need to check. The category of $\mathbb{C}$-modules is monadic over set [...]'

Answer stated here: yes, the first conjecture holds.

Reading. Set is the category `Type` of (small) types, the category of ℂ-modules is
`ModuleCat.{0} ℂ` (modules whose carrier is such a type), and 'monadic over Set' is taken for its
underlying-set functor `forget (ModuleCat ℂ)`:
that functor is a monadic right adjoint (`CategoryTheory.MonadicRightAdjoint`), i.e. it has a left
adjoint and the comparison functor to the algebras of the induced monad is an equivalence.

Asks left out: the second conjecture (ℕ-modules are monadic over Set), the third item on
composing the two monads, and the edited questions about a distributive law (the last ones are
open-ended).

The question had no accepted answer and no posted answer when read on 2026-11-29 UTC. Its
comments concern the composition of the two monads and the meaning of ℕ-module, not this first
conjecture. The answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_332874

open CategoryTheory

theorem main : Nonempty (MonadicRightAdjoint (forget (ModuleCat.{0} ℂ))) := by
  sorry

end OMA.S_mo_332874
