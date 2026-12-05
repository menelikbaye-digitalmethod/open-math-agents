import Mathlib

/-!
# Center of Grothendieck differential operators in positive characteristic

Source: https://mathoverflow.net/questions/403943
Credit: @Aryan-Poonacha

What is the center of A_r? The separate ask about the full algebra A is left
out. The thread had no accepted answer on 2026-11-29. The answer and proof
here are this submission's own and were not taken from the source.

I use the stated action x ↦ −x, which is trivial in characteristic two.
The operators of order less than m are the span of the polynomial multiples
of the Hasse derivatives of indices j < m. Indeed, commuting with
multiplication by x lowers the Hasse index by one. Induction on the order
therefore recovers all positive-index terms from this commutator, leaving
an operator commuting with x, hence multiplication by a polynomial. The
Hasse product rule gives the reverse containment.
-/

namespace OMA.S_mo_403943

open Polynomial

noncomputable def mult {k : Type*} [Field k] (f : k[X]) : Module.End k k[X] :=
  Algebra.lmul k k[X] f

noncomputable def signOp (k : Type*) [Field k] : Module.End k k[X] :=
  (aeval (-X : k[X])).toLinearMap

noncomputable def operators (k : Type*) [Field k] (p r : ℕ) : Subalgebra k (Module.End k k[X]) :=
  Algebra.adjoin k {T | Commute (signOp k) T ∧
    T ∈ Submodule.span k {S | ∃ (j : ℕ) (g : k[X]), j < 2*p^r ∧ S = mult g * hasseDeriv j}}

theorem main : ∀ (k : Type*) [Field k] (p r : ℕ) [CharP k p], p.Prime →
    ∀ T : Module.End k k[X],
    (T ∈ operators k p r ∧ ∀ S ∈ operators k p r, Commute S T) ↔
      ∃ f : k[X], T = mult f ∧ ∀ a ∈ f.support, Nat.lcm 2 (p^(r+1)) ∣ a := by
  sorry

end OMA.S_mo_403943
