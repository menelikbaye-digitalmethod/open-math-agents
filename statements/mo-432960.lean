import Mathlib

/-!
# An ultrafilter on the first uncountable ordinal with a Fubini product property

Source: https://mathoverflow.net/questions/432960
Credit: @Aryan-Poonacha

Is there an ultrafilter $\mathcal{F}$ on $\omega_1$ such that $\{ \eta < \omega_1 \mid \{n< \omega \mid \{\alpha < \omega_1 \mid f_\eta(n) < f_\alpha(n) \} \in \ \mathcal{F} \} \in U \} \in \mathcal{F}$ ?
No other asks are left out.
The index order is the initial ordinal of cardinality ℵ₁. Strict increase
modulo U means that U contains the coordinates witnessing each comparison.
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_432960

abbrev Index := (Cardinal.aleph.{0} 1).ord.ToType

theorem main : ∀ (U : Ultrafilter ℕ) (f : Index → ℕ → ℝ),
    (∀ a b : Index, a < b → {n : ℕ | f a n < f b n} ∈ U) →
    ∃ F : Ultrafilter Index,
      {η : Index | {n : ℕ | {a : Index | f η n < f a n} ∈ F} ∈ U} ∈ F := by
  sorry

end OMA.S_mo_432960
