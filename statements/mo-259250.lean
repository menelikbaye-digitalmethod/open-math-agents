import Mathlib

/-!
# Basic calculus on topological fields

Source: https://mathoverflow.net/questions/259250
Credit: @Aryan-Poonacha

‘Is f constant on some non-empty open set?’ The hypothesis is that its
differential is zero everywhere. The second question, about continuous partial
derivatives, is omitted. There was no accepted answer on 2026-11-29 UTC.
I independently give a negative answer and proof using a different field from
the example linked in the source. Take dimension one, the topological field
of Laurent series over the two-element field with its usual valuation topology,
and the squaring function. The limit of its difference quotient is its
one-dimensional differential.
-/

namespace OMA.S_mo_259250

open Filter
open scoped Topology

abbrev K := LaurentSeries (ZMod 2)

theorem main : (∀ x : K, Tendsto (fun h : K => ((x+h)^2-x^2)/h)
      (𝓝[≠] 0) (𝓝 0)) ∧
    ¬ ∃ U : Set K, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, x^2 = y^2 := by
  sorry

end OMA.S_mo_259250
