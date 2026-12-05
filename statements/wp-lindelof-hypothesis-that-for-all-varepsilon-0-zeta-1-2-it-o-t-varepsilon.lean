import Mathlib

/-!
# Lindelöf hypothesis

Source: https://en.wikipedia.org/wiki/Lindelöf_hypothesis
Credit: @Folqr

**The conjecture (Wikipedia, Lindelöf hypothesis).** For every ε > 0,
ζ(1/2 + it) = O(t^ε) as t tends to infinity; equivalently, since ε can be
replaced by a smaller value, for every ε > 0, ζ(1/2 + it) = o(t^ε).
The catalogue entry records the little-o form, which is what we state:
the two forms are equivalent because ε may be replaced by ε/2.

Conventions: t ranges over positive reals tending to +∞; |ζ(1/2 + it)| is
the standard complex absolute value (`Norm.norm`).  The zero at t = 0 of the
ratio is irrelevant: the Tendsto statement only constrains arbitrarily large t.
The equivalent critical-line exponent form μ(1/2) = 0 is noted on the source
page and is not needed here.
-/

namespace OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon

open Complex Filter
open scoped Topology

/-- **The Lindelöf hypothesis**: for every ε > 0, ζ(1/2 + it) = o(t^ε) as
t → +∞, i.e. |ζ(1/2 + it)| / t^ε tends to 0. -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t : ℝ => ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ / (t : ℝ) ^ ε)
        atTop (𝓝 0) := by
  sorry

end OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon
