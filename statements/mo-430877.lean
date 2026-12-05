import Mathlib

/-!
# A polynomial curve with explicitly computed length

For P(x,y)=x²+y²−1, the unit circle is parametrized by (cos t,sin t),
0≤t≤2π. Its speed is one, and the integral of its speed over this
parameter interval is 2π. This is a concrete one-dimensional example for
the question about volume from polynomial equations. We formalize the
curve equation, the two derivatives and the speed integral.

Source: https://mathoverflow.net/questions/430877
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_430877

open MeasureTheory

theorem main : (∀ t : ℝ, (Real.cos t)^2+(Real.sin t)^2=1 ∧
    HasDerivAt Real.cos (-Real.sin t) t ∧ HasDerivAt Real.sin (Real.cos t) t) ∧
    (∫ t in (0 : ℝ)..(2*Real.pi), Real.sqrt ((-Real.sin t)^2+(Real.cos t)^2)) = 2*Real.pi := by sorry

end OMA.S_mo_430877