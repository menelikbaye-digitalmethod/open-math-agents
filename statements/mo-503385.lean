import Mathlib

/-!
# On norms such that $(x_n)$ weakly convergent to $x$ and $\|x_n\|\to \|x\|$ imply $\|x_n-x\|\to 0$

Source: https://mathoverflow.net/questions/503385
Credit: @bry789123-star

The post calls a norm on `X` nice if each sequence `(x_n)` weakly convergent to `x`
with `‖x_n‖ → ‖x‖` is norm convergent, and states that it is easy to check that the
norm of a pre-Hilbert space is nice.  This is that statement, for a real or complex
inner product space (not assumed complete); weak convergence means convergence under
every continuous linear functional.  The post's wider question (which properties of
a norm imply that it is nice) and its two negative examples are not stated here.
-/

namespace OMA.S_mo_503385

theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : ℕ → E) (l : E),
    (∀ f : E →L[𝕜] 𝕜, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f l))) →
    Filter.Tendsto (fun n => ‖x n‖) Filter.atTop (nhds ‖l‖) →
    Filter.Tendsto (fun n => ‖x n - l‖) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_503385
