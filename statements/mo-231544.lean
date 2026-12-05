import Mathlib

/-!
# For self-adjoint $T$ on $L^2(\mathbb{R}^n)$, when does $(1 + |x|)^{-1} (T - i \varepsilon)^{-1}(1 + |x|)^{-1}$ have a limit as $\varepsilon \to 0$?

Source: https://mathoverflow.net/questions/231544
Credit: @pankajarm

What is stated: the answer to the question is no, already for n = 1 and a bounded T. There are
bounded operators T and W on L^2(R) (complex valued, Lebesgue measure) such that T is self-adjoint,
W is multiplication by the weight (1 + |x|)^(-1), the weighted resolvents
W (T - i eps)^(-1) W have operator norm at most 1 for every eps in (0, 1], and yet they have no
limit in the operator norm (uniform) topology as eps tends to 0 from above.
Reading choices: n = 1. The question allows a possibly unbounded T; a bounded T is a special case of
that and is enough for a counterexample. The resolvent (T - i eps)^(-1) is written
Ring.inverse (T - (eps * I) • 1) in the algebra of bounded operators; for a bounded self-adjoint T and
real eps different from 0 the operator T - i eps is invertible, so this is the true inverse. Products
of operators are compositions. W is pinned down by its almost everywhere values on every f. The
uniform bound M of the question is taken to be 1. The limit eps -> 0 is taken along eps > 0.
Asks left out: dimensions n > 1 are not treated. The second ask (an arbitrary bounded operator B in
place of the weight) is also answered no by the same example, since the weight is one such B.
How it is settled: refuted in the proof file by T = multiplication by (1 + |x|)^(-2); the weighted
resolvent is multiplication by t / (t - i eps) with t = (1 + |x|)^(-2), which is bounded by 1 but
not Cauchy in operator norm as eps -> 0.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_231544

/-- The complex Hilbert space `L^2(ℝ)` for Lebesgue measure. -/
abbrev H : Type := Lp ℂ 2 (volume : Measure ℝ)

theorem main :
    ∃ T W : H →L[ℂ] H, IsSelfAdjoint T ∧
      (∀ f : H, (W f : ℝ → ℂ) =ᵐ[volume] fun x => (((1 + |x|)⁻¹ : ℝ) : ℂ) * f x) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖W * Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W‖ ≤ 1) ∧
      ¬ ∃ L : H →L[ℂ] H,
        Tendsto
          (fun ε : ℝ => W * Ring.inverse (T - ((ε : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) * W)
          (𝓝[>] 0) (𝓝 L) := by sorry

end OMA.S_mo_231544
