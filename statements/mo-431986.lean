import Mathlib

/-!
# Maximum modulus principle for vector-valued holomorphic maps

The question asks about the maximum modulus principle for vector-valued functions of several
complex variables (as used for polynomial maps `ℂⁿ → ℂⁿ` by Shub and Smale). Formalized here: that
principle: if `f` is complex differentiable on a connected open set `U` of a complex normed space
and `‖f‖` attains its maximum on `U` at `c`, then `‖f‖` is constant on `U`.

Source: https://mathoverflow.net/questions/431986
-/

namespace OMA.S_mo_431986

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (U : Set E) (c : E), IsPreconnected U → IsOpen U → DifferentiableOn ℂ f U →
    c ∈ U → IsMaxOn (fun x => ‖f x‖) U c → ∀ x ∈ U, ‖f x‖ = ‖f c‖ := by
  sorry

end OMA.S_mo_431986
