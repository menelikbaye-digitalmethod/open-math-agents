import Mathlib

/-!
# Regular conjugacy classes and irreducible representations in the infinite, projective case

Source: https://mathoverflow.net/questions/384907
Credit: @bry789123-star

The post takes an algebraically closed field `k`, a group `G` and a multiplier
`α : G × G → k^*` (a normalised 2-cocycle), calls `a ∈ G` `α`-regular if
`α(x,a) = α(a,x)` for all `x` in the centraliser of `a`, and notes that conjugation
preserves `α`-regularity (so that one may speak of `α`-regular conjugacy classes).
This is that note: if `a` is `α`-regular then so is `g a g⁻¹` for every `g`.
The post's questions (how the number of irreducible projective `α`-representations
relates to the number of `α`-regular classes for infinite `G`) are not stated here.
-/

namespace OMA.S_mo_384907

theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k] (G : Type*) [Group G]
    (α : G → G → kˣ),
    (∀ s t r : G, α s t * α (s * t) r = α s (t * r) * α t r) →
    (∀ s : G, α 1 s = 1 ∧ α s 1 = 1) →
    ∀ a g : G, (∀ x : G, x * a = a * x → α x a = α a x) →
      ∀ x : G, x * (g * a * g⁻¹) = (g * a * g⁻¹) * x →
        α x (g * a * g⁻¹) = α (g * a * g⁻¹) x := by
  sorry

end OMA.S_mo_384907
