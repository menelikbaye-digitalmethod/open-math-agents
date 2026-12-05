import Mathlib

/-!
# A question on variational derivatives?

Source: https://mathoverflow.net/questions/104802

Let `m = u - u_xx`. MathOverflow 104802 asks whether the variational derivatives satisfy
`δ / δu = (1 - ∂_xx) (δ / δm)`.

Because `1 - ∂_xx` is linear and formally self-adjoint, the answer is yes:
1. On any interval `[a, b]` (`a ≤ b`), for `C^2` functions `g, v : ℝ → ℝ` with
   `v a = 0`, `v b = 0`, `deriv v a = 0`, `deriv v b = 0`, two integrations by parts give
   `∫ x in a..b, g x * (v x - deriv (deriv v) x) = ∫ x in a..b, (g x - deriv (deriv g) x) * v x`.
   Consequently, if a functional `F : (ℝ → ℝ) → ℝ` has Gateaux variational derivative `g` at
   `m := fun x => u x - deriv (deriv u) x` over `[a, b]`, then `F̃ u := F (fun x => u x - deriv (deriv u) x)`
   has Gateaux variational derivative `(1 - ∂_xx) g = fun x => g x - deriv (deriv g) x` at `u`
   for all `C^2` variations `v` vanishing to first order at `a` and `b`.
2. On the full real line `ℝ`, for any `C^2` function `g` and any compactly supported `C^2`
   variation `v : ℝ → ℝ`,
   `∫ x : ℝ, g x * (v x - deriv (deriv v) x) = ∫ x : ℝ, (g x - deriv (deriv g) x) * v x`,
   and the corresponding Gateaux variational derivative of `F̃` at `u` equals `(1 - ∂_xx) g`.
-/

namespace OMA.S_mo_104802

theorem main :
    (∀ (a b : ℝ), a ≤ b → ∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∫ x in a..b, g x * (v x - deriv (deriv v) x)) =
        ∫ x in a..b, (g x - deriv (deriv g) x) * v x) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v →
      v a = 0 → v b = 0 → deriv v a = 0 → deriv v b = 0 →
      (∀ w : ℝ → ℝ, Continuous w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x in a..b, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x in a..b, (g x - deriv (deriv g) x) * v x) 0) ∧
    (∀ (g v : ℝ → ℝ),
      ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∫ x : ℝ, g x * (v x - deriv (deriv v) x)) =
        ∫ x : ℝ, (g x - deriv (deriv g) x) * v x) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (u g v : ℝ → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 g → ContDiff ℝ 2 v → HasCompactSupport v →
      (∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
        HasDerivAt (fun t : ℝ => F (fun x => (u x - deriv (deriv u) x) + t * w x))
          (∫ x : ℝ, g x * w x) 0) →
      HasDerivAt (fun t : ℝ => F (fun x => (u x + t * v x) -
        deriv (deriv (fun y => u y + t * v y)) x))
        (∫ x : ℝ, (g x - deriv (deriv g) x) * v x) 0) := by
  sorry

end OMA.S_mo_104802
