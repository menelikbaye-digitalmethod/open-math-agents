import Mathlib

/-!
# MathOverflow 413704: In what sense the discrete difference operation is almost self-adjoint?

Source: https://mathoverflow.net/questions/413704
Credit: @YevhenDiachenko0

The post discretizes `[0,1]` to `B_N = {0, 1/N, ..., 1}`, takes `M(B_N)` = functions `f : B_N → ℂ`
with `f(0) = f(1)`, the inner product `⟨f,g⟩ = (1/N) ∑_{x ∈ B_N} f(x) conj(g(x))`, and the operator
`(i∂^N f)(x) = iN[f(x+1/N) - f(x)]`. It asks whether there is an almost orthonormal basis of
`M(B_N)` consisting of eigenvectors of `i∂^N`.

Conventions. A function in `M(B_N)` is periodic, so it is modelled as a function on `ZMod N`
(the point `j/N` is the class of `j`; the points `0` and `1` are the same class, and `x + 1/N`
wraps around, which is the only way to read `f(1 + 1/N)`). `innerLit` is the inner product exactly
as displayed: the sum runs over the `N+1` points of `B_N`, so the common value at `0` and `1` is
counted twice. `innerPer` is the periodic inner product counting each class once (the reading for
which the adjoint formula of the post holds). The statement covers both readings: there is a basis
of eigenvectors that is exactly orthonormal for `innerPer` and whose Gram matrix for `innerLit`
differs from the identity by at most `1/N` in every entry (this is the meaning given here to
almost orthonormal, for every `N ≥ 1`).
-/

namespace OMA.S_mo_413704

open scoped ComplexConjugate

/-- The operator `i∂^N`: `(i∂^N f)(x) = i N (f(x + 1/N) - f(x))` on periodic functions. -/
noncomputable def diffOp (N : ℕ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun x => Complex.I * (N : ℂ) * (f (x + 1) - f x)

/-- The inner product as displayed in the post: `(1/N) ∑_{x ∈ B_N} f(x) conj(g(x))`, the sum over
the `N+1` points `0, 1/N, ..., 1` (the value at `0 = 1` appears twice). -/
noncomputable def innerLit (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  (1 / (N : ℂ)) * (∑ x : ZMod N, f x * conj (g x) + f 0 * conj (g 0))

/-- The periodic inner product, each point of the discrete circle counted once. -/
noncomputable def innerPer (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  (1 / (N : ℂ)) * ∑ x : ZMod N, f x * conj (g x)

theorem main : ∀ (N : ℕ) [NeZero N],
    ∃ b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ),
      (∀ k, ∃ μ : ℂ, diffOp N (b k) = μ • b k) ∧
      (∀ k l, innerPer N (b k) (b l) = if k = l then 1 else 0) ∧
      (∀ k l, ‖innerLit N (b k) (b l) - (if k = l then 1 else 0)‖ ≤ 1 / (N : ℝ)) := by
  sorry

end OMA.S_mo_413704
