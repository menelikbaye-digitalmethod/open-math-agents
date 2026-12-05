import Mathlib

/-!
# On a special continuous extension of Sylvester's Theorem

Source: https://mathoverflow.net/questions/339875 (student, 4 September 2019)
Credit: @sobrien032

Question. I would be interested in the validity of a special continuous extension of Sylvester's classic result. Can anyone either prove or disprove the next statement?

> Statement to be proved/disproved. Let $\left\{  \varphi_{j}\right\}  _{j=0}^{m}$ be a sequence of strictly
>   increasing real numbers and consider the function
>   \begin{equation}
> p\left(  u\right)  =\sum_{j=0}^{m}a_{j}\left(  \left(  u-\varphi_{j}\right)
> ^{2}\right)  ^{q+\alpha},~u\in\mathbb{R},\label{eq:q_alpha_function}%
> \end{equation}
>   where $q\in\mathbb{N}_{\geq1}$, $\alpha\in\left(  0,1\right)  $, while the
>   sequence $\left\{  a_{j}\right\}  _{j=0}^{m}$ consists of non-zero real
>   numbers. Then,
>   \begin{equation}
> Z\left(  p\right)  \leq S^{-}\left\{  a_{0},a_{1},\ldots,a_{m},a_{0}\right\}.
> \end{equation}

`main` states the proposed inequality with the distinct-zero count expressly allowed in
the final remark.

Conventions:
* The shifts `φ` and coefficients `a` are indexed by `Fin (m + 1)`, in order from 0 to m.
  The shifts are strictly increasing and every coefficient is nonzero. At least two shifts
  are required (`1 ≤ m`): for a single shift the post's own classical theorem and its remark
  on `α ∈ {0, 1}` would already be false, so the post's statements concern `m ≥ 1`.
* `p` is defined on all of ℝ, including the shifts. The squared difference is the
  base of `Real.rpow`, and the exponent is the real sum of the cast of `q` and `α`.
  The natural number `q` is at least 1, and `0 < α < 1`.
* `signChanges` counts adjacent products that are strictly negative. Addition of 1
  on `Fin (m + 1)` is cyclic, so the final comparison is from `a_m` to `a_0`.
  All coefficients are nonzero, so discarding zeros leaves the sequence unchanged.
* `Set.encard` counts each distinct real zero once, with value ∞ for an infinite zero
  set. The remark expressly permits this count because the proposed function may
  lack smoothness at the shifts. The classical polynomial theorem and the remarks
  about the endpoint exponents provide background. The question asks for the real-power
  inequality at interior exponents.
-/

namespace OMA.S_mo_339875

open scoped ENat

/-- The real-power sum in the proposed extension. -/
noncomputable def p {m : ℕ} (q : ℕ) (α : ℝ) (φ a : Fin (m + 1) → ℝ) (u : ℝ) : ℝ :=
  ∑ j, a j * Real.rpow ((u - φ j) ^ (2 : ℕ)) ((q : ℝ) + α)

open Classical in
/-- For nonzero coefficients, the sign changes after appending the first coefficient. -/
noncomputable def signChanges {m : ℕ} (a : Fin (m + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun j => a j * a (j + 1) < 0).card

/-- The proposed bound on the number of distinct real zeros. -/
theorem main :
    ∀ (m q : ℕ) (α : ℝ) (φ a : Fin (m + 1) → ℝ),
      1 ≤ m → 1 ≤ q → 0 < α → α < 1 → StrictMono φ → (∀ j, a j ≠ 0) →
        ({u : ℝ | p q α φ a u = 0}).encard ≤ (signChanges a : ℕ∞) := by
  sorry

end OMA.S_mo_339875
