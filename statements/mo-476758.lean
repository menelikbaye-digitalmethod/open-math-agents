import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $S^{n}(V)$ is "approximately" $V$ when $n$ goes to infinity (in the setting of normed space)

Source: https://mathoverflow.net/questions/476758

Let `B` be a separable Banach space, `(v_i)_{i ∈ ℕ}` a linearly independent family and
`V = span (v_i)`. Let `S : B → B` be a continuous linear surjective map such that

* `S^n(V)` is dense in `B` for all `n ∈ ℕ`, and
* `S^{n+1}(v_n) = v_n` for every `n`.

Does it follow that `V` is dense in `B`? In an edit the asker adds that `B` is a Hilbert space,
namely a real sequence space with a weighted inner product, that `S` is the left shift on `B`,
and that the operator norm of `S` is greater than `1`.

Translation choices.
* We state the question in the setting of the edit, which is the most special one: the weighted
  sequence space `ℓ²_w = {x : ℕ → ℝ | ∑ w_k x_k² < ∞}` with inner product `∑ w_k x_k y_k` for
  positive weights `w`, and `S` the left shift `(S x)_k = x_{k+1}`. A negative answer in this
  setting is also a negative answer to the general Banach space question.
* `ℓ²_w` is identified with `ℓ² = lp (fun _ : ℕ => ℝ) 2` by the unitary map
  `x ↦ (√(w_k) x_k)_k`. Under this identification the left shift becomes
  `(S a)_k = √(w_k / w_{k+1}) a_{k+1}`. The hypotheses that `S` is a continuous linear map of
  `ℓ²_w` to itself, surjective, and of norm `> 1`, are assumed explicitly.
* The first bullet is read for `n ≥ 1`: for `n = 0` it would already say that `V` is dense.
* `main` is the affirmative answer.
-/

namespace OMA.S_mo_476758

/-- The real Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

theorem main :
    ∀ (w : ℕ → ℝ), (∀ k, 0 < w k) →
    ∀ (S : L2 →L[ℝ] L2), (∀ a k, S a k = Real.sqrt (w k / w (k + 1)) * a (k + 1)) →
      Function.Surjective S → 1 < ‖S‖ →
    ∀ v : ℕ → L2, LinearIndependent ℝ v →
      (∀ n, (⇑S)^[n + 1] (v n) = v n) →
      (∀ n, 1 ≤ n → Dense ((⇑S)^[n] '' (Submodule.span ℝ (Set.range v) : Set L2))) →
      Dense (Submodule.span ℝ (Set.range v) : Set L2) := by
  sorry

end OMA.S_mo_476758
