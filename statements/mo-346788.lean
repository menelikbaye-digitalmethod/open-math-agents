import Mathlib

/-!
# Dual space of ${\rm Lip}_0(\mathbb R^d)$

Source: https://mathoverflow.net/questions/346788
Credit: @lucataco

The question (asked by user128095) lets `Lip_0(R^d)` be the space of Lipschitz functions `F` on
`R^d` with `F(0) = 0`, a Banach space with the norm
`‖F‖ := sup_{x ≠ y} |F(x) - F(y)| / |x - y|`, and asks what its dual space is. It then gives the
motivation, in these words:

  Denote by `Λ ⊂ Lip_0(R^d)` the subset consisting of functions `F` of the form
  `F(x) = ∑_{i=1}^n f_i(v_i · x)`, where `f_i ∈ Lip_0(R)`, `v_i ∈ R^d`, `n ≥ 1`.
  I wish to show that `Λ` is dense in `Lip_0(R^d)`. To prove that, I wish to argue by
  contradiction using the Hahn-Banach theorem, while I do not know the dual space of
  `Lip_0(R^d)`.

In the comments the asker comes back to it: Finally back to my original question above, do you
think `Λ` is dense in `Lip_0(R^d)`?

Status on the page: there is no answer. In the comments Mateusz Kwaśnicki and Pietro Majer
describe the dual space (as a quotient of the dual of `L^∞(R^d, R^d)`), which is the title
question. On the density of `Λ`, Pietro Majer writes that he does not have an argument but
thinks that `Λ` is not dense; the page does not settle it.

What is stated here: the claim that the asker wishes to show, namely that `Λ` is dense in
`Lip_0(R^d)` for the norm above, for every dimension `d`. It is stated in the affirmative, as the
asker formulates it.

Encoding. `R^d` is `EuclideanSpace ℝ (Fin d)` with its Euclidean distance, and `v · x` is the
inner product. `Lip0 d` is the set of functions `F` with `F 0 = 0` that are Lipschitz for some
constant. `Lam d` is the set `Λ`: functions `x ↦ ∑ i, f i (v i · x)` for a finite family of
`f i` in `Lip_0(R)` and vectors `v i` (the empty family is allowed; it gives the zero function,
which is also obtained with one zero summand, so this is the same set as with `n ≥ 1`). Density
for the norm of the question is written out with `ε`: for every `F` in `Lip_0(R^d)` and every
`ε > 0` there is `G` in `Λ` with `‖F - G‖ ≤ ε`, and `‖F - G‖ ≤ ε` is spelled out as
`|(F x - G x) - (F y - G y)| ≤ ε * dist x y` for all `x, y`.

Not stated here: the title question (a description of the dual space of `Lip_0(R^d)`), which is
not a single precise claim.
-/

namespace OMA.S_mo_346788

/-- `Lip_0(R^d)`: the Lipschitz functions `F` on `R^d` with `F 0 = 0`. -/
def Lip0 (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {F | F 0 = 0 ∧ ∃ K : NNReal, LipschitzWith K F}

/-- The subset `Λ` of the question: the finite sums `x ↦ ∑ i, f i (v i · x)` with each `f i`
Lipschitz on `ℝ` with `f i 0 = 0` and each `v i` a vector of `R^d`. -/
def Lam (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {F | ∃ (n : ℕ) (f : Fin n → ℝ → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, f i 0 = 0 ∧ ∃ K : NNReal, LipschitzWith K (f i)) ∧
      ∀ x, F x = ∑ i, f i (inner ℝ (v i) x)}

theorem main : ∀ d : ℕ, ∀ F ∈ Lip0 d, ∀ ε : ℝ, 0 < ε →
    ∃ G ∈ Lam d, ∀ x y : EuclideanSpace ℝ (Fin d),
      |(F x - G x) - (F y - G y)| ≤ ε * dist x y := by
  sorry

end OMA.S_mo_346788
