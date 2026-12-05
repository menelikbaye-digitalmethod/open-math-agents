import Mathlib

/-!
# Can $w^2+bx^2+cy^2+dz^2$ be universal over a sparse subset of $\mathbb N$?

Source: https://mathoverflow.net/questions/504012
Credit: @0jz

Zhi-Wei Sun (MathOverflow, 18 Nov 2025). Here $\mathbb N=\{0,1,2,\ldots\}$.
Fix $b,c,d\in\mathbb N$ with $1\le b\le c\le d$. A subset $S$ of $\mathbb N$ is called
$(b,c,d)$-universal if
$$\{w^2+bx^2+cy^2+dz^2:\ w,x,y,z\in S\}=\mathbb N,$$
and sparse if
$$\lim_{x\to+\infty}\frac{|\{n\le x:\ n\in S\}|}{x}=0.$$
The question asks: whether for some positive integers $b\le c\le d$ there is a sparse
subset $S$ of $\mathbb N$ that is $(b,c,d)$-universal.

Formalization notes:
* `Universal b c d S` unfolds the set equality: the set on the left is by construction a
  subset of `ℕ`, so the equality with `ℕ` says exactly that every `n : ℕ` is
  `w^2 + b*x^2 + c*y^2 + d*z^2` for some `w, x, y, z ∈ S`.
* `Sparse S` is the limit of the question verbatim: `x` is a real variable tending to
  `+∞`, and `|{n ≤ x : n ∈ S}|` counts the members of `S` among the integers `n ≤ x`
  (equivalently, `n ≤ ⌊x⌋`).
* `main` is the QUESTION itself: the existence of positive integers `b ≤ c ≤ d` and of a
  sparse, `(b,c,d)`-universal subset `S` of `ℕ`.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_504012

/-- `S` is a `(b,c,d)`-universal set: every natural number `n` can be written as
`w^2 + b*x^2 + c*y^2 + d*z^2` with `w, x, y, z ∈ S`; equivalently,
`{w^2 + b*x^2 + c*y^2 + d*z^2 : w, x, y, z ∈ S} = ℕ`. -/
def Universal (b c d : ℕ) (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, w ∈ S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
    n = w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2

open scoped Classical in
/-- `S` is sparse: `lim_{x → +∞} |{n ≤ x : n ∈ S}| / x = 0`, with `x` ranging over the
reals, exactly as in the question. -/
def Sparse (S : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun x : ℝ =>
      (((Finset.Iic (Int.toNat (Int.floor x))).filter (fun n => n ∈ S)).card : ℝ) / x)
    Filter.atTop (nhds 0)

/-- The QUESTION of MathOverflow 504012: whether for some positive integers `b ≤ c ≤ d`
there is a sparse subset `S` of `ℕ` such that `S` is `(b,c,d)`-universal. -/
theorem main :
    ∃ b c d : ℕ, 1 ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      ∃ S : Set ℕ, Sparse S ∧ Universal b c d S := by
  sorry

end OMA.S_mo_504012
