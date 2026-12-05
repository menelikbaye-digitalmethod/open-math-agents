import Mathlib

/-!
# A self-avoiding walk on the Manhattan lattice can only be trapped next to its starting point

Source: https://arxiv.org/abs/1803.06728 (Tom Kennedy, A non-intersecting random walk on the Manhattan
lattice and SLE_6, Section 2, Definition and equivalent forms of the model; the argument is credited
there to P. C. Hemmer and S. Hemmer, Trapping of genuine self-avoiding walks, 1986)

> The Manhattan lattice is an oriented square lattice in which the orientations are constant along
> horizontal and vertical lines and alternate as we move up or down from a horizontal line or right or
> left from a vertical line. So if the walk is at ω(n) at time n, there are at most two possibilities
> for ω(n+1). [...]
> Our model is a random walk on the Manhattan lattice which is not allowed to visit a site more than
> once. [...] If both of the two possible sites for the next step of the walk have been visited before,
> the walk will be trapped. Hemmer and Hemmer showed that this can only happen when the site is a
> nearest neighbor of the starting point of the walk. We will repeat their argument.

What is stated: let ω(0), ω(1), …, ω(n) be a walk on the Manhattan lattice (each step follows the
orientation of a bond) that visits no site twice. If both sites to which the walk could step from ω(n)
have already been visited (are among ω(0), …, ω(n−1)), then ω(n) is a nearest neighbor of the starting
point ω(0). The conclusion is stated in the slightly stronger form that ω(0) is one of the two sites to
which the walk could step from ω(n) (this is what the argument proves), together with the literal form
|x(ω(n)) − x(ω(0))| + |y(ω(n)) − y(ω(0))| = 1. This is a deterministic statement about every such
path, so it covers every trajectory of the random walk.

Conventions: sites are `ℤ × ℤ`. The horizontal line at height y is oriented in the +x direction when y
is even and in the −x direction when y is odd; the vertical line at abscissa x is oriented in the +y
direction when x is even and in the −y direction when x is odd (this fixes one of the four
symmetric choices of orientations; the others are obtained by reflections). So from a site p the walk
can step to `hstep p` (along the horizontal bond) or to `vstep p` (along the vertical bond). The walk is
a function `ω : ℕ → ℤ × ℤ` of which only the values at times 0, …, n matter; visiting no site twice
means that ω is injective on {0, …, n}.
-/

namespace OMA.S_arxiv_1803_06728

/-- Direction (±1) of the horizontal line at height `y`. -/
def hdir (y : ℤ) : ℤ := if y % 2 = 0 then 1 else -1

/-- Direction (±1) of the vertical line at abscissa `x`. -/
def vdir (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

/-- The step along the oriented horizontal bond out of `p`. -/
def hstep (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + hdir p.2, p.2)

/-- The step along the oriented vertical bond out of `p`. -/
def vstep (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + vdir p.1)

theorem main : ∀ (n : ℕ) (ω : ℕ → ℤ × ℤ),
    (∀ k < n, ω (k + 1) = hstep (ω k) ∨ ω (k + 1) = vstep (ω k)) →
    (∀ i ≤ n, ∀ j ≤ n, ω i = ω j → i = j) →
    (∃ i < n, ω i = hstep (ω n)) →
    (∃ i < n, ω i = vstep (ω n)) →
    (hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0) ∧
      |(ω n).1 - (ω 0).1| + |(ω n).2 - (ω 0).2| = 1 := by
  sorry

end OMA.S_arxiv_1803_06728
