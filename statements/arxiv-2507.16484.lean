import Mathlib

namespace OMA.S_arxiv_2507_16484

/-!
# Can the block Lanczos Ritz selection always satisfy the continuation bounds?

Dorota Šimonová and Petr Tichý, arXiv:2507.16484v1, Sections 4–6.
This is a necessary instance of the open question after (36). It uses block
size two and two iterations of Algorithm 1, with round-to-nearest binary
arithmetic and unit roundoff t/2, where t = 2⁻ᵐ and m ≥ 14.

The ambient standard vectors a, c, d precede seven further coordinates.
The unit vector b in the seven-coordinate block has entries
(1/2,1/2,1/2,1/4,1/4,1/4,1/4). The input block is (a,b).
The symmetric matrix has couplings 2 between a and each of b,c, a coupling
1 between c and d, and diagonal -1 on c and 1+4t on the seven-coordinate
block. In that block also add t² on the undirected pairs (0,1) and (1,3),
with coordinates numbered starting at zero. In exact arithmetic the four
vectors a, b, Aa, Ab are independent because the extra block contribution
to Ab is not proportional to b. The same perturbation makes the exact
three-block Krylov space full: the vectors b, Eb, E²b are independent, where
E is the symmetric 0–1 matrix of these two undirected pairs.

The t² entries round away in the products Ab. Dot products sum from left
to right. For the diagonal coefficient of a computed product (1+kt)b,
the increments have weights bᵢ². Halfway cases are rounded to even. The
base partial sums are multiples of 1/16 and have even grid indices.
The offset calculation below therefore uses the spacing of the current
binade divided by t. It gives α₁ on b equal to 1+3t and the first residual
columns (2c,tb). Normalizing the orthogonal columns gives v₂=(c,b) and
β₂=diag(2,t), a positive pivot. In Step 2 the diagonal subtraction on b
gives (1+3t)b and the dot product gives 1+2t. The residual columns are
(d,2a+tb), both nonzero. The rounded norm of the second column is 2 and
the rounded third block times its triangular factor reproduces this
residual exactly.

In the coordinate order (a,b,c,d), the map from Ritz eigenvectors to
physical Ritz vectors identifies the b columns of the two blocks. If
both the first term in (35) and (36) are small, every vector in the
selected span has small pairing with 2a+tb relative to its norm, and c
is close to that span. For the second implication, d is orthogonal to
every physical Ritz vector and to 2a+tb. Thus projecting the residual
as in (19) keeps its first column d and its second column orthogonal to d.
The first column of v₂β₃ᵀ in (36) is then c up to sign. The statement tests these two necessary bounds with fixed
tolerance 1/10000, uniformly for all sufficiently small roundoffs.
-/

def roundEven (x : ℚ) : ℤ :=
  let a := x.num / (x.den : ℤ)
  let r := x - a
  if r < 1/2 then a else if 1/2 < r then a+1 else if a % 2 = 0 then a else a+1

def diagonalOffset (k : ℚ) : ℚ :=
  ([(1/4, 1/4), (1/4, 1/2), (1/4, 1/2),
    (1/16, 1/2), (1/16, 1/2), (1/16, 1/2), (1/16, 1)] : List (ℚ × ℚ)).foldl
    (fun r (w, spacing) => spacing * roundEven ((r + k * w) / spacing)) 0

abbrev Vec := Fin 4 → ℝ

def dot (x y : Vec) : ℝ := ∑ i, x i * y i

def lift (x : Vec) : Vec := ![x 0, x 1 + x 3, x 2, 0]

def tail (t : ℝ) : Vec :=
  ![2, t * ((diagonalOffset 4 - diagonalOffset (diagonalOffset 4) : ℚ) : ℝ), 0, 0]

def current : Vec := ![0, 0, 1, 0]

def eig (t : ℝ) (x : Vec) (l : ℝ) : Prop :=
  let a : ℝ := diagonalOffset 4
  let b : ℝ := diagonalOffset (diagonalOffset 4)
  let g := (4-a)*t
  2 * (x 1 + x 2) = l * x 0 ∧
  2 * x 0 + (1 + a * t) * x 1 + g * x 3 = l * x 1 ∧
  2 * x 0 - x 2 = l * x 2 ∧
  g * x 1 + (1 + b * t) * x 3 = l * x 3

def within (t D : ℝ) (s : Fin 4 → Vec) (I : Finset (Fin 4)) : Prop :=
  let W := Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4))))
  (∀ v ∈ W, dot (tail t) v ^ 2 ≤ D ^ 2 * dot v v) ∧
  ∃ v ∈ W, dot (v - current) (v - current) ≤ D ^ 2

def continuationBounds : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ max 14 m₀,
    let t : ℝ := (1/2)^m
    ∀ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig t (s i) (l i)) →
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) →
      ∃ I : Finset (Fin 4), within t (1/10000) s I

theorem main : continuationBounds := by sorry

end OMA.S_arxiv_2507_16484
