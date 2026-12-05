import Mathlib

/-!
# Happy ending problem - why not a proof by induction? (cont)

Source: https://mathoverflow.net/questions/429884 (Juan Moreno, 6 September 2022)
Credit: @sobrien032

Question. “Every set $X$ of $2^{n-2}$ points in general position in the plane either contains
some $n$-structure, or every point in the set belong to $2^{n-2}-1$ structures of $(n-1)$ points.”

For the proposed induction, the question says that “adding $m$ points from $X_2$ into $X_1$
causes that each point of the new set” belongs “to $2^{n-2}-1+(m-1)$ structures of $n$ points”
except at the full union, when “each point in $X_3$, which has $2^{n-1}$ points, belongs to
$2^{n-1}-1$ structures of $n$ points.” It asks for “any help to prove (or disprove) the conjecture,
discusse the inductive step sketch, and any hint of how (if possible) to proceed with the inductive
step, using the sketch proposed or other better / simpler.”

`main` states the conjecture and the necessary growth rule proposed for its induction step.

Conventions:
* The ambient plane is `ℝ × ℝ`. `Admissible` means the point set is listed in strictly increasing
  order of x-coordinate in the chosen coordinates, and no three points are collinear. For a triple
  in that order, noncollinearity is precisely inequality of its two consecutive slopes.
* `slopes` takes the slope of each consecutive pair. A cup or cap is a list whose slopes form a
  strict increasing or decreasing chain, respectively. `structures` selects the size-`k` sublists
  with either property. The strict x order gives each subset a unique sublist and ensures that all
  slope denominators are nonzero. A two-point subset qualifies once, even though it is both a cup
  and a cap. `incidence` counts the selected subsets that contain the given point.
* The conjecture and sketch start at `n = 3`, the base case in the post. In the sketch, the two
  blocks have `2^(n-2)` points each with the stated per-point incidence. The indexed order in the
  post is represented by their strictly x-increasing concatenation, with the first `m` points of
  the second block appended to the first. The union is in general position. Avoiding an
  `(n+1)`-structure throughout the addition is equivalent to its absence from the full union.
  Under that condition the rule prescribes the per-point incidence for `1 ≤ m ≤ 2^(n-2)`,
  including the explicit full-union value.
  The endpoint formula gives the stated increment of two over the preceding prescribed count.
* The incidental paragraph describes the proposed growth as a consequence of the induction
  strategy. The conjecture and the concrete growth rule are stated here. The invitation for
  hints or a different proof strategy is methodological, and the classical Erdős–Szekeres
  conjecture is the motivation.
-/

namespace OMA.S_mo_429884

variable {K : Type*}

/-- The slope between two points with distinct x-coordinates. -/
def slope [Field K] (a b : K × K) : K := (b.2 - a.2) / (b.1 - a.1)

/-- Consecutive slopes in the order of the list. -/
def slopes [Field K] (X : List (K × K)) : List K := X.zipWith slope X.tail

/-- An x-ordered list of points in general position. -/
def Admissible [Field K] [LinearOrder K] (X : List (K × K)) : Prop :=
  X.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ T ∈ X.sublistsLen 3, (slopes T).IsChain (· ≠ ·)

/-- The subsets of size `k` whose slopes make a cup or cap. -/
def structures [Field K] [LinearOrder K] (k : ℕ) (X : List (K × K)) : List (List (K × K)) :=
  (X.sublistsLen k).filter fun T =>
    decide ((slopes T).IsChain (· < ·) ∨ (slopes T).IsChain (· > ·))

/-- The number of `k`-structures containing `p`. -/
def incidence [Field K] [LinearOrder K] (k : ℕ) (X : List (K × K)) (p : K × K) : ℕ :=
  ((structures k X).filter fun T => decide (p ∈ T)).length

/-- The conjecture in the question. -/
def IncidenceConjecture : Prop :=
  ∀ (n : ℕ) (X : List (ℝ × ℝ)), 3 ≤ n → Admissible X → X.length = 2 ^ (n - 2) →
    structures n X ≠ [] ∨ (∀ p ∈ X, incidence (n - 1) X p = 2 ^ (n - 2) - 1)

/-- The rule proposed for adding the points of the second block. -/
def InductionSketch : Prop :=
  ∀ (n : ℕ) (X₁ X₂ : List (ℝ × ℝ)), 3 ≤ n → Admissible (X₁ ++ X₂) →
    X₁.length = 2 ^ (n - 2) → X₂.length = 2 ^ (n - 2) →
    (∀ p ∈ X₁, incidence (n - 1) X₁ p = 2 ^ (n - 2) - 1) →
    (∀ p ∈ X₂, incidence (n - 1) X₂ p = 2 ^ (n - 2) - 1) →
    structures (n + 1) (X₁ ++ X₂) = [] →
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (n - 2) →
      let X₃ := X₁ ++ X₂.take m
      ∀ p ∈ X₃, incidence n X₃ p =
        if m = 2 ^ (n - 2) then 2 ^ (n - 1) - 1 else 2 ^ (n - 2) - 1 + (m - 1)

theorem main : IncidenceConjecture ∧ InductionSketch := by
  sorry

end OMA.S_mo_429884
