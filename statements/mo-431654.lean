import Mathlib

/-!
# Invariant subgroups of Z^m and commutativity

Source: https://mathoverflow.net/questions/431654
Credit: @xor2k

The question (MathOverflow 431654) reads, in part:
  Given a unimodular matrix A (of finite order).
  [...]
  My current idea goes as follows:
  I would like to show that G = {B in GL(m,Q) | Im AB = Im B} is a subgroup of GL(m,Q).
  [...]
  I am however stuck trying to show the two assertions about G being a group and
  C_GL(m,Q)(A) having finite index in G.

Here Im B = B Z^m is the image of the integer lattice Z^m under B. The asker writes Im AB = Im B,
i.e. the subgroup Im B is invariant under A.

What is stated: the first assertion of the asker, that for every unimodular integer matrix A of
finite order the set G is a subgroup of GL(m, Q). The main question of the post (existence of a
bound M with a matrix C such that BC commutes with A) is not stated: it is a different claim, which
the answer on the page proves by another route (finitely many Z-classes in a Q-class of integral
representations), without using that G is a group. The second assertion (finite index of the
centralizer in G) presupposes the first and is not stated.

Conventions:
* `A` is an integer `m × m` matrix; unimodular means that its determinant is a unit of `ℤ`
  (that is, equal to 1 or -1); of finite order means `A ^ k = 1` for some `k ≥ 1`.
* `lat B` is the set `B Z^m = {B v : v ∈ Z^m}` inside `ℚ^m`, for a rational matrix `B`.
* `G A` is the set of `B ∈ GL(m, ℚ)` with `lat (A B) = lat B`, where `A` is viewed as a rational
  matrix.
* Being a subgroup means: some subgroup of `GL(m, ℚ)` has `G A` as its underlying set.
-/

namespace OMA.S_mo_431654

/-- The lattice `B Z^m ⊆ ℚ^m` spanned by the columns of a rational matrix `B`. -/
def lat {m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ) : Set (Fin m → ℚ) :=
  Set.range fun v : Fin m → ℤ => Matrix.mulVec B (fun i => (v i : ℚ))

/-- The set `G = {B ∈ GL(m, ℚ) | Im AB = Im B}` of the question. -/
def G {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Set (GL (Fin m) ℚ) :=
  {B | lat (A.map (Int.cast : ℤ → ℚ) * (B : Matrix (Fin m) (Fin m) ℚ)) =
    lat (B : Matrix (Fin m) (Fin m) ℚ)}

/-- The first assertion of the asker: for every unimodular integer matrix `A` of finite order,
the set `G` is a subgroup of `GL(m, ℚ)`. -/
theorem main :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), IsUnit A.det → (∃ k : ℕ, 0 < k ∧ A ^ k = 1) →
      ∃ H : Subgroup (GL (Fin m) ℚ), (H : Set (GL (Fin m) ℚ)) = G A := by
  sorry

end OMA.S_mo_431654
