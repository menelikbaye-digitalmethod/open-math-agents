import Mathlib

/-!
# Free affine actions of Borel subgroups

Source: https://mathoverflow.net/questions/93091
Credit: @joaonevess

Question: Does every $T^*(n,\mathbb R)$ admit an (abstract group theoretic)
embedding $\iota$ in $T^*(m,\mathbb R)$ for some $m$ such that each
$\iota(A)$ is admissible?

Equivalently, does the identity component of the Borel subgroup of each
$\mathrm{GL}(n,\mathbb R)$ admit an embedding $\iota$ in $T^*(m,\mathbb R)$
for some $m$ such that each $\iota(A)$ is admissible?

The affirmative answer combines affine coordinates for the unipotent part
with logarithms of the positive diagonal entries. Here the block construction
is obtained by successively adjoining a last column and a diagonal entry.
The additional question in the edit asks whether an upper triangular
conjugating matrix must exist for the diagonal subgroup. In the constructed
embedding every nonidentity image fails to be conjugate to a diagonal
matrix by a member of the target group. In particular, the image of the
two-dimensional diagonal matrix with entries $2,1$ rules out such a
conjugating matrix for the diagonal subgroup.

The Borel identity component is the real upper triangular group with
positive diagonal entries. The group $T^*$ has the additional last-entry
condition. Matrix sizes run through the positive integers. A group embedding
is an injective map on the group preserving identity and multiplication
and taking values in the target group. Admissibility compares entries to
the identity matrix. The identity is allowed, and for any other matrix its
last changed row has a single changed entry in the last column. The equation
$f(A)U=U\operatorname{diag}(d)$ is conjugacy to a diagonal matrix by $U$,
since the target group consists of invertible matrices. There is no numerical
data to check.
-/

namespace OMA.S_mo_93091

open Matrix
open scoped BigOperators

def PositiveUpper {ι : Type*} [LT ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ ∀ i, 0 < A i i

def Admissible {ι : Type*} [LinearOrder ι] [DecidableEq ι] (last : ι)
    (A : Matrix ι ι ℝ) : Prop :=
  A = 1 ∨ ∃ r, A r last ≠ (1 : Matrix ι ι ℝ) r last ∧
    ∀ i j, A i j ≠ (1 : Matrix ι ι ℝ) i j → i < r ∨ (i = r ∧ j = last)

def EmbedsAdmissibly (n : ℕ) (G : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∃ (m : ℕ) (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
    Set.InjOn f G ∧ f 1 = 1 ∧
    (∀ A ∈ G, ∀ B ∈ G, f (A * B) = f A * f B) ∧
    ∀ A ∈ G, PositiveUpper (f A) ∧ f A (Fin.last m) (Fin.last m) = 1 ∧
      Admissible (Fin.last m) (f A) ∧
      (A ≠ 1 → ∀ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, PositiveUpper U →
        U (Fin.last m) (Fin.last m) = 1 →
        ∀ d : Fin (m + 1) → ℝ, f A * U ≠ U * Matrix.diagonal d)

theorem main :
    (∀ n : ℕ, EmbedsAdmissibly (n + 1)
      {A | PositiveUpper A ∧ A (Fin.last n) (Fin.last n) = 1}) ∧
    (∀ n : ℕ, EmbedsAdmissibly (n + 1) {A | PositiveUpper A}) := by
  sorry

end OMA.S_mo_93091
