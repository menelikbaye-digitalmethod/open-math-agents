import Mathlib

/-!
# A determinantal vector in a span with prescribed vanishing coordinates

Title of the post: 'Does this Linear Algebra Construction have a Name?'.

Source: https://mathoverflow.net/questions/129909

The posing sentences, quoted from the post (TeX as posted):

'Let $\mathcal{R}$ be a ring and let $v^0,\ldots,v^{k-1}\in\mathcal{R}^m$ with $m \geq k$. Suppose we wish to
find $w\in Span(v^0,\ldots,v^{k-1})$ such that $k-1$ specified coordinates of $w$ vanish (say
$w[j_0] = \ldots = w_[j_{k-2}] = 0$). Then the following determinantal construction for $w$ does the trick:'

'The individual coordinates of $w$ also have a nice determinantal form (which follows from the above
expression): $w[i] = \det\begin{pmatrix}v^0[i]&v^0[j_0]&v^0[j_1]&\ldots&v^0[j_{k-2}]\\\\v^1[i]&v^1[j_0]&v^1[j_1]
&\ldots&v^1[j_{k-2}]\\\\\vdots&\vdots&\vdots&\ddots&\vdots\\\\v^{k-1}[i]&v^{k-1}[j_0]&v^{k-1}[j_1]&\ldots&
v^{k-1}[j_{k-2}]\end{pmatrix}$'

The post's worked example: for $v^0 = \langle 2,3,5,7,11,13\rangle$, $v^1 = \langle17,19,23,29,31,37\rangle$,
$v^2 = \langle 41,43,47,53,59,61\rangle$ and the last two coordinates, $w = -292\cdot v^0 + 96\cdot v^1 + 4\cdot v^2
= \langle 1212, 1120, 936, 952, 0, 0\rangle$.

Reading choices.
* Determinants need a commutative ring, so 'a ring' is read as a commutative ring R.
* The post's k vectors are `v : Fin (k + 1) → Fin m → R` and its k - 1 coordinates are `j : Fin k → Fin m`
  (so the post's k is k + 1 here). The hypothesis m ≥ k is not needed and is dropped; the coordinates j need not
  be distinct.
* w is defined by the post's coordinate formula (`detVec v j`): coordinate i is the determinant of the matrix
  whose row r is (v r i, v r (j 0), ..., v r (j (k - 1))). The post's first display (a signed combination of
  minors times the v's) has slips in its indices and signs; the coordinate formula is used instead.
* 'does the trick' is stated: w lies in the R-span of the v's and vanishes at every coordinate j l.
* The post's questions (whether the construction has a name, and where it is used) are not formalized.

When this statement was written the page had one answer, not used here.
-/

namespace OMA.S_mo_129909

/-- The post's vector `w`: coordinate `i` is the determinant of the `(k + 1) × (k + 1)` matrix whose row `r` is
`(v r i, v r (j 0), ..., v r (j (k - 1)))`. -/
def detVec {R : Type*} [CommRing R] {k m : ℕ} (v : Fin (k + 1) → Fin m → R) (j : Fin k → Fin m) :
    Fin m → R :=
  fun i => Matrix.det (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c))

theorem main : ∀ (R : Type) [CommRing R] (k m : ℕ) (v : Fin (k + 1) → Fin m → R) (j : Fin k → Fin m),
    detVec v j ∈ Submodule.span R (Set.range v) ∧ ∀ l, detVec v j (j l) = 0 := by
  sorry

end OMA.S_mo_129909
