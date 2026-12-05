import Mathlib

/-!
# The h-expansion of a ribbon (border strip) skew Schur function

Source: https://mathoverflow.net/questions/221966
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let `χ^V` be the character of a border strip Specht module, i.e. a Specht
> module for a skew tableau that contains no `2 × 2` square. I know that
> the Frobenius characteristic of `χ^V` is the skew-Schur function `s_V`.
> I then tried to express this skew Schur function as a product of complete
> homogeneous polynomials `h_i` using the Jacobi-Trudi identity. It turns out
> that the matrix is nearly upper triangular, but there is a sub-diagonal of
> `1`'s. Is there a combinatorial interpretation for the expansion of the
> Frobenius characteristic of `χ^V` in terms of the `h_i`? Is there a nice
> closed form? [...]

The answer (R. Stanley) points to Enumerative Combinatorics vol. 1, Example 2.2.4: the
determinant is a signed sum over subsets, i.e. an inclusion-exclusion formula, and says no
simpler explicit formula is expected. We formalize that closed form.

Reading choices (for the reviewer):

* As the asker states, the Frobenius characteristic of `χ^V` is the skew Schur function `s_V`;
  we work with `s_V` directly, as its SSYT generating function in `N` variables
  `X 0, ..., X (N-1)` over `ℤ` (any `N`; the identity in `N` variables for all `N` is the
  identity in the ring of symmetric functions).
* A connected ribbon of size `n` is encoded by its composition `α` (row lengths, read from the
  bottom row to the top row), i.e. by the set `D ⊆ {1, ..., n-1}` of partial sums of `α`
  (the row boundaries). Reading the cells of the ribbon from its bottom-left cell to its
  top-right cell, a semistandard filling is exactly a word `w : Fin n → Fin N` that weakly
  increases inside each row and strictly decreases when passing from the last cell of a row
  to the first cell of the next row up (that cell sits directly above, so column strictness
  forces a strict descent). So `s_V = ribbon n N D` below. (Disconnected skew shapes without
  `2 × 2` squares are not treated; `s_V` of a disjoint union is the product of the pieces.)
* `h_β` for a composition `β` is the product of `hsymm` (Mathlib's complete homogeneous
  symmetric polynomial) over the parts of `β`. A composition coarser than `α` corresponds to
  a subset `T ⊆ D`; its blocks start at the points of `{0} ∪ T`, and the block starting at
  `b` has length `blockLen n T b` = (next point of `T ∪ {n}` after `b`) `- b`.
* The claimed closed form (`main`): `s_α = ∑_{T ⊆ D} (-1)^{|D \ T|} h_{β(T)}`, a signed sum
  over all coarsenings `β` of `α`, the sign being `(-1)^{ℓ(α) - ℓ(β)}`.
-/

namespace OMA.S_mo_221966

open MvPolynomial

/-- A word `w : Fin n → Fin N` is a semistandard filling of the ribbon with row boundaries `D`
(cells read bottom-left to top-right): at every position `k ∈ {1, ..., n-1}` the word strictly
descends (`w k < w (k-1)`) if `k ∈ D` (a row boundary: column strictness), and weakly ascends
(`w (k-1) ≤ w k`) otherwise (inside a row). -/
def IsRibbonFilling (n N : ℕ) (D : Finset ℕ) (w : Fin n → Fin N) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → (k.val ∈ D → w k < w i) ∧ (k.val ∉ D → w i ≤ w k)

open Classical in
/-- The ribbon skew Schur polynomial `s_V` in `N` variables: the sum of `∏ X (w i)` over all
semistandard fillings `w` of the ribbon of size `n` with row boundaries `D`. -/
noncomputable def ribbon (n N : ℕ) (D : Finset ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin N => IsRibbonFilling n N D w), ∏ i, X (w i)

/-- The end of the block starting at `b` for the composition of `n` with boundary set `T`:
the least element of `T ∪ {n}` that is larger than `b`. -/
def nextBd (n : ℕ) (T : Finset ℕ) (b : ℕ) : ℕ :=
  (insert n (T.filter (fun c => b < c))).min' (Finset.insert_nonempty _ _)

/-- The length of the block (part of the composition) starting at `b`. -/
def blockLen (n : ℕ) (T : Finset ℕ) (b : ℕ) : ℕ := nextBd n T b - b

/-- `h_β` for the composition `β` of `n` whose blocks start at the points of `{0} ∪ T`:
the product of the complete homogeneous symmetric polynomials of its parts. -/
noncomputable def hProd (n N : ℕ) (T : Finset ℕ) : MvPolynomial (Fin N) ℤ :=
  ∏ b ∈ insert 0 T, hsymm (Fin N) ℤ (blockLen n T b)

/-- Closed form of the `h`-expansion of a ribbon Schur function (Stanley, EC1 Example 2.2.4):
for every ribbon of size `n` with row-boundary set `D ⊆ {1, ..., n-1}`,
`s_V = ∑_{T ⊆ D} (-1)^{|D \ T|} h_{β(T)}`, the sum over all coarsenings of the composition. -/
theorem main :
    ∀ (n N : ℕ) (D : Finset ℕ), D ⊆ Finset.Ioo 0 n →
      ribbon n N D = ∑ T ∈ D.powerset, (-1) ^ (D \ T).card * hProd n N T := by
  sorry

end OMA.S_mo_221966
