import OMAStatements.S_arxiv_2506_00360

/-!
# Reduction R2 for `arxiv-2506.00360`

Bridge through a new object: weighted tilings of the coset spaces `S_n / (S_μ ∩ A_n)`.

Let `S_n` act on pairs `(f, s)`, with `f : Fin n → Fin m` a coloring and `s` a sign, by
`g • (f, s) = (f ∘ g⁻¹, sign g * s)`. Push a tile `Y` forward to the orbit of `(f0, 1)`:
`ν (f, s)` counts the `y ∈ Y` with `f ∘ y = f0` and `sign y = s`. If `(T, Y)` tiles `S_n`, then
`ν` is a `T`-balanced weight: for every point, the sum of `ν` over its `T`-translates equals the
number of `g` sending `(f0, 1)` to that point.

* `H1` (the bridge): every tiling `(T, Y)` gives a balanced weight for every coloring `f0`.
* `H2`: for `n ≥ 4` and each of `T_n = {1} ∪ transpositions` and `T_n^* = transpositions`, some
  coloring `f0` with a nontrivial even stabilizer admits no balanced weight at all.

`H2` excludes the regular action (where a balanced weight is just a tiling), so it is a statement
about the smaller modules `M^μ ⊗ (1 ⊕ sign)`. There `ν` is a constant plus a vector in the
kernel of `I + A` (resp. `A`), `A` the transposition class sum, whose eigenvalues are content
sums of partitions. When no constituent has content sum `-1` (resp. `0`), `ν` is forced to be
the constant `|stab| / |T|`, and integrality decides. Small cases: `n = 4`, `T_n^*`, coloring
`(0, 0, 0, 1)` (quotient `S_4 / A_3`, 8 points) has no balanced weight by exhaustive search,
although every untwisted Young quotient of `S_4` has one. For `n = 6`, `T_n^*`, the coloring of
shape `(4, 2)` gives the non integer constant `24 / 15`.
-/

namespace OMA.R_arxiv_2506_00360_R2

open OMA.S_arxiv_2506_00360 Equiv

/-- The bridge: a tiling `(T, Y)` pushes forward to a `T`-balanced weight on the orbit of
`(f0, 1)`, for every coloring `f0`. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (T Y : Set (SymmetricGroup n)),
    (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ T ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) →
    ∀ (f0 : Fin n → Fin m) (f : Fin n → Fin m) (s : ℤˣ),
      ∑ᶠ (t : SymmetricGroup n) (_ : t ∈ T),
          {y : SymmetricGroup n | y ∈ Y ∧ (f ∘ ⇑t) ∘ ⇑y = f0 ∧
            Perm.sign y = (Perm.sign t)⁻¹ * s}.ncard =
        {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard

/-- For `n ≥ 4` and both tiles, some coloring `f0` with a nontrivial even stabilizer carries no
`T`-balanced weight `ν`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ T : Set (SymmetricGroup n),
    (T = insert 1 (transpositions n) ∨ T = transpositions n) →
    ∃ (m : ℕ) (f0 : Fin n → Fin m),
      (∃ g : SymmetricGroup n, g ≠ 1 ∧ Perm.sign g = 1 ∧ f0 ∘ ⇑g = f0) ∧
      ∀ ν : (Fin n → Fin m) → ℤˣ → ℕ, ¬ ∀ (f : Fin n → Fin m) (s : ℤˣ),
        ∑ᶠ (t : SymmetricGroup n) (_ : t ∈ T), ν (f ∘ ⇑t) ((Perm.sign t)⁻¹ * s) =
          {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard

theorem not_tiles (h1 : H1) (h2 : H2) {n : ℕ} (hn : 4 ≤ n) {T : Set (SymmetricGroup n)}
    (hT : T = insert 1 (transpositions n) ∨ T = transpositions n) : ¬ Tiles T := by
  rintro ⟨_, Y, _, hY⟩
  obtain ⟨m, f0, _, hno⟩ := h2 n hn T hT
  exact hno (fun f s => {y : SymmetricGroup n | y ∈ Y ∧ f ∘ ⇑y = f0 ∧ Perm.sign y = s}.ncard)
    (h1 n m T Y hY f0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_00360.main := by
  intro h1 h2 n hn
  exact ⟨not_tiles h1 h2 hn (Or.inl rfl), not_tiles h1 h2 hn (Or.inr rfl)⟩

end OMA.R_arxiv_2506_00360_R2
