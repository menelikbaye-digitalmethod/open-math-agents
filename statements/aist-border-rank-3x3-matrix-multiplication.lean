import Mathlib

/-!
# Border rank of 3×3 matrix multiplication

Source: https://arxiv.org/abs/1911.07981 (Conner, Harper and Landsberg, border apolarity);
question collected by Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: the border rank of a tensor `T` over `ℂ` is the
least `r` such that `T` is a limit of tensors of rank at most `r`. Determine the border rank
of the 3×3 matrix multiplication tensor `⟨3,3,3⟩ ∈ ℂ⁹ ⊗ ℂ⁹ ⊗ ℂ⁹`. Known: it lies between
17 and 20 (lower bound Conner, Harper and Landsberg, arXiv:1911.07981, by border
apolarity; upper bound Smirnov, 2013).

Modelling choices:
* The problem asks to determine the border rank, and the source gives no conjectured
  value. Statement files here cannot carry an answer placeholder, so, as in the merged
  statements `aist-difference-bases-constant` and `aist-plane-six-colourings-second-distance`,
  `main` records the bounds the catalogue states: border rank at most 20 and not at most 16,
  i.e. `17 ≤ R̲(⟨3,3,3⟩) ≤ 20`. Determining the value itself is not expressible without a
  conjectured answer.
* `ℂ⁹` is indexed by `Fin 3 × Fin 3` (the entries of a 3×3 matrix), so a tensor in
  `ℂ⁹ ⊗ ℂ⁹ ⊗ ℂ⁹` is a function `(Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ`
  (729 coordinates), with the product topology, which is the Euclidean topology of `ℂ⁷²⁹`.
* `⟨3,3,3⟩ = ∑_{i,j,k} e_{ij} ⊗ e_{jk} ⊗ e_{ki}`: its coordinate at `((i,j), (j',k), (k',i'))`
  is 1 when `j = j'`, `k = k'` and `i = i'`, and 0 otherwise. Other standard conventions
  (for instance `e_{ij} ⊗ e_{jk} ⊗ e_{ik}`) differ by a permutation of coordinates within one
  factor, which preserves rank and border rank.
* A tensor has rank at most `r` when it is a sum of `r` decomposable tensors `a ⊗ b ⊗ c`.
  Border rank at most `r` means `⟨3,3,3⟩` lies in the closure of the set of tensors of rank
  at most `r`, which is the catalogue's "limit of tensors of rank at most `r`".
-/

namespace OMA.S_aist_border_rank_3x3_matrix_multiplication

/-- Tensors in `ℂ⁹ ⊗ ℂ⁹ ⊗ ℂ⁹`, with `ℂ⁹` indexed by the entries of a 3×3 matrix. -/
abbrev Tensor : Type := (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ

/-- The 3×3 matrix multiplication tensor `⟨3,3,3⟩ = ∑_{i,j,k} e_{ij} ⊗ e_{jk} ⊗ e_{ki}`. -/
def matMul : Tensor := fun p q s =>
  if p.2 = q.1 ∧ q.2 = s.1 ∧ s.2 = p.1 then 1 else 0

/-- Tensors of rank at most `r`: sums of `r` decomposable tensors `a ⊗ b ⊗ c`. -/
def RankLE (r : ℕ) : Set Tensor :=
  {T | ∃ a b c : Fin r → (Fin 3 × Fin 3) → ℂ,
    ∀ p q s, T p q s = ∑ l : Fin r, a l p * b l q * c l s}

/-- `⟨3,3,3⟩` has border rank at most `r`: it is a limit of tensors of rank at most `r`. -/
def HasBorderRankLE (r : ℕ) : Prop :=
  matMul ∈ closure (RankLE r)

/-- The bounds recorded by the catalogue: `17 ≤ R̲(⟨3,3,3⟩) ≤ 20`, i.e. border rank at most 20
(Smirnov) and not at most 16 (Conner, Harper and Landsberg). -/
theorem main : HasBorderRankLE 20 ∧ ¬ HasBorderRankLE 16 := by
  sorry

end OMA.S_aist_border_rank_3x3_matrix_multiplication
