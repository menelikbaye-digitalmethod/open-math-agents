import Mathlib

/-!
# Number of similarity classes containing a (0,1)-matrix

Source: https://mathoverflow.net/questions/347272

Credit: Sudharsan Rajendiran

Let `f(n)` be the number of conjugacy (similarity) classes of `Mat(n, ℂ)` under
`A ↦ X A X⁻¹`, `X ∈ GL(n, ℂ)`, that contain a `(0,1)`-matrix. The asker (R. Stanley) asks
whether `f(n) = 2^(n^2 + o(n^2))`; we state this affirmative answer.

Formalization conventions.
* A `(0,1)`-matrix is a complex `n × n` matrix all of whose entries are `0` or `1`.
* `f n` is the number of classes of `(0,1)`-matrices under the relation
  `A ∼ B ↔ ∃ X ∈ GL(n, ℂ), A = X B X⁻¹`; this is exactly the number of similarity classes
  of `Mat(n, ℂ)` meeting the set of `(0,1)`-matrices.
* `f(n) = 2^(n^2 + o(n^2))` is stated as: there is `g : ℕ → ℝ` with `g = o(n^2)` and
  `f n = 2^(n^2 + g n)` for every `n` (possible since `f n ≥ 1`, the zero matrix).
-/

namespace OMA.S_mo_347272

/-- Complex `n × n` matrices with all entries in `{0, 1}`. -/
abbrev ZeroOneMat (n : ℕ) : Type :=
  {M : Matrix (Fin n) (Fin n) ℂ // ∀ i j, M i j = 0 ∨ M i j = 1}

/-- Similarity over `ℂ`: `A = X B X⁻¹` for some invertible complex matrix `X`. -/
def Similar (n : ℕ) (A B : ZeroOneMat n) : Prop :=
  ∃ X : GL (Fin n) ℂ, A.1 = (X : Matrix (Fin n) (Fin n) ℂ) * B.1 * ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

/-- `f n`: the number of similarity classes of `Mat(n, ℂ)` containing a `(0,1)`-matrix. -/
noncomputable def f (n : ℕ) : ℕ := Nat.card (Quot (Similar n))

theorem main :
    ∃ g : ℕ → ℝ, (g =o[Filter.atTop] fun n : ℕ => (n : ℝ) ^ 2) ∧
      ∀ n : ℕ, (f n : ℝ) = (2 : ℝ) ^ ((n : ℝ) ^ 2 + g n) := by
  sorry

end OMA.S_mo_347272
