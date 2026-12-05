import Mathlib

/-!
# Partitions of bent vectors

Source: https://mathoverflow.net/questions/472231

Let $H=\frac{1}{\sqrt{2}}\begin{bmatrix}1 & 1 \\ 1 & -1\end{bmatrix}$ and let $A^{\otimes N}$ denote
the tensor (Kronecker) product of $A$ with itself taken $N$ times. A vector $v$ of length
$2^{2n}$ is a bent vector if each entry in $v$ and in $H^{\otimes 2n}v$ is $\pm 1$.

A collection of vectors $(v_1,\dots,v_p)\in(\mathbb{R}^{2^{2n}}\setminus\mathbf{0})^p$ is a
partition of a bent vector if each entry in $v_j$ and in $H^{\otimes 2n}v_j$ is in the set
$\{-1,0,1\}$, $\|v_1\|^2+\dots+\|v_p\|^2=2^{2n}$, and $v_1+\dots+v_p$ is a bent vector.

What are some examples of partitions of bent vectors $(v_1,\dots,v_p)$ with $p>1$?

`main` states that such examples exist: for some `n` there is a partition of a bent vector of
length `2 ^ (2 * n)` into `p > 1` pieces. A disproof would show that every partition of a bent
vector has a single piece.

Formalization notes:
* `hpow N` is the matrix of `H^{⊗N}`, defined literally as an iterated Kronecker product:
  `H^{⊗(N+1)} = H ⊗ H^{⊗N}`, whose entry at `(s, t)` (with `s = a * 2^N + s'`,
  `t = b * 2^N + t'`, `a, b < 2`) is `H a b * H^{⊗N} s' t'`. Indices are natural numbers below
  `2 ^ N`; `H^{⊗0}` is the `1 × 1` identity.
* `hmul N v` is the vector `H^{⊗N} v` for `v : Fin (2 ^ N) → ℝ`.
* `‖v_j‖^2` is the squared Euclidean norm `∑ s, (v j s)^2` (Lean's default norm on function
  types is the sup norm, so it is written out).
* The source writes `H^{⊕ 2n}` once and `‖v_1‖^2+⋯+‖v_j‖^2` once; these are typos for
  `H^{⊗ 2n}` and `‖v_1‖^2+⋯+‖v_p‖^2` (its own preceding definition and the equivalent
  reformulation make this clear). We use the first definition of a partition, with all its
  conditions; it implies the source's equivalent reformulation (disjoint supports covering all
  indices).
-/

namespace OMA.S_mo_472231

/-- The entries of `H = (1/√2) [[1, 1], [1, -1]]`, indexed by `a, b ∈ {0, 1}`. -/
noncomputable def h (a b : ℕ) : ℝ := (Real.sqrt 2)⁻¹ * (if a = 1 ∧ b = 1 then -1 else 1)

/-- The entries of the Kronecker power `H^{⊗N}`, indexed by `s, t < 2 ^ N`. -/
noncomputable def hpow : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | N + 1, s, t => h (s / 2 ^ N) (t / 2 ^ N) * hpow N (s % 2 ^ N) (t % 2 ^ N)

/-- The vector `H^{⊗N} v`. -/
noncomputable def hmul (N : ℕ) (v : Fin (2 ^ N) → ℝ) : Fin (2 ^ N) → ℝ :=
  fun s => ∑ t : Fin (2 ^ N), hpow N s t * v t

/-- `v` is a bent vector of length `2 ^ (2 n)`. -/
def IsBent (n : ℕ) (v : Fin (2 ^ (2 * n)) → ℝ) : Prop :=
  (∀ s, v s = 1 ∨ v s = -1) ∧ ∀ s, hmul (2 * n) v s = 1 ∨ hmul (2 * n) v s = -1

/-- `(w 0, …, w (p - 1))` is a partition of a bent vector of length `2 ^ (2 n)`. -/
def IsPartition (n p : ℕ) (w : Fin p → Fin (2 ^ (2 * n)) → ℝ) : Prop :=
  (∀ j, w j ≠ 0) ∧
  (∀ j s, w j s = -1 ∨ w j s = 0 ∨ w j s = 1) ∧
  (∀ j s, hmul (2 * n) (w j) s = -1 ∨ hmul (2 * n) (w j) s = 0 ∨ hmul (2 * n) (w j) s = 1) ∧
  ∑ j, ∑ s, (w j s) ^ 2 = 2 ^ (2 * n) ∧
  IsBent n (∑ j, w j)

theorem main : ∃ (n p : ℕ) (w : Fin p → Fin (2 ^ (2 * n)) → ℝ), 1 < p ∧ IsPartition n p w := by
  sorry

end OMA.S_mo_472231
