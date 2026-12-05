import Mathlib

namespace OMA.S_arxiv_2602_07844

/-- A bipartite graph with parts `Fin m` and `Fin n` represented by its edge set `E`. -/
def IsC4Free {m n : ℕ} (E : Finset (Fin m × Fin n)) : Prop :=
  ∀ i k : Fin m, ∀ j l : Fin n,
    i ≠ k → j ≠ l → ¬ ((i, j) ∈ E ∧ (i, l) ∈ E ∧ (k, j) ∈ E ∧ (k, l) ∈ E)

/-- The Zarankiewicz number `z(m, n) = z(m, n; 2, 2)`: the maximum number of edges in a
`C_4`-free bipartite graph with part sizes `m` and `n`. -/
noncomputable def zarankiewicz (m n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin m × Fin n))).filter fun E => IsC4Free E).sup
    Finset.card

/-- The simple `m × n` biquadratic form `P_G(x, y) = ∑_{(i,j) ∈ E} x_i^2 y_j^2`. -/
def simpleBiquadratic {m n : ℕ} (E : Finset (Fin m × Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ e ∈ E, (x e.1) ^ 2 * (y e.2) ^ 2

/-- An `m × n` biquadratic form `P` admits a sum-of-squares (SOS) decomposition of length `r`
into squares of `m × n` bilinear forms. -/
def HasSOSDecomp {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ c : Fin r → Fin m → Fin n → ℝ,
    ∀ x y, P x y = ∑ t : Fin r, (∑ i : Fin m, ∑ j : Fin n, c t i j * x i * y j) ^ 2

/-- An `m × n` biquadratic form `P` has SOS rank `r` if it admits an SOS decomposition of
length `r` and no SOS decomposition of strictly smaller length. -/
def HasSOSRank {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop :=
  HasSOSDecomp P r ∧ ∀ r', HasSOSDecomp P r' → r ≤ r'

/-- Main theorems of Cui, Qi & Xu (arXiv:2602.07844):
1. Theorem 5.1: For every `C_4`-free bipartite graph `E ⊆ Fin m × Fin n`, the simple
   biquadratic form `P_E(x, y) = ∑_{(i,j) ∈ E} x_i^2 y_j^2` has exact SOS rank `|E|`.
2. Main Corollary (`BSR(m, n) ≥ z(m, n)`): For all `m, n ≥ 2`, there exists an `m × n`
   simple SOS biquadratic form whose exact SOS rank equals the Zarankiewicz number `z(m, n)`.
3. Exact small values matching Section 5: `z(m, 2) = m + 1` (for `m ≥ 2`), `z(3, 3) = 6`,
   and `z(4, 3) = 7`. -/
theorem main :
    (∀ (m n : ℕ) (E : Finset (Fin m × Fin n)),
      IsC4Free E → HasSOSRank (simpleBiquadratic E) E.card) ∧
    (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
      ∃ E : Finset (Fin m × Fin n),
        IsC4Free E ∧ HasSOSRank (simpleBiquadratic E) (zarankiewicz m n)) ∧
    (∀ m : ℕ, 2 ≤ m → zarankiewicz m 2 = m + 1) ∧
    zarankiewicz 3 3 = 6 ∧
    zarankiewicz 4 3 = 7 := by
  sorry

end OMA.S_arxiv_2602_07844
