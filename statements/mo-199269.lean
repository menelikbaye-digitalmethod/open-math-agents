import Mathlib

/-!
# Pairing and 2-colouring the hypercube with many colour changes

Source: https://mathoverflow.net/questions/199269
Credit: @petepp2

Take the `n`-cube `Q_n`, a fixed-point-free involution `σ` of its vertices, and a 2-colouring of
its edges. For a vertex `v` let `D(v)` be the least number of colour changes (consecutive edges of
different colours) along a path from `v` to `σ(v)`. A level colouring gives an average of `D` of
order `√n`. Can the average `2^{-n} ∑_v D(v)` be larger than `C √n` for every constant `C`, for
suitable `σ` and colouring?

We minimize over walks; removing a closed sub-walk never increases the number of changes, so this
gives the same minimum as over paths. We state the positive answer.
-/

namespace OMA.S_mo_199269

/-- Vertices of `Q_n`. -/
abbrev Q (n : ℕ) := Fin n → Bool

/-- Adjacency in `Q_n`: the vertices differ in exactly one coordinate. -/
def Adj {n : ℕ} (x y : Q n) : Prop := (Finset.univ.filter fun i => x i ≠ y i).card = 1

/-- Number of colour changes along the walk `l`. -/
def changes {n : ℕ} (c : Sym2 (Q n) → Bool) (l : List (Q n)) : ℕ :=
  let cols := (l.zip l.tail).map fun e => c s(e.1, e.2)
  (cols.zip cols.tail).countP fun p => decide (p.1 ≠ p.2)

/-- `D(v)`: the least number of colour changes on a walk from `v` to `σ v`. -/
noncomputable def D {n : ℕ} (σ : Equiv.Perm (Q n)) (c : Sym2 (Q n) → Bool) (v : Q n) : ℕ :=
  sInf {k | ∃ l : List (Q n), l.head? = some v ∧ l.getLast? = some (σ v) ∧
    l.IsChain Adj ∧ changes c l = k}

/-- MathOverflow 199269: the average of `D` can be `ω(√n)`. -/
theorem main : ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (σ : Equiv.Perm (Q n)) (c : Sym2 (Q n) → Bool),
    (∀ v, σ v ≠ v ∧ σ (σ v) = v) ∧
    C * Real.sqrt n < (∑ v : Q n, (D σ c v : ℝ)) / 2 ^ n := by
  sorry

end OMA.S_mo_199269
