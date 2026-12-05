import Mathlib

/-!
# Ivanov's conjecture: the universal embedding of the dual polar space `DSU(2n, 4)` (A047849)

Source: https://oeis.org/A047849
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

A. A. Ivanov conjectured that the dimension of the universal embedding of the Hermitian dual
polar space `DSU(2n, 4)` is `a(n) = (4^n + 2)/3`.

Conventions:
* `V = 𝔽₄^(2n)` with the nondegenerate Hermitian form `h(x, y) = Σ xᵢ yᵢ²` (conjugation is
  `y ↦ y²`); all nondegenerate Hermitian forms on `V` are equivalent and have Witt index `n`.
* Points of `DSU(2n, 4)` are the totally isotropic subspaces of dimension `n`; lines are the
  totally isotropic subspaces of dimension `n - 1`; a point is on a line when it contains it.
  Each line has 3 points.
* For a geometry with three points per line the universal embedding is the `𝔽₂`-space
  `𝔽₂^P / ⟨p + q + r : {p, q, r} a line⟩`. Its dimension `d` is the dimension of the dual space of
  functions `f : P → 𝔽₂` summing to `0` on every line, and that space has `2^d` elements. `main`
  states `2^d = 2^((4^n + 2)/3)` in this form, for `n ≥ 1`.
-/

namespace OMA.S_oeis_a047849

/-- `𝔽₄`. -/
abbrev F4 := GaloisField 2 2

/-- The Hermitian form on `𝔽₄^(2n)`. -/
noncomputable def herm {n : ℕ} (x y : Fin (2 * n) → F4) : F4 := ∑ i, x i * y i ^ 2

/-- Totally isotropic subspaces of dimension `k`. -/
def TISub (n k : ℕ) : Type :=
  {W : Submodule F4 (Fin (2 * n) → F4) //
    Module.finrank F4 W = k ∧ ∀ x ∈ W, ∀ y ∈ W, herm x y = 0}

/-- Functions on points that sum to zero on every line (the dual of the universal embedding). -/
def LineCocycles (n : ℕ) : Set (TISub n n → ZMod 2) :=
  {f | ∀ L : TISub n (n - 1), ∑ᶠ (p : TISub n n) (_ : L.1 ≤ p.1), f p = 0}

theorem main : ∀ n : ℕ, 1 ≤ n → (LineCocycles n).ncard = 2 ^ ((4 ^ n + 2) / 3) := by
  sorry

end OMA.S_oeis_a047849
