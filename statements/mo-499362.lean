import Mathlib

open scoped BigOperators

/-!
# MO 499362: Determining if a set is contained in Siegel's fundamental domain

Source: https://mathoverflow.net/questions/499362

Siegel's fundamental domain `F_n` for the action of `Sp_{2n}(ℤ)` on the Siegel upper half
space `H_n` (complex symmetric `n × n` matrices `Z = X + iY` with `Y` positive definite) is the
set of `Z ∈ H_n` such that
1. `|det (C Z + D)| ≥ 1` for every `M = (A B; C D) ∈ Sp_{2n}(ℤ)`,
2. `Y` is Minkowski reduced: `Y[g] ≥ y_kk` for every `k` and every `g ∈ ℤ^n` with
   `gcd(g_k, …, g_n) = 1`, and `y_{k,k+1} ≥ 0` for `1 ≤ k < n`,
3. `|x_ij| ≤ 1/2` for all `i, j`.

Question: for `n > 1`, is there a positive definite real symmetric matrix `Y` such that the whole
set `{X + iY : X real symmetric, |x_ij| ≤ 1/2 for all i, j}` is contained in `F_n`?

Answer formalized: yes.

Formalized: matrices are indexed by `Fin n`; `Sp_{2n}(ℤ)` is Mathlib's
`Matrix.symplecticGroup (Fin n) ℤ` (matrices `M` over `Fin n ⊕ Fin n` with `M J Mᵀ = J`), whose
blocks `C` and `D` are `M.toBlocks₂₁` and `M.toBlocks₂₂`; the gcd condition uses `Finset.gcd`
over the indices `i ≥ k`; `Y[g] = ∑ i j, g_i y_ij g_j`.
-/

namespace OMA.S_mo_499362

/-- Minkowski reduction of a real symmetric matrix `Y`: positive definite, `Y[g] ≥ y_kk` for
every `k` and every integer vector `g` with `gcd(g_k, …, g_n) = 1`, and `y_{k,k+1} ≥ 0`. -/
def MinkowskiReduced {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Y.PosDef ∧
  (∀ k : Fin n, ∀ g : Fin n → ℤ, (Finset.univ.filter (fun i : Fin n => k ≤ i)).gcd g = 1 →
      Y k k ≤ ∑ i, ∑ j, (g i : ℝ) * Y i j * (g j : ℝ)) ∧
  (∀ k l : Fin n, l.val = k.val + 1 → 0 ≤ Y k l)

/-- The Siegel upper half space: complex symmetric matrices with positive definite
imaginary part. -/
def SiegelUpperHalfSpace (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

/-- Siegel's fundamental domain for `Sp_{2n}(ℤ)` acting on the Siegel upper half space. -/
def SiegelFundamentalDomain (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Z | Z ∈ SiegelUpperHalfSpace n ∧
    (∀ i j, |(Z i j).re| ≤ 1 / 2) ∧
    MinkowskiReduced (Z.map Complex.im) ∧
    ∀ M ∈ Matrix.symplecticGroup (Fin n) ℤ,
      1 ≤ ‖((M.toBlocks₂₁.map (Int.cast : ℤ → ℂ)) * Z +
        M.toBlocks₂₂.map (Int.cast : ℤ → ℂ)).det‖}

/-- For every `n > 1` there is a positive definite real symmetric `Y` such that every
`X + iY` with `X` real symmetric and `|x_ij| ≤ 1/2` lies in Siegel's fundamental domain. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosDef ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → (∀ i j, |X i j| ≤ 1 / 2) →
      X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal ∈ SiegelFundamentalDomain n := by
  sorry

end OMA.S_mo_499362
