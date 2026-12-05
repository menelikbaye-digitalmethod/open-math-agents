import Mathlib

/-!
# Eigenvalues of a certain product of matrices with special structure

Source: https://mathoverflow.net/questions/220018
Credit: @Air-crypto

The conclusion gives a spectral disk bound and shows that the spectrum of
`G` does not determine the spectrum of the product, even when the other data
are fixed. The bound is expressed using any upper bound `R` on the largest
value of `|2*l - 1|` among the eigenvalues `l` of `G`. Equality of
characteristic polynomials encodes equality of spectra over the complex numbers,
with multiplicities. We use the source's equivalent square product `AB`,
omitting the structural zero eigenvalues of `BA`.

The product type `Fin d × Fin c` indexes the blocks without choosing a
flattening. The two positive semidefiniteness hypotheses on `G` and `1 - G`
express that `G` is symmetric with eigenvalues in the interval [0, 1].
-/

namespace OMA.S_mo_220018

open Matrix
open scoped BigOperators

noncomputable def blockNorm {d c : ℕ} (x : Fin d → Fin c → ℝ) (j : Fin d) : ℝ :=
  Real.sqrt (∑ a, (x j a)^2)

noncomputable def blockD {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) :
    Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ :=
  fun i j => if i.1 = j.1 ∧ κ < blockNorm x i.1 then
    (if i.2 = j.2 then 1 else 0) - κ / blockNorm x i.1 *
      ((if i.2 = j.2 then 1 else 0) -
        x i.1 i.2 * x i.1 j.2 / (blockNorm x i.1)^2)
    else 0

noncomputable def productAB {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ)
    (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) :
    Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ :=
  G * blockD κ x + (1 - G) * (1 - blockD κ x)

def SpectralDetermination : Prop := ∀ (d c : ℕ), 0 < d → 0 < c →
    ∀ (κ : ℝ), 0 < κ → ∀ x : Fin d → Fin c → ℝ,
    (∀ j, blockNorm x j ≠ κ) →
    ∀ (G H : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ),
    G.PosSemidef → (1-G).PosSemidef → H.PosSemidef → (1-H).PosSemidef →
    G.charpoly = H.charpoly → (productAB κ x G).charpoly = (productAB κ x H).charpoly

theorem main : ¬ SpectralDetermination ∧
    (∀ (d c : ℕ), 0 < d → 0 < c →
      ∀ (κ : ℝ), 0 < κ → ∀ x : Fin d → Fin c → ℝ,
      (∀ j, blockNorm x j ≠ κ) →
      ∀ G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ,
      G.PosSemidef → (1-G).PosSemidef →
      ∀ R : ℝ, 0 ≤ R →
      (∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2*l-1| ≤ R) →
      ∀ z ∈ spectrum ℂ ((productAB κ x G).map Complex.ofRealHom), ‖2*z-1‖ ≤ R) := by
  sorry

end OMA.S_mo_220018
