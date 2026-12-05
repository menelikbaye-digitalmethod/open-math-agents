import Mathlib

/-!
OEIS A097913: Conjectured Poincare series for genus 2 Siegel theta series of
odd unimodular lattices:
  G.f.: (1 + x^18) / ((1 - x) * (1 - x^8) * (1 - x^12) * (1 - x^24)).

Following Conway-Sloane and Nebe-Rains-Sloane terminology, Type I (odd, i.e.,
not necessarily even) positive-definite unimodular lattices of rank n are
represented by positive-definite symmetric integral n x n Gram matrices of
determinant 1. The genus 2 Siegel theta series of a lattice is uniquely
determined by its Fourier coefficients (the representation numbers of 2 x 2
symmetric integral matrices), and the dimension of the linear span of these
series in degree n is conjectured to have the generating function above.
-/

namespace OMA.S_oeis_a097913

/-- A positive-definite symmetric integral n x n matrix of determinant 1,
representing a positive-definite unimodular (Type I) lattice of rank n. -/
def IsUnimodularGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ G.det = 1

/-- The number of pairs of lattice vectors (x, y) in Z^n with Gram matrix
[[a, b], [b, c]] with respect to G, i.e. the (a, b, c)-th Fourier coefficient
of the genus 2 Siegel theta series of the lattice with Gram matrix G. -/
noncomputable def genus2RepCount {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (a b c : ℤ) : ℕ :=
  Nat.card {p : (Fin n → ℤ) × (Fin n → ℤ) //
    dotProduct p.1 (G.mulVec p.1) = a ∧
    dotProduct p.1 (G.mulVec p.2) = b ∧
    dotProduct p.2 (G.mulVec p.2) = c}

/-- The genus 2 Siegel theta series of the lattice with Gram matrix G,
represented by its function of Fourier coefficients over Q. -/
noncomputable def genus2Theta {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    (ℤ × ℤ × ℤ) → ℚ :=
  fun t => (genus2RepCount G t.1 t.2.1 t.2.2 : ℚ)

/-- The Q-linear span of the genus 2 Siegel theta series of all
positive-definite unimodular lattices of rank n. -/
noncomputable def thetaSpace (n : ℕ) : Submodule ℚ ((ℤ × ℤ × ℤ) → ℚ) :=
  Submodule.span ℚ
    {f | ∃ G : Matrix (Fin n) (Fin n) ℤ, IsUnimodularGram G ∧ f = genus2Theta G}

/-- OEIS A097913: The Poincare series of the graded space of genus 2 Siegel
theta series of unimodular lattices is
(1 + x^18) / ((1 - x) * (1 - x^8) * (1 - x^12) * (1 - x^24)). -/
theorem main :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, Module.rank ℚ (thetaSpace n) = (a n : Cardinal)) ∧
      PowerSeries.mk (fun n => (a n : ℚ)) *
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
        (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
        1 + PowerSeries.X ^ 18 := by
  sorry

end OMA.S_oeis_a097913
