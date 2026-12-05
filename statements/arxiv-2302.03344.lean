import Mathlib

/-!
# Symmetry of the moving-interface coefficient matrix

Alexander Kilian, Bernhard Maschke, Andrii Mironchenko, and Fabian Wirth,
*A case study of port-Hamiltonian systems with a moving interface*,
equation (33) and the symmetry computation in the proof of Theorem III.2.
https://arxiv.org/abs/2302.03344

The two diagonal energy matrices have equal ratios of corresponding entries
throughout the spatial interval, as in (A1). Their difference, multiplied
by the exchange matrix and the right-hand energy matrix, has the entries
in (33), is symmetric, and vanishes at the origin by the normalization in (A1).
-/

open scoped Matrix

namespace OMA.S_arxiv_2302_03344

def exchange : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

def density (u v : ℝ → ℝ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u z, 0; 0, v z]

def coefficient (uL vL uR vR : ℝ → ℝ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (density uL vL z - density uR vR z) * exchange * density uR vR z

theorem main : ∀ (a b : ℝ) (ha : a < 0) (hb : 0 < b) (uL vL uR vR : ℝ → ℝ)
    (hu : ∀ z ∈ Set.Icc a b, 0 < uL z) (hv : ∀ z ∈ Set.Icc a b, 0 < vL z)
    (hratio : ∀ z ∈ Set.Icc a b, uR z / uL z = vR z / vL z)
    (horigin : uR 0 / uL 0 = 1),
    (∀ z ∈ Set.Icc a b,
      coefficient uL vL uR vR z =
        -!![0, vR z * (uL z - uR z); uR z * (vL z - vR z), 0] ∧
      (coefficient uL vL uR vR z).IsSymm) ∧
    coefficient uL vL uR vR 0 = 0 := by
  sorry

end OMA.S_arxiv_2302_03344
