import Mathlib

namespace OMA.S_mo_321146

/-- A polynomial in `R[x_{1,1}, …, x_{d,n}]` is partitioned homogeneous of degree `d`
if every monomial in its support has total degree `1` in each of the `d` variable blocks. -/
def IsPartitionedHomogeneous {R : Type*} [CommRing R] {d n : ℕ}
    (f : MvPolynomial (Fin d × Fin n) R) : Prop :=
  ∀ m ∈ f.support, ∀ i : Fin d, ∑ j : Fin n, m (i, j) = 1

/-- Over any commutative ring `R` and for any `d ≥ 1`, any two `R`-linearly independent
partitioned homogeneous polynomials `f, g` of degree `d` are algebraically independent over `R`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (d n : ℕ), 1 ≤ d →
      ∀ (f g : MvPolynomial (Fin d × Fin n) R),
        IsPartitionedHomogeneous f → IsPartitionedHomogeneous g →
        (∀ a b : R, a • f + b • g = 0 → a = 0 ∧ b = 0) →
        ∀ P : MvPolynomial (Fin 2) R, MvPolynomial.aeval ![f, g] P = 0 → P = 0 := by
  sorry

end OMA.S_mo_321146
