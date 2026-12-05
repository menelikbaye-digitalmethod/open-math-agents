import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pilloni's cohomological correspondence factorization

Source: https://mathoverflow.net/questions/426368

This is the Serre–Tate diagram on page 39 in the proof of Lemma 7.1.1,
on the ordinary component where the kernel of the degree $p^3$ isogeny has
étale rank two. We work in the ordinary Tate lattice description of the
geometric special fibre and use Katz's identification of a deformation with a
bilinear pairing into the formal multiplicative group.

The source multiplicative cocharacter lattice is `Tate`. The prime-to-$p$
polarization identifies its dual with both source étale Tate modules in the
Serre–Tate pairing. The Klingen subgroup is an étale line in the $p$-torsion,
represented by an arbitrary nonzero residue covector `h`. The Weil
orthogonal of that line contains the whole étale part and cuts out an
annihilator line on the multiplicative part. The target lattices for the
quotient by this orthogonal are written in numerator coordinates, so that a
vector with numerator `v` represents `v / p` in the rational Tate space.
The right arrow is the map on multiplicative cocharacters. Its transpose is
the map on the étale Tate module of the dual isogeny.

The target polarization descends $p^2$ times the source polarization.
The statement verifies this characterization in the numerator lattices.
The inputs to the deformation calculation are the Serre–Tate symmetry and
functoriality conditions for those polarizations and the isogeny.
The pairing values are written additively in a $ℤ_p$-module, so
`(p : ℤ_[p]) • z` represents the $p$-power map on principal units,
or $(1+z)^p-1$ in the parameter $z$. We ask for the three matrices
in compatible bases for every such line and every such pair of deformations.
-/

namespace OMA.S_mo_426368

open Module
noncomputable section

abbrev Tate (p : ℕ) [Fact p.Prime] := Fin 2 → ℤ_[p]

/-- Pair with the generator of the étale line, on multiplicative $p$-torsion. -/
def residuePair (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) (v : Tate p) : ZMod p :=
  h 0 * PadicInt.toZMod (v 0) + h 1 * PadicInt.toZMod (v 1)

/-- Numerators of the multiplicative lattice of the quotient. -/
def multNumerators (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Submodule ℤ_[p] (Tate p) where
  carrier := { v | residuePair p h v = 0 }
  zero_mem' := by simp [residuePair]
  add_mem' := by
    intro a b ha hb
    change residuePair p h (a + b) = 0
    change residuePair p h a = 0 at ha
    change residuePair p h b = 0 at hb
    unfold residuePair at *
    simp only [Pi.add_apply, map_add, mul_add]
    linear_combination ha + hb
  smul_mem' := by
    intro r a ha
    change residuePair p h (r • a) = 0
    change residuePair p h a = 0 at ha
    unfold residuePair at *
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination PadicInt.toZMod r * ha

/-- Numerators in the preimage of the Weil orthogonal of the Klingen line. -/
def orthogonalNumerators (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Submodule ℤ_[p] (Dual ℤ_[p] (Tate p) × Tate p) :=
  Submodule.prod ⊤ (multNumerators p h)

/-- Numerators of the étale lattice of the quotient. -/
def etaleNumerators (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Submodule ℤ_[p] (Dual ℤ_[p] (Tate p)) :=
  (orthogonalNumerators p h).map (LinearMap.fst ℤ_[p] _ _)

/-- Compare source étale coordinates with the same coordinates on target numerators. -/
def etaleCoordinates (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Dual ℤ_[p] (Tate p) ≃ₗ[ℤ_[p]] etaleNumerators p h where
  toFun x := ⟨x, ⟨(x, 0), ⟨Submodule.mem_top, (multNumerators p h).zero_mem⟩, rfl⟩⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map on étale Tate modules induced by the quotient. -/
def etaleQuotient (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Dual ℤ_[p] (Tate p) →ₗ[ℤ_[p]] etaleNumerators p h :=
  (etaleCoordinates p h).toLinearMap.comp ((p : ℤ_[p]) • LinearMap.id)

/-- The map on multiplicative cocharacters induced by the quotient. -/
def multQuotient (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    Tate p →ₗ[ℤ_[p]] multNumerators p h :=
  ((p : ℤ_[p]) • LinearMap.id).codRestrict _ (by
    intro v
    change residuePair p h ((p : ℤ_[p]) • v) = 0
    simp [residuePair, smul_eq_mul])

/-- The target polarization in numerator coordinates restricts the source pairing. -/
def descendedPolarization (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) :
    etaleNumerators p h →ₗ[ℤ_[p]] Dual ℤ_[p] (multNumerators p h) :=
  (multNumerators p h).subtype.dualMap.comp (etaleCoordinates p h).symm.toLinearMap

/-- Matrices for the isogeny and its two polarized Serre–Tate parameters. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p), h ≠ 0 →
    ∃ (b : Basis (Fin 2) ℤ_[p] (Tate p))
      (c : Basis (Fin 2) ℤ_[p] (multNumerators p h)),
      (∀ i : Fin 2, etaleQuotient p h (b.dualBasis i) =
        (p : ℤ_[p]) • etaleCoordinates p h (b.dualBasis i)) ∧
      (∀ i : Fin 2, multQuotient p h (b i) =
        (if i = 0 then 1 else (p : ℤ_[p])) • c i) ∧
      (∀ x v, descendedPolarization p h (etaleQuotient p h x) (multQuotient p h v) =
        (p : ℤ_[p]) ^ 2 * x v) ∧
      (∀ P : etaleNumerators p h →ₗ[ℤ_[p]] Dual ℤ_[p] (multNumerators p h),
        (∀ x v, P (etaleQuotient p h x) (multQuotient p h v) =
          (p : ℤ_[p]) ^ 2 * x v) →
        P = descendedPolarization p h) ∧
      (∀ i : Fin 2, descendedPolarization p h (etaleCoordinates p h (b.dualBasis i)) =
        (if i = 0 then (p : ℤ_[p]) else 1) • c.dualBasis i) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
        (q : Dual ℤ_[p] (Tate p) →ₗ[ℤ_[p]] Dual ℤ_[p] (Tate p) →ₗ[ℤ_[p]] M)
        (q' : etaleNumerators p h →ₗ[ℤ_[p]] Dual ℤ_[p] (multNumerators p h) →ₗ[ℤ_[p]] M),
        (∀ x y, q x y = q y x) →
        (∀ x y, q' x (descendedPolarization p h y) = q' y (descendedPolarization p h x)) →
        (∀ x y, q' (etaleQuotient p h x) y = q x ((multQuotient p h).dualMap y)) →
        ∃ X Y Z X' Y' Z' : M,
          (fun i j => q (b.dualBasis i) (b.dualBasis j)) = !![X, Z; Z, Y] ∧
          (fun i j => q' (etaleCoordinates p h (b.dualBasis i)) (c.dualBasis j)) =
            !![X', (p : ℤ_[p]) • Z'; Z', Y'] ∧
          (∀ i j : Fin 2,
            (p : ℤ_[p]) • q' (etaleCoordinates p h (b.dualBasis i)) (c.dualBasis j) =
              (if j = 0 then 1 else (p : ℤ_[p])) • q (b.dualBasis i) (b.dualBasis j)) := by
  sorry

end

end OMA.S_mo_426368
