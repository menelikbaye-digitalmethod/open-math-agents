import Mathlib

/-!
# Totally ramified subfields of p-algebras

Source: https://arxiv.org/abs/2402.10829
-- Credit: @max-otc

Conjecture: a p-algebra over a complete discrete valued field K contains a totally ramified
purely inseparable subfield if and only if it contains a totally ramified cyclic maximal
subfield.

Reading and conventions:
* `K` is the fraction field of a complete discrete valuation ring `R` (so `K` is a complete
  discretely valued field), of characteristic `p`.
* A p-algebra is a central division algebra `D` over `K` with `dim_K D = p^(2m)`, i.e. of
  degree `p^m`. We take `m ≥ 1`, since for `m = 0` we have `D = K` and the "nontrivial"
  purely inseparable side is vacuous.
* A subfield is a field `L` with a `K`-algebra embedding `L →ₐ[K] D`.
* The purely inseparable subfield is required to be nontrivial (`1 < [L : K]`).
* A maximal subfield has `[L : K]^2 = dim_K D`. Cyclic means `L / K` is Galois with cyclic
  Galois group.
* `L / K` finite is totally ramified when the residue degree is `1`. Since `K` is complete,
  the integral closure `S` of `R` in `L` is a local ring whose maximal ideal consists of the
  non-units. Residue degree `1` means `S = R + m_S`: every `x ∈ S` is congruent mod `m_S`
  to some `a ∈ R`. Here `y ∈ m_S` iff `y = 0` or `y⁻¹` is not integral over `R`.
-/

namespace OMA.S_arxiv_2402_10829

/-- `L / K` is totally ramified over the valuation ring `R`: every integral element of `L`
is congruent modulo the maximal ideal of the integral closure of `R` in `L` to an element
of `R` (residue degree one). -/
def TotallyRamified (R L : Type) [CommRing R] [Field L] [Algebra R L] : Prop :=
  ∀ x : L, IsIntegral R x → ∃ a : R,
    x - algebraMap R L a = 0 ∨ ¬ IsIntegral R (x - algebraMap R L a)⁻¹

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R K D : Type) [CommRing R] [IsDomain R]
      [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p]
      [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
      (m : ℕ), 0 < m → Module.finrank K D = p ^ (2 * m) →
      ((∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
          (_ : IsScalarTower R K L) (_ : L →ₐ[K] D),
          FiniteDimensional K L ∧ 1 < Module.finrank K L ∧
          IsPurelyInseparable K L ∧ TotallyRamified R L) ↔
       (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
          (_ : IsScalarTower R K L) (_ : L →ₐ[K] D),
          FiniteDimensional K L ∧ Module.finrank K L ^ 2 = Module.finrank K D ∧
          IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧ TotallyRamified R L)) := by
  sorry

end OMA.S_arxiv_2402_10829
