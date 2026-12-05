import Mathlib

/-!
# The local limit of fractions with bounded denominator

Source: https://mathoverflow.net/questions/326790
Credit: @NicholasWierenga

The question asks for the limiting point process seen from a uniform point
of [0,1). We express convergence by the joint count laws in every finite
family of bounded half-open intervals. The limit is obtained from a Haar
probability random unimodular lattice: project its primitive vectors (u,v)
with 0 < v ≤ 1 to u/v. The scale is n², as in the question.

Marklof’s horocycle equidistribution argument gives the one-window laws
and also applies to a finite intersection of window count events. See
Theorems 1 and 3 of Fine-scale statistics for the multidimensional Farey
sequence: https://people.maths.bris.ac.uk/~majm/bib/fareystats.pdf
-/

namespace OMA.S_mo_326790

open Set Filter MeasureTheory

/-- All real fractions admitting a positive denominator at most n. -/
def boundedFractions (n : ℕ) : Set ℝ :=
  {u | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ n ∧ u = (p : ℝ) / (q : ℝ)}

/-- The centered and magnified fraction set. -/
def zoom (n : ℕ) (x : ℝ) : Set ℝ :=
  (fun u : ℝ => (n : ℝ)^2 * (u - x)) '' boundedFractions n

abbrev LatticeGroup := Matrix.SpecialLinearGroup (Fin 2) ℝ

def integerBasisChanges : Subgroup LatticeGroup :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range

/-- Left cosets modulo integral determinant-one changes of basis. -/
abbrev LatticeSpace := LatticeGroup ⧸ integerBasisChanges

local instance : MeasurableSpace LatticeSpace := borel LatticeSpace

/-- Slopes of the primitive lattice vectors in the strip 0 < v ≤ 1.
Any determinant-one integer change of basis preserves primitivity. -/
def latticePoints (L : LatticeSpace) : Set ℝ :=
  {t | ∃ (g : LatticeGroup) (w : Fin 2 → ℤ),
    (g : LatticeSpace) = L ∧ Int.gcd (w 0) (w 1) = 1 ∧
    let v := (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun i => (w i : ℝ))
    0 < v 1 ∧ v 1 ≤ 1 ∧ t = v 0 / v 1}

/-- The event that all the indicated intervals have the prescribed counts. -/
def countEvent {α : Type*} (sites : α → Set ℝ) {m : ℕ}
    (a b : Fin m → ℝ) (k : Fin m → ℕ) : Set α :=
  {z | ∀ i, (sites z ∩ Ioc (a i) (b i)).encard = k i}

theorem main :
    ∃ μ : Measure LatticeSpace, IsProbabilityMeasure μ ∧
      (∀ g : LatticeGroup, Measure.map (fun L : LatticeSpace => g • L) μ = μ) ∧
      ∀ (m : ℕ) (a b : Fin m → ℝ) (k : Fin m → ℕ),
        (∀ n : ℕ, MeasurableSet (Ico (0 : ℝ) 1 ∩ countEvent (zoom n) a b k)) ∧
        MeasurableSet (countEvent latticePoints a b k) ∧
        Tendsto
          (fun n : ℕ => volume (Ico (0 : ℝ) 1 ∩ countEvent (zoom n) a b k))
          atTop (nhds (μ (countEvent latticePoints a b k))) := by
  sorry

end OMA.S_mo_326790
