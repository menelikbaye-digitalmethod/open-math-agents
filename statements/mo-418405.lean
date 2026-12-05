import Mathlib

/-!
# Schur expansion of the negative-binomial product

Source: https://mathoverflow.net/questions/418405
Credit: @NOELOO6

Given two finite alphabets, determine every coefficient of the products of their Schur
functions in ∏ᵢⱼ (1 - z (xᵢ + yⱼ))^(-w). The second index on y follows the question's
double product and its requested separate symmetry. We use the formal binomial series
for every complex exponent w and extract the coefficient of z^d.

For each allocation of d among the cells, distribute each cell degree between x and y.
The elementary weight is (-1)^r choose(-w,r) choose(r,h). Add the staircase to the
vector of row x-degrees and the vector of column y-degrees. Discard repeated
exponents, sort both vectors, and weight by the signs of the two sorting permutations.
Summing by the resulting pair gives the explicit scalar coefficient “schurCoeff”.

A strictly increasing tuple L represents the partition obtained by subtracting
(0,1,...,m-1) and reversing. “schur” is precisely the bialternant definition on the
independent formal variables. The identity is taken in their rational function field,
where both Vandermondes are nonzero; the coefficients are complex scalars.
-/

namespace OMA.S_mo_418405
variable {K : Type*} [Field K] [CharZero K]
open Matrix Finset
abbrev Grid (m n : ℕ) := Fin m × Fin n

def degreeGrids (m n d : ℕ) : Finset (Grid m n →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ d

abbrev Atom (m n d : ℕ) := (k : ↥(degreeGrids m n d)) × ((i : Grid m n) → Fin (k.val i+1))

noncomputable def cell (w x y : K) : PowerSeries K :=
  PowerSeries.rescale (-(x+y)) (PowerSeries.binomialSeries K (-w))

noncomputable def productCoeff {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) : K :=
  PowerSeries.coeff d (∏ i : Grid m n, cell w (x i.1) (y i.2))

noncomputable def cellWeight (w : K) (r h : ℕ) : K :=
  (-1:K)^r * Ring.choose (-w) r * (r.choose h : K)

noncomputable def weight {m n d : ℕ} (w : K) (a : Atom m n d) : K :=
  ∏ i, cellWeight w (a.1.val i) (a.2 i).val

def rowDegree {m n d : ℕ} (a : Atom m n d) (i : Fin m) : ℕ := ∑ j : Fin n, (a.2 (i,j)).val

def colDegree {m n d : ℕ} (a : Atom m n d) (j : Fin n) : ℕ :=
  ∑ i : Fin m, (a.1.val (i,j) - (a.2 (i,j)).val)

noncomputable def sgn {n : ℕ} (σ : Equiv.Perm (Fin n)) : K := (Equiv.Perm.sign σ : ℤ)

noncomputable def alternant {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : K :=
  (Matrix.of fun i j => x i ^ e j).det

def stair {n : ℕ} (i : Fin n) := i.val

def shifted {n : ℕ} (e : Fin n → ℕ) (i : Fin n) := i.val + e i

noncomputable def sorted {n : ℕ} (e : Fin n → ℕ) := e ∘ Tuple.sort e

noncomputable def sortSign {n : ℕ} (e : Fin n → ℕ) : K := sgn (Tuple.sort e).symm

def regular {m n d : ℕ} (a : Atom m n d) : Prop :=
  Function.Injective (shifted (rowDegree a)) ∧ Function.Injective (shifted (colDegree a))

noncomputable def terms (m n d : ℕ) : Finset (Atom m n d) := by
  classical
  exact Finset.univ.filter regular

abbrev Label (m n : ℕ) := (Fin m → ℕ) × (Fin n → ℕ)

noncomputable def label {m n d : ℕ} (a : Atom m n d) : Label m n :=
  (sorted (shifted (rowDegree a)), sorted (shifted (colDegree a)))

noncomputable def labels (m n d : ℕ) : Finset (Label m n) := (terms m n d).image label

noncomputable def signedWeight {m n d : ℕ} (w : K) (a : Atom m n d) : K :=
  weight w a * sortSign (shifted (rowDegree a)) * sortSign (shifted (colDegree a))

noncomputable def schurCoeff {m n : ℕ} (d : ℕ) (w : K) (l : Label m n) : K :=
  ∑ a ∈ (terms m n d).filter (fun a => label a=l), signedWeight w a

noncomputable def schur {n : ℕ} (x : Fin n → K) (l : Fin n → ℕ) : K :=
  alternant x l / alternant x stair

abbrev CoordinateRing (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ

abbrev CoordinateField (m n : ℕ) := FractionRing (CoordinateRing m n)

noncomputable def variableAt {m n : ℕ} (i : Fin m ⊕ Fin n) : CoordinateField m n :=
  algebraMap (CoordinateRing m n) (CoordinateField m n) (MvPolynomial.X i)

noncomputable def xvar (m n : ℕ) (i : Fin m) : CoordinateField m n := variableAt (Sum.inl i)

noncomputable def yvar (m n : ℕ) (i : Fin n) : CoordinateField m n := variableAt (Sum.inr i)

/-- The explicit Schur expansion, degree by degree, with labels indexed by partitions. -/
theorem main : ∀ (m n d : ℕ) (w : ℂ),
    (∀ l ∈ labels m n d, StrictMono l.1 ∧ StrictMono l.2) ∧
    productCoeff d (algebraMap ℂ (CoordinateField m n) w) (xvar m n) (yvar m n) =
      ∑ l ∈ labels m n d, algebraMap ℂ (CoordinateField m n) (schurCoeff d w l) *
        schur (xvar m n) l.1 * schur (yvar m n) l.2 := by
  sorry

end OMA.S_mo_418405
